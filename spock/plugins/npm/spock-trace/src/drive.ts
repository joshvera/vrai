/**
 * Drive a system from its spec through an adapter, with nothing logged inside it (F0022).
 *
 * The recorder checks a run the system logged. `drive` makes the run instead: the model picks
 * each input, an adapter gives it to the system through its own API, and the adapter reads the
 * state back through getters. The oracle is `checkTrace`'s: some behavior of the model matches
 * every observation.
 *
 * - `apply(action, args)` calls the system for one input and returns `took()`,
 *   `refused(why)` (the system's own guard; nothing changed) or `unsupported(why)` (this
 *   adapter can't give that input; the run goes on without it).
 * - `observe()` reads the state, in the shape of the model's `State`.
 * - `saw()`, if present, returns states the adapter saw during the last `apply` (from a
 *   listener, say). States recorded on `getActiveRecorder()` during `apply` are collected too.
 *   Some behavior must go through each, in order, and end at the state after the call.
 *
 * One run per seed, each on a fresh system from `start()`. A failure rejects with a
 * {@link DriveFailure}, a `SpockConformanceError`, with the seed (`SPOCK_DRIVE_SEED=<seed>`
 * replays it alone), the inputs given, and the run as JSON lines. `SPOCK_DRIVE_DUMP=<dir>`
 * writes each run's lines to `<dir>/<seed>.jsonl`.
 *
 * `spock trace drive` runs the loop: it picks the inputs, checks each step and keeps the
 * coverage. This module only runs the system for it, over the protocol documented in
 * `crates/spock/src/trace/drive.rs` (version {@link PROTOCOL}).
 */

import { spawn } from "node:child_process";
import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createInterface } from "node:readline";

import { findSpockBinary } from "./binary.js";
import { createRecorder, withRecorder } from "./recorder.js";
import { checkTrace } from "./runner.js";
import { sanitizeState } from "./sanitize.js";
import {
  SpockConformanceError,
  SpockProtocolError,
  type CoverageRequirement,
  type TraceReport,
  type TraceState,
} from "./types.js";

export const SEED_ENV = "SPOCK_DRIVE_SEED";
export const DUMP_ENV = "SPOCK_DRIVE_DUMP";
/** The version of `spock trace drive`'s protocol this module speaks. */
export const PROTOCOL = 1;

export type Applied =
  | { readonly kind: "took" }
  | { readonly kind: "refused"; readonly why: string }
  | { readonly kind: "unsupported"; readonly why: string };

export const took = (): Applied => ({ kind: "took" });
export const refused = (why = ""): Applied => ({ kind: "refused", why });
export const unsupported = (why = ""): Applied => ({ kind: "unsupported", why });

export interface Adapter {
  apply(action: string, args: unknown[]): Applied | Promise<Applied>;
  observe(): unknown;
  saw?(): unknown[] | Promise<unknown[]>;
}

export interface DriveInput {
  readonly action: string;
  readonly args: unknown[];
}

export type DriveOptions = Readonly<{
  model?: string | undefined;
  seeds?: { readonly start: number; readonly end: number } | undefined;
  steps?: number | undefined;
  disabledEvery?: number | undefined;
  /** Gates over all runs. Stutters count the model's, not refusals. */
  coverage?: CoverageRequirement | undefined;
  spockBin?: string | undefined;
}>;

/** What the runs did: `seedsRun` and `coverage` as the turmoil runner reports them. */
export interface DriveReport {
  seedsRun: number;
  coverage: Readonly<Record<string, unknown>>;
  steps: number;
  refused: number;
  unsupported: number;
  taken: Record<string, number>;
}

export type DriveFailureKind = "spec" | "runtime" | "conformance" | "refused_enabled" | "coverage";

const NO_REPORT: TraceReport = {
  version: 0,
  spec: "",
  model: null,
  trace: "",
  outcome: { kind: "matches" },
  states: 0,
  matched: 0,
  most: 0,
  generated: 0,
  seconds: 0,
  behavior: [],
};

const EXIT_FOR_FAILURE: Readonly<Record<DriveFailureKind, number>> = {
  spec: 150,
  runtime: 150,
  conformance: 14,
  refused_enabled: 14,
  coverage: 16,
};

/** `spock trace drive`'s last message. */
type Done = {
  failure?: string;
  seed?: number;
  step?: number;
  inputs?: DriveInput[];
  trace?: string;
  message?: string;
  seeds_run?: number;
  steps?: number;
  refused?: number;
  unsupported?: number;
  taken?: Record<string, number>;
  coverage?: Record<string, unknown>;
};

/** A failed run. For `conformance`, `report` is `checkTrace`'s report on `trace`
 * (`hasReport`). */
export class DriveFailure extends SpockConformanceError {
  readonly seed: number;
  readonly step: number;
  readonly failure: DriveFailureKind;
  readonly inputs: readonly DriveInput[];
  readonly trace: string;
  readonly hasReport: boolean;

  constructor(done: Done, report?: TraceReport | undefined) {
    const inputs = done.inputs ?? [];
    const seed = done.seed ?? 0;
    const failure = done.failure as DriveFailureKind;
    const shown = inputs.map((i) => `${i.action}${JSON.stringify(i.args)}`).join(", ");
    super(
      `seed ${seed} (replay with ${SEED_ENV}=${seed}) failed at step ${done.step ?? 0}: ` +
        `${failure}\ninputs: ${shown}\n${done.message ?? ""}`,
      report ?? NO_REPORT,
      EXIT_FOR_FAILURE[failure] ?? 150,
    );
    this.name = "DriveFailure";
    this.seed = seed;
    this.step = done.step ?? 0;
    this.failure = failure;
    this.inputs = inputs;
    this.trace = done.trace ?? "";
    this.hasReport = report !== undefined;
  }
}

type Request = {
  protocol?: number;
  start?: { seed: number };
  apply?: DriveInput;
  done?: Done;
};

type Reply = { applied?: string; why?: string; state?: TraceState; saw?: TraceState[]; error?: string };

/** The `spock trace drive` arguments for `options`. */
function flags(spec: string, options: DriveOptions): string[] {
  const seeds = options.seeds ?? { start: 0, end: 20 };
  const out = ["trace", "drive", spec, "--seeds", `${seeds.start}..${seeds.end}`];
  out.push("--steps", String(options.steps ?? 20));
  if (options.model) out.push("--model", options.model);
  if (options.disabledEvery) out.push("--disabled-every", String(options.disabledEvery));
  const c = options.coverage;
  if (c?.requireAllActions) out.push("--require-all-actions");
  if (c?.requireActions?.length) out.push("--require-actions", c.requireActions.join(","));
  if (c?.requireAllFields) out.push("--require-all-fields");
  if (c?.requireFields?.length) out.push("--require-fields", c.requireFields.join(","));
  if (typeof c?.maxStutters === "number") out.push("--max-stutters", String(c.maxStutters));
  return out;
}

/** Run one fresh system per seed, as `spock trace drive` asks, and check each run. */
export async function drive(
  spec: string,
  start: () => Adapter | Promise<Adapter>,
  options: DriveOptions = {},
): Promise<DriveReport> {
  const binary = findSpockBinary({ spockBin: options.spockBin });
  if (binary === null) {
    throw new SpockProtocolError("spock binary not found (put `spock` on PATH or set SPOCK_BIN)");
  }
  const proc = spawn(binary, flags(spec, options), { stdio: ["pipe", "pipe", "inherit"] });
  const reader = createInterface({ input: proc.stdout });
  const answer = (message: Reply) => proc.stdin.write(JSON.stringify(message) + "\n");
  let system: Adapter | undefined;
  let seed = 0;
  let lines: unknown[] = [];
  try {
    for await (const raw of reader) {
      const request = JSON.parse(raw) as Request;
      if (request.protocol !== undefined) {
        if (request.protocol !== PROTOCOL) {
          throw new SpockProtocolError(
            `spock trace drive speaks protocol ${request.protocol}; this spock-trace speaks ${PROTOCOL}`,
          );
        }
      } else if (request.start) {
        dump(seed, lines);
        seed = request.start.seed;
        lines = [];
        const reply = await guarded(async () => {
          system = await start();
          return { state: sanitizeState(await system.observe()) };
        });
        if (reply.state !== undefined) lines.push({ state: reply.state });
        answer(reply);
      } else if (request.apply) {
        const { action, args } = request.apply;
        const reply = await guarded(() => apply(system, action, args));
        if (reply.applied === "took") lines.push({ action, args, state: reply.state });
        if (reply.applied === "refused") lines.push({ stutter: true, state: reply.state });
        answer(reply);
      } else if (request.done) {
        dump(seed, lines);
        return await done(request.done, spec, options.model, binary);
      }
    }
    throw new SpockProtocolError("spock trace drive exited before it was done", proc.exitCode);
  } finally {
    reader.close();
    proc.stdin.end();
  }
}

/** The report in `spock trace drive`'s last message, or its failure. */
async function done(done: Done, spec: string, model: string | undefined, spockBin: string): Promise<DriveReport> {
  if (done.failure === undefined) {
    return {
      seedsRun: done.seeds_run ?? 0,
      coverage: done.coverage ?? {},
      steps: done.steps ?? 0,
      refused: done.refused ?? 0,
      unsupported: done.unsupported ?? 0,
      taken: done.taken ?? {},
    };
  }
  let report: TraceReport | undefined;
  if (done.failure === "conformance" && done.trace) {
    report = (await checkTrace(done.trace, spec, { model, spockBin })).report;
  }
  throw new DriveFailure(done, report);
}

/** `f`'s answer, or the system's failure as `{"error": ..}`, which spock reports. */
async function guarded(f: () => Promise<Reply>): Promise<Reply> {
  try {
    return await f();
  } catch (err) {
    return { error: String(err) };
  }
}

async function apply(system: Adapter | undefined, action: string, args: unknown[]): Promise<Reply> {
  if (system === undefined) throw new Error("spock trace drive asked to apply before start");
  const hooks = createRecorder({ isolateAsync: "strict" });
  let applied: Applied;
  try {
    applied = await withRecorder(hooks, () => system.apply(action, args));
  } finally {
    hooks.close();
  }
  const saw: TraceState[] = hooks.trace.lines().flatMap((l) => (l.state ? [l.state] : []));
  if (system.saw) saw.push(...(await system.saw()).map((s) => sanitizeState(s)));
  switch (applied.kind) {
    case "took":
      return { applied: "took", state: sanitizeState(await system.observe()), saw };
    case "refused":
      return { applied: "refused", why: applied.why, state: sanitizeState(await system.observe()), saw };
    case "unsupported":
      return { applied: "unsupported", why: applied.why, saw };
  }
}

function dump(seed: number, lines: readonly unknown[]): void {
  const folder = process.env[DUMP_ENV];
  if (!folder || lines.length === 0) return;
  mkdirSync(folder, { recursive: true });
  writeFileSync(join(folder, `${seed}.jsonl`), lines.map((l) => JSON.stringify(l) + "\n").join(""));
}
