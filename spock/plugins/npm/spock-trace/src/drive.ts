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
    case "refused": {
      const why = applied.why;
      const state = await system.observe();
      // A scalar would sanitize to {} and record a false refusal stutter.
      if (
        typeof state === "boolean" ||
        typeof state === "number" ||
        typeof state === "bigint" ||
        typeof state === "string"
      ) {
        throw new TypeError("observe must return a state object after refusal");
      }
      return { applied: "refused", why, state: sanitizeState(state), saw };
    }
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

/** Context passed to `DriveSpec.reset` when Spock starts a new run or shrink trial. */
export type DriveResetContext = Readonly<{
  run: number;
  seed: number;
  faults: Readonly<Record<string, number>>;
}>;

/** Action handler invoked for `{"op":"step","action":...,"args":...}`. */
export type DriveActionHandler<S extends TraceState = TraceState> = (
  ...args: any[]
) => S | Promise<S>;

/** Specification of a `spock test` (`mode = drive`) driver. */
export type DriveSpec<S extends TraceState = TraceState> = Readonly<{
  /** Reset the system under test and return its initial state snapshot. */
  reset(ctx: DriveResetContext): S | Promise<S>;
  /**
   * Action handlers keyed by short action name (e.g. `"reserve"`) or qualified
   * spec action name (e.g. `"State::reserve"`). Qualified names automatically
   * fall back to their short suffix after `"::"`.
   */
  actions?: Readonly<Record<string, DriveActionHandler<S>>> | undefined;
  /** Optional fallback handler invoked when `action` is not present in `actions`. */
  step?(action: string, args: readonly unknown[]): S | Promise<S>;
  /** Optional cleanup hook invoked when Spock sends `{"op":"quit"}`. */
  onQuit?(): void | Promise<void>;
}>;

/** Options for {@link runDrive}. */
export type RunDriveOptions = Readonly<{
  /** Readable stream of incoming JSON lines. Defaults to `process.stdin`. */
  input?: NodeJS.ReadableStream | undefined;
  /** Writable stream for outgoing JSON lines. Defaults to `process.stdout`. */
  output?: NodeJS.WritableStream | undefined;
  /**
   * Call `process.exit(0)` after handling `{"op":"quit"}`.
   * Defaults to `true` when `input` is `process.stdin`, and `false` for custom streams.
   */
  exitOnQuit?: boolean | undefined;
  /** Optional observer for incoming/outgoing protocol messages (useful for debugging). */
  onMessage?: ((direction: "in" | "out", payload: unknown) => void) | undefined;
}>;

/** Result of dispatching one raw JSON protocol line. */
export type DriveDispatchResult = Readonly<{
  /** Outgoing JSON payload (absent on `{"op":"quit"}` or blank lines). */
  response?: Readonly<{ state: TraceState }> | Readonly<{ error: string }> | undefined;
  /** `true` when Spock sent `{"op":"quit"}`. */
  quit: boolean;
}>;

/** Strip any leading `Type::` qualifier from a spec action name (`"State::reserve"` -> `"reserve"`). */
export function stripActionQualifier(action: string): string {
  const idx = action.lastIndexOf("::");
  return idx >= 0 ? action.slice(idx + 2) : action;
}

function asFaultsMap(raw: unknown): Record<string, number> {
  if (typeof raw !== "object" || raw === null || Array.isArray(raw)) return {};
  const out: Record<string, number> = {};
  for (const [k, v] of Object.entries(raw as Record<string, unknown>)) {
    if (typeof v === "number" && Number.isFinite(v)) {
      out[k] = v;
    }
  }
  return out;
}

function isStateObject(value: unknown): value is TraceState {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

/**
 * Create a pure JSON-line dispatcher for Spock's `mode = drive` stdio protocol:
 * - `{"op":"reset","run":0,"seed":0,"faults":{}}` -> `{"state":{...}}`
 * - `{"op":"step","action":"State::foo","args":[...]}` -> `{"state":{...}}`
 * - `{"op":"quit"}` -> `{ quit: true }`
 */
export function createDriveDispatcher<S extends TraceState = TraceState>(
  spec: DriveSpec<S>,
): (rawLine: string) => Promise<DriveDispatchResult> {
  return async (rawLine: string): Promise<DriveDispatchResult> => {
    const trimmed = rawLine.trim();
    if (trimmed.length === 0) {
      return { quit: false };
    }

    let parsed: unknown;
    try {
      parsed = JSON.parse(trimmed);
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      return { response: { error: `invalid JSON: ${msg}` }, quit: false };
    }

    if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) {
      return { response: { error: "expected JSON object message" }, quit: false };
    }

    const msg = parsed as Record<string, unknown>;
    const op = msg["op"];

    try {
      if (op === "reset") {
        const run = typeof msg["run"] === "number" ? msg["run"] : 0;
        const seed = typeof msg["seed"] === "number" ? msg["seed"] : 0;
        const faults = asFaultsMap(msg["faults"]);
        const state = await spec.reset({ run, seed, faults });
        if (!isStateObject(state)) {
          return { response: { error: "drive reset() must return a state object" }, quit: false };
        }
        return { response: { state }, quit: false };
      }

      if (op === "step") {
        const rawAction = msg["action"];
        if (typeof rawAction !== "string" || rawAction.length === 0) {
          return { response: { error: "step message requires non-empty string `action`" }, quit: false };
        }
        const args = Array.isArray(msg["args"]) ? (msg["args"] as readonly unknown[]) : [];
        const shortName = stripActionQualifier(rawAction);
        const actions = spec.actions;
        const ownAction = (name: string) =>
          actions && Object.hasOwn(actions, name) ? actions[name] : undefined;
        const handler = ownAction(rawAction) ?? ownAction(shortName);

        let state: TraceState;
        if (handler !== undefined) {
          state = await handler(...args);
        } else if (spec.step !== undefined) {
          state = await spec.step(shortName, args);
        } else {
          return { response: { error: `unknown action: ${rawAction}` }, quit: false };
        }

        if (!isStateObject(state)) {
          return {
            response: { error: `drive action "${rawAction}" must return a state object` },
            quit: false,
          };
        }
        return { response: { state }, quit: false };
      }

      if (op === "quit") {
        await spec.onQuit?.();
        return { quit: true };
      }

      return { response: { error: `unknown op: ${String(op)}` }, quit: false };
    } catch (err) {
      const message = err instanceof Error ? err.message : String(err);
      return { response: { error: message }, quit: false };
    }
  };
}

function writeLine(output: NodeJS.WritableStream, line: string): Promise<void> {
  return new Promise((resolve, reject) => {
    output.write(line, (err) => {
      if (err) reject(err);
      else resolve();
    });
  });
}

/**
 * Run Spock's `mode = drive` line-delimited JSON stdio loop sequentially.
 *
 * Use {@link drive} for the separate `spock trace drive` adapter protocol.
 */
export async function runDrive<S extends TraceState = TraceState>(
  spec: DriveSpec<S>,
  options?: RunDriveOptions | undefined,
): Promise<void> {
  const input = options?.input ?? process.stdin;
  const output = options?.output ?? process.stdout;
  const exitOnQuit = options?.exitOnQuit ?? input === process.stdin;
  const dispatch = createDriveDispatcher(spec);

  const rl = createInterface({
    input,
    crlfDelay: Infinity,
  });

  try {
    for await (const line of rl) {
      if (options?.onMessage && line.trim().length > 0) {
        try {
          options.onMessage("in", JSON.parse(line));
        } catch {
          options.onMessage("in", line);
        }
      }

      const result = await dispatch(line);
      if (result.response !== undefined) {
        options?.onMessage?.("out", result.response);
        await writeLine(output, `${JSON.stringify(result.response)}\n`);
      }
      if (result.quit) {
        rl.close();
        if (exitOnQuit) {
          process.exit(0);
        }
        return;
      }
    }
  } finally {
    rl.close();
  }
}

/** Alias for {@link runDrive}. */
export const serveDrive = runDrive;
