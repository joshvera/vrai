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
 *   Each must be a state some behavior passes through between the states before and after.
 *
 * One run per seed, each on a fresh system from `start()`. A failure rejects with a
 * {@link DriveFailure}, a `SpockConformanceError`, with the seed (`SPOCK_DRIVE_SEED=<seed>`
 * replays it alone), the inputs given, and the run as JSON lines. `SPOCK_DRIVE_DUMP=<dir>`
 * writes each run's lines to `<dir>/<seed>.jsonl`.
 *
 * The picks match `spock_trace::drive` in Rust for the same seed. The session it speaks to
 * (`spock trace SPEC --session`) is plumbing for this module, with a version of its own
 * ({@link PROTOCOL}); tests use `drive`.
 */

import { spawn, type ChildProcessWithoutNullStreams } from "node:child_process";
import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createInterface, type Interface } from "node:readline";

import { findSpockBinary } from "./binary.js";
import { createCoverageTracker } from "./coverage.js";
import { createRecorder, withRecorder } from "./recorder.js";
import { formatReportSummary } from "./runner.js";
import { sanitizeState } from "./sanitize.js";
import {
  SpockConformanceError,
  SpockProtocolError,
  type CoverageRequirement,
  type CoverageTracker,
  type TraceOutcome,
  type TraceReport,
  type TraceState,
} from "./types.js";

export const SEED_ENV = "SPOCK_DRIVE_SEED";
export const DUMP_ENV = "SPOCK_DRIVE_DUMP";
/** The version of `spock trace --session` this module speaks. */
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
  coverage: CoverageTracker;
  steps: number;
  refused: number;
  unsupported: number;
  taken: Record<string, number>;
}

export type DriveFailureKind = "spec" | "runtime" | "conformance" | "refused_enabled" | "coverage";

const EXIT_FOR_KIND: Readonly<Record<string, number>> = {
  matches: 0,
  invariant: 12,
  step_property: 13,
  diverges: 14,
  coverage: 16,
  error: 150,
};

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

/** A failed run. `report` is spock's verdict when there is one (`hasReport`). */
export class DriveFailure extends SpockConformanceError {
  readonly seed: number;
  readonly step: number;
  readonly failure: DriveFailureKind;
  readonly inputs: readonly DriveInput[];
  readonly trace: string;
  readonly hasReport: boolean;

  constructor(
    fields: {
      seed: number;
      step: number;
      failure: DriveFailureKind;
      inputs: readonly DriveInput[];
      trace: string;
      report?: TraceReport | undefined;
      message?: string | undefined;
    },
  ) {
    const shown = fields.inputs.map((i) => `${i.action}${JSON.stringify(i.args)}`).join(", ");
    const detail = fields.message ?? (fields.report ? formatReportSummary(fields.report) : "");
    const report = fields.report ?? NO_REPORT;
    super(
      `seed ${fields.seed} (replay with ${SEED_ENV}=${fields.seed}) failed at step ${fields.step}: ` +
        `${fields.failure}\ninputs: ${shown}\n${detail}`,
      report,
      EXIT_FOR_KIND[report.outcome.kind] ?? 150,
    );
    this.name = "DriveFailure";
    this.seed = fields.seed;
    this.step = fields.step;
    this.failure = fields.failure;
    this.inputs = [...fields.inputs];
    this.trace = fields.trace;
    this.hasReport = fields.report !== undefined;
  }
}

const MASK = (1n << 64n) - 1n;

/** The walk's generator (`spock_engine::walk::Rng`), the same in every language. */
export class SplitMix64 {
  #state: bigint;
  constructor(seed: number) {
    this.#state = BigInt(seed) & MASK;
  }
  next(): bigint {
    this.#state = (this.#state + 0x9e3779b97f4a7c15n) & MASK;
    let z = this.#state;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & MASK;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & MASK;
    return z ^ (z >> 31n);
  }
  below(n: number): number {
    const big = BigInt(n);
    const zone = MASK - (MASK % big);
    for (;;) {
      const x = this.next();
      if (x < zone) return Number(x % big);
    }
  }
}

type Answer = {
  outcome: { kind: string; holds?: string; version?: number; roles?: Record<string, { seen: string }> };
  inputs?: DriveInput[];
  answers?: Answer[];
} & Record<string, unknown>;

/** A session's report as a `TraceReport`, its outcome in v1's kinds. */
function toReport(doc: Answer): TraceReport {
  const raw = doc as unknown as TraceReport;
  const outcome = (doc.outcome.kind === "gate_failed"
    ? { ...doc.outcome, kind: "coverage" }
    : doc.outcome) as unknown as TraceOutcome;
  return { ...raw, outcome };
}

/** `spock trace SPEC --model MODEL --session`: one request per line, one answer each. */
class Session {
  readonly #proc: ChildProcessWithoutNullStreams;
  readonly #lines: AsyncIterator<string>;
  readonly #reader: Interface;

  constructor(spec: string, model: string | undefined, spockBin: string | undefined) {
    const binary = findSpockBinary({ spockBin });
    if (binary === null) {
      throw new SpockProtocolError("spock binary not found (put `spock` on PATH or set SPOCK_BIN)");
    }
    const args = ["trace", spec, "--session", ...(model ? ["--model", model] : [])];
    this.#proc = spawn(binary, args);
    this.#reader = createInterface({ input: this.#proc.stdout });
    this.#lines = this.#reader[Symbol.asyncIterator]();
  }

  async ask(request: unknown): Promise<Answer> {
    this.#proc.stdin.write(JSON.stringify(request) + "\n");
    const { value, done } = await this.#lines.next();
    if (done) throw new SpockProtocolError("spock trace --session exited", this.#proc.exitCode);
    return JSON.parse(value as string) as Answer;
  }

  close(): void {
    this.#reader.close();
    this.#proc.stdin.end();
  }
}

/** Run one fresh system per seed and check each run against the model as it goes. */
export async function drive(
  spec: string,
  start: () => Adapter | Promise<Adapter>,
  options: DriveOptions = {},
): Promise<DriveReport> {
  let seeds = options.seeds ?? { start: 0, end: 20 };
  const fixed = process.env[SEED_ENV];
  if (fixed) seeds = { start: Number(fixed), end: Number(fixed) + 1 };
  const session = new Session(spec, options.model, options.spockBin);
  try {
    const version = (await session.ask({ protocol: true })).outcome.version;
    if (version !== PROTOCOL) {
      throw new SpockProtocolError(
        `spock trace --session speaks protocol ${String(version)}; this spock-trace speaks ${PROTOCOL}`,
      );
    }
    const listed = await session.ask({ inputs: true });
    if (listed.outcome.kind !== "inputs") {
      throw new DriveFailure({
        seed: seeds.start, step: 0, failure: "spec", inputs: [], trace: "", report: toReport(listed),
      });
    }
    const roles = (await session.ask({ roles: true })).outcome.roles ?? {};
    const strict = Object.values(roles).every((r) => r.seen !== "hidden");
    const run = new Run(session, listed.inputs ?? [], strict, options);
    const report: DriveReport = {
      seedsRun: 0, coverage: createCoverageTracker(), steps: 0, refused: 0, unsupported: 0, taken: {},
    };
    for (let seed = seeds.start; seed < seeds.end; seed++) {
      await run.one(await start(), seed, report);
      await session.ask({ reset: true });
      report.seedsRun++;
    }
    if (options.coverage) {
      const result = report.coverage.check({ maxStutters: null, ...options.coverage });
      if (!result.ok) {
        throw new DriveFailure({
          seed: seeds.start, step: 0, failure: "coverage", inputs: [], trace: "", message: result.message,
        });
      }
    }
    return report;
  } finally {
    session.close();
  }
}

class Run {
  readonly #session: Session;
  readonly #inputs: readonly DriveInput[];
  readonly #strict: boolean;
  readonly #options: DriveOptions;
  readonly #probes: DriveInput[];

  constructor(session: Session, inputs: readonly DriveInput[], strict: boolean, options: DriveOptions) {
    this.#session = session;
    this.#inputs = inputs;
    this.#strict = strict;
    this.#options = options;
    this.#probes = inputs.map((i) => ({ action: i.action, args: i.args }));
  }

  async one(system: Adapter, seed: number, report: DriveReport): Promise<void> {
    const rng = new SplitMix64(seed);
    const lines: unknown[] = [];
    const given: DriveInput[] = [];
    let refusals = 0;
    const fail = (step: number, failure: DriveFailureKind, doc?: Answer, message?: string) =>
      new DriveFailure({
        seed, step, failure, inputs: given, trace: lines.map((l) => JSON.stringify(l) + "\n").join(""),
        report: doc ? toReport(doc) : undefined, message,
      });
    const call = async <T>(step: number, f: () => T | Promise<T>): Promise<T> => {
      try {
        return await f();
      } catch (err) {
        const failed = fail(step, "runtime", undefined, String(err));
        (failed as { cause?: unknown }).cause = err;
        throw failed;
      }
    };
    const observe = async (step: number) => sanitizeState(await call(step, () => system.observe()));
    const push = async (step: number, line: unknown) => {
      lines.push(line);
      const answer = await this.#session.ask({ push: line });
      if (answer.outcome.kind !== "took") throw fail(step, "conformance", answer);
    };

    await push(0, { state: await observe(0) });
    const live = this.#inputs.map(() => true);
    const steps = this.#options.steps ?? 20;
    for (let step = 1; step <= steps; step++) {
      const answers = await this.#session.ask({ enableds: this.#probes });
      if (answers.outcome.kind !== "answers") throw fail(step, "conformance", answers);
      const holds = (answers.answers ?? []).map((a) => a.outcome.holds);
      const indices = this.#inputs.map((_, i) => i).filter((i) => live[i]);
      const on = indices.filter((i) => holds[i] !== "none");
      const off = indices.filter((i) => holds[i] === "none");
      const every = this.#options.disabledEvery;
      const probeOff = off.length > 0 && every !== undefined && rng.below(every) === 0;
      const pool = probeOff || on.length === 0 ? off : on;
      if (pool.length === 0) break;
      const i = pool[rng.below(pool.length)]!;
      const input = this.#inputs[i]!;
      const { action, args } = input;
      given.push(input);
      const hooks = createRecorder({ isolateAsync: "strict" });
      const applied = await call(step, () => withRecorder(hooks, () => system.apply(action, args)));
      hooks.close();
      const seen: TraceState[] = hooks.trace.lines().flatMap((l) => (l.state ? [l.state] : []));
      if (system.saw) {
        const saw = system.saw.bind(system);
        seen.push(...(await call(step, saw)).map((s) => sanitizeState(s)));
      }
      const end = seen.length > 0 || applied.kind !== "unsupported" ? await observe(step) : {};
      if (seen.length > 0) await this.#inside(step, seen, end, lines, fail, action);
      switch (applied.kind) {
        case "took":
          await push(step, { action, args, state: end });
          report.steps++;
          report.taken[action] = (report.taken[action] ?? 0) + 1;
          break;
        case "refused":
          if (this.#strict && holds[i] === "all") {
            throw fail(step, "refused_enabled", undefined,
              `the system refused ${action}${JSON.stringify(args)} (${applied.why}), ` +
                "which the model enables in every state the run could be in");
          }
          // A refusal changes nothing: the state after is the state before.
          await push(step, { stutter: true, state: end });
          report.refused++;
          refusals++;
          break;
        case "unsupported":
          live[i] = false;
          report.unsupported++;
          break;
      }
    }
    const finish = await this.#session.ask({ finish: true });
    dump(seed, lines);
    if (finish.outcome.kind !== "matches") throw fail(steps, "conformance", finish);
    const done = toReport(finish);
    const coverage = done.coverage
      ? { ...done.coverage, stutters: Math.max(0, done.coverage.stutters - refusals) }
      : undefined;
    report.coverage.record({ ...done, coverage });
  }

  /** Check the states seen during a call, in order, and then the state after it, on a branch
   * forgotten afterwards: some behavior goes through each, from the state before the call,
   * and ends where the call left the system. The call's own line then follows the state
   * before it: the model takes the input to the state after. */
  async #inside(
    step: number,
    seen: readonly TraceState[],
    end: TraceState,
    lines: unknown[],
    fail: (step: number, failure: DriveFailureKind, doc?: Answer, message?: string) => DriveFailure,
    action: string,
  ): Promise<void> {
    await this.#session.ask({ mark: true });
    try {
      const states = [...seen, end];
      for (const [k, state] of states.entries()) {
        const line = { state };
        const answer = await this.#session.ask({ push: line });
        if (answer.outcome.kind !== "took") {
          lines.push(line);
          const what = k < seen.length
            ? `a state seen during ${action} is in no behavior of the model`
            : `the state after ${action} doesn't follow from those seen during it`;
          throw fail(step, "conformance", answer, `${what}:\n` + formatReportSummary(toReport(answer)));
        }
      }
    } finally {
      await this.#session.ask({ rewind: true });
    }
  }
}

function dump(seed: number, lines: readonly unknown[]): void {
  const folder = process.env[DUMP_ENV];
  if (!folder) return;
  mkdirSync(folder, { recursive: true });
  writeFileSync(join(folder, `${seed}.jsonl`), lines.map((l) => JSON.stringify(l) + "\n").join(""));
}
