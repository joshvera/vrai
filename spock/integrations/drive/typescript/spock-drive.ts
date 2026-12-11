/**
 * Drive a system from its spock spec, a step at a time, with nothing logged inside it (F0022).
 *
 * An adapter is the system under test as the spec sees it: `apply(action, args)` calls the
 * system's own API for one input and returns `took()`, `refused(why)` or `unsupported(why)`,
 * and `observe()` reads its state into the model's `State` shape (a field left out is
 * unknown). `drive` runs one fresh system per seed. Each step it asks the model which inputs
 * are enabled in the states the run could be in, picks one, applies it, observes, and pushes
 * the step to `spock trace --session`. The oracle is spock trace's: some behavior of the model
 * matches every observation.
 *
 * The picks match `spock_trace::drive` in Rust for the same seed.
 */

import { spawn, type ChildProcessWithoutNullStreams } from "node:child_process";
import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createInterface, type Interface } from "node:readline";

export const SEED_ENV = "SPOCK_DRIVE_SEED";
export const DUMP_ENV = "SPOCK_DRIVE_DUMP";

export type Applied =
  | { readonly kind: "took" }
  | { readonly kind: "refused"; readonly why: string }
  | { readonly kind: "unsupported"; readonly why: string };

export const took = (): Applied => ({ kind: "took" });
export const refused = (why = ""): Applied => ({ kind: "refused", why });
export const unsupported = (why = ""): Applied => ({ kind: "unsupported", why });

export interface Adapter {
  apply(action: string, args: unknown[]): Applied | Promise<Applied>;
  observe(): unknown | Promise<unknown>;
}

export interface Input {
  readonly action: string;
  readonly args: unknown[];
}

export interface Driven {
  seedsRun: number;
  steps: number;
  refused: number;
  unsupported: number;
  taken: Record<string, number>;
}

export interface DriveOptions {
  seeds?: { start: number; end: number };
  steps?: number;
  disabledEvery?: number;
  spock?: string;
}

/** A failed run: its seed (`SPOCK_DRIVE_SEED` replays it), the inputs, the trace as JSON lines
 * for `spock trace SPEC -`, and spock's report when it has one. */
export class DriveFailure extends Error {
  readonly seed: number;
  readonly step: number;
  readonly why: "spec" | "diverged" | "refused_enabled";
  readonly inputs: Input[];
  readonly trace: string;
  readonly report?: unknown;

  constructor(
    seed: number,
    step: number,
    why: DriveFailure["why"],
    inputs: Input[],
    trace: string,
    report?: unknown,
    detail?: string,
  ) {
    const shown = inputs.map((i) => `${i.action}${JSON.stringify(i.args)}`).join(", ");
    super(
      `seed ${seed} (replay with ${SEED_ENV}=${seed}) failed at step ${step}: ${why}\n` +
        `inputs: ${shown}\n${detail ?? JSON.stringify(report)}`,
    );
    this.seed = seed;
    this.step = step;
    this.why = why;
    this.inputs = inputs;
    this.trace = trace;
    this.report = report;
  }
}

const MASK = (1n << 64n) - 1n;

export class SplitMix64 {
  private state: bigint;
  constructor(seed: number) {
    this.state = BigInt(seed) & MASK;
  }
  next(): bigint {
    this.state = (this.state + 0x9e3779b97f4a7c15n) & MASK;
    let z = this.state;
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

type Answer = { outcome: { kind: string; holds?: string; roles?: Record<string, { seen: string }> } } & Record<string, unknown>;

/** `spock trace SPEC --model MODEL --session`: one request per line, one answer each. */
export class Session {
  private readonly proc: ChildProcessWithoutNullStreams;
  private readonly lines: AsyncIterator<string>;
  private readonly reader: Interface;

  constructor(spec: string, model: string | undefined, spock?: string) {
    const args = ["trace", spec, ...(model ? ["--model", model] : []), "--session"];
    this.proc = spawn(spock ?? process.env.SPOCK_BIN ?? "spock", args);
    this.reader = createInterface({ input: this.proc.stdout });
    this.lines = this.reader[Symbol.asyncIterator]();
  }

  async ask(request: unknown): Promise<Answer> {
    this.proc.stdin.write(JSON.stringify(request) + "\n");
    const { value, done } = await this.lines.next();
    if (done) throw new Error("spock --session exited");
    return JSON.parse(value) as Answer;
  }

  close(): void {
    this.reader.close();
    this.proc.stdin.end();
  }
}

export async function drive(
  spec: string,
  model: string | undefined,
  start: () => Adapter | Promise<Adapter>,
  options: DriveOptions = {},
): Promise<Driven> {
  let seeds = options.seeds ?? { start: 0, end: 20 };
  const fixed = process.env[SEED_ENV];
  if (fixed) seeds = { start: Number(fixed), end: Number(fixed) + 1 };
  const session = new Session(spec, model, options.spock);
  try {
    const listed = await session.ask({ inputs: true });
    if (listed.outcome.kind !== "inputs") {
      throw new DriveFailure(seeds.start, 0, "spec", [], "", listed);
    }
    const inputs = listed.inputs as Input[];
    const roles = (await session.ask({ roles: true })).outcome.roles ?? {};
    const strict = Object.values(roles).every((r) => r.seen !== "hidden");
    const driven: Driven = { seedsRun: 0, steps: 0, refused: 0, unsupported: 0, taken: {} };
    for (let seed = seeds.start; seed < seeds.end; seed++) {
      await run(session, inputs, strict, await start(), seed, options, driven);
      await session.ask({ reset: true });
      driven.seedsRun++;
    }
    return driven;
  } finally {
    session.close();
  }
}

async function run(
  session: Session,
  inputs: Input[],
  strict: boolean,
  system: Adapter,
  seed: number,
  options: DriveOptions,
  driven: Driven,
): Promise<void> {
  const rng = new SplitMix64(seed);
  const lines: unknown[] = [];
  const given: Input[] = [];
  const fail = (step: number, why: DriveFailure["why"], report?: unknown, detail?: string) =>
    new DriveFailure(seed, step, why, given, lines.map((l) => JSON.stringify(l)).join("\n"), report, detail);
  const push = async (step: number, line: unknown) => {
    lines.push(line);
    const answer = await session.ask({ push: line });
    if (answer.outcome.kind !== "took") throw fail(step, "diverged", answer);
  };

  await push(0, { state: await system.observe() });
  const live = inputs.map(() => true);
  const probes = inputs.map((i) => ({ action: i.action, args: i.args }));
  const steps = options.steps ?? 20;
  for (let step = 1; step <= steps; step++) {
    const answers = await session.ask({ enableds: probes });
    if (answers.outcome.kind !== "answers") throw fail(step, "diverged", answers);
    const holds = (answers.answers as Answer[]).map((a) => a.outcome.holds);
    const indices = inputs.map((_, i) => i).filter((i) => live[i]);
    const on = indices.filter((i) => holds[i] !== "none");
    const off = indices.filter((i) => holds[i] === "none");
    const every = options.disabledEvery;
    const probeOff = off.length > 0 && every !== undefined && rng.below(every) === 0;
    const pool = probeOff || on.length === 0 ? off : on;
    if (pool.length === 0) break;
    const i = pool[rng.below(pool.length)];
    const { action, args } = inputs[i];
    given.push(inputs[i]);
    const applied = await system.apply(action, args);
    switch (applied.kind) {
      case "took":
        await push(step, { action, args, state: await system.observe() });
        driven.steps++;
        driven.taken[action] = (driven.taken[action] ?? 0) + 1;
        break;
      case "refused":
        if (strict && holds[i] === "all") {
          throw fail(step, "refused_enabled", undefined,
            `the system refused ${action}${JSON.stringify(args)} (${applied.why}), ` +
              "which the model enables in every state the run could be in");
        }
        // A refusal changes nothing: the state after is the state before.
        await push(step, { stutter: true, state: await system.observe() });
        driven.refused++;
        break;
      case "unsupported":
        live[i] = false;
        driven.unsupported++;
        break;
    }
  }
  const finish = await session.ask({ finish: true });
  dump(seed, lines);
  if (finish.outcome.kind !== "matches") throw fail(steps, "diverged", finish);
}

function dump(seed: number, lines: unknown[]): void {
  const folder = process.env[DUMP_ENV];
  if (!folder) return;
  mkdirSync(folder, { recursive: true });
  writeFileSync(join(folder, `${seed}.jsonl`), lines.map((l) => JSON.stringify(l) + "\n").join(""));
}
