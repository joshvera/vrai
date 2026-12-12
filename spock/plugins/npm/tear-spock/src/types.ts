/** Positional arguments for an action step, matching `spock trace` JSON encoding. */
export type TraceArgs = readonly unknown[];

/** Plain JSON object representing an observed `State` (partial or complete). */
export type TraceState = Readonly<Record<string, unknown>>;

/** One NDJSON line accepted by `spock trace`. */
export type TraceLine = Readonly<{
  /** Optional action name (omitted on the initial state or for wildcard/concurrent steps). */
  action?: string | undefined;
  /** Optional positional arguments to `action`. */
  args?: TraceArgs | undefined;
  /** Observed state fields (missing fields or `null` act as wildcards in `spock trace`). */
  state?: TraceState | undefined;
}>;

/** Source location reported by `spock` diagnostics. */
export type SpockLocation = Readonly<{
  file: string;
  line: number;
  column: number;
  end_line?: number | undefined;
  end_column?: number | undefined;
}>;

/** A single state step in a `spock` JSON trace or matched behavior. */
export type SpockStep = Readonly<{
  action: string | null;
  args: readonly unknown[];
  state: Readonly<Record<string, unknown>>;
}>;

/** Outcome union emitted by `spock trace --json` (version 1). */
export type TraceOutcome =
  | Readonly<{ kind: "matches" }>
  | Readonly<{ kind: "diverges"; line: number }>
  | Readonly<{ kind: "invariant"; name: string; line: number }>
  | Readonly<{ kind: "step_property"; name: string; line: number }>
  | Readonly<{ kind: "coverage"; line?: number | null | undefined; message?: string | undefined }>
  | Readonly<{
      kind: "error";
      message: string;
      line: number | null;
      location: SpockLocation | null;
    }>;

/** JSON report emitted by `spock trace --json` (version 1). */
export type TraceReport = Readonly<{
  version: number;
  spec: string;
  model: string | null;
  trace: string;
  outcome: TraceOutcome;
  states: number;
  matched: number;
  most: number;
  generated: number;
  seconds: number;
  behavior: readonly SpockStep[];
}>;

/** Input accepted by `checkTrace` / `assertConforms`. */
export type TraceInput = SpockRecorder | readonly TraceLine[] | string;

/** Lightweight in-memory recorder for observed post-states. */
export interface SpockRecorder {
  /** Record the initial observed state (must be the first observation in a trace). */
  init(state: TraceState): SpockRecorder;
  /** Record a subsequent step with optional action name, args, and observed post-state. */
  step(
    state: TraceState,
    action?: string | undefined,
    args?: TraceArgs | undefined,
  ): SpockRecorder;
  /** Append a raw `TraceLine` directly. */
  push(line: TraceLine): SpockRecorder;
  /** Snapshot the recorded lines. */
  lines(): readonly TraceLine[];
  /** Serialize to NDJSON (validating every value for strict JSON faithfulness). */
  toNdjson(): string;
  /** Number of recorded lines. */
  readonly length: number;
}

/** Tear-compatible assertion failure payload (`FailureWire` in `@anomaly/tear`). */
export type TearFailurePayload = Readonly<{
  name?: string | undefined;
  message: string;
  expected?: unknown;
  observed?: unknown;
}>;

/** Options for locating the `spock` CLI executable. */
export type FindBinaryOptions = Readonly<{
  /** Explicit path to a native `spock` executable. */
  spockBin?: string | undefined;
  /** Directory `spock-cli` is resolved from. Defaults to `process.cwd()`. */
  rootDir?: string | undefined;
}>;

/** Options for running `spock trace` conformance validation. */
export type CheckTraceOptions = Readonly<{
  /** Path to the `.spock` specification file (resolved relative to `rootDir` if relative). */
  spec: string;
  /** Model name inside `spec` (optional when `spec` defines a single model). */
  model?: string | undefined;
  /** Maximum active candidate states tracked per line (`--max-states`). */
  maxStates?: number | undefined;
  /** Explicit import root (`--root`). */
  root?: string | undefined;
  /** Base directory for resolving relative `spec` / `root` paths. Defaults to `process.cwd()`. */
  rootDir?: string | undefined;
  /** Explicit path to the `spock` executable. */
  spockBin?: string | undefined;
  /** Per-invocation timeout in milliseconds. Defaults to `15_000`. */
  timeoutMs?: number | undefined;
}>;

/** Structural view of `@anomaly/tear/mbt`'s `World` passed to `act` and `check`. */
export interface TearWorldLike<State = unknown, Snapshots = Record<string, unknown>> {
  state: State;
  readonly step: number;
  readonly seed: bigint;
  readonly bug?: string | undefined;
  readonly nowNs: bigint;
  readonly snapshots: Snapshots;
  readonly hosts: Record<string, { send(action: unknown): unknown }>;
  readonly services: Record<string, { reply(call: string, part: unknown): void }>;
  readonly env: {
    hold(link: string): void;
    release(link: string): void;
    advance(ms: number): void;
    cut(link: string): void;
    restart(host: string): void;
    evict(node: string): void;
  };
}

/** Structural view of a `@anomaly/tear/mbt` `Test` object returned by `test({...})`. */
export interface TearTestLike<
  Act = unknown,
  State = unknown,
  Snapshots = Record<string, unknown>,
> {
  readonly kind?: "tear-test" | undefined;
  readonly id: string;
  readonly description?: string | undefined;
  readonly maxSteps?: number | undefined;
  readonly bug?: string | undefined;
  readonly services?: readonly string[] | undefined;
  readonly links?: Record<string, readonly string[]> | undefined;
  readonly horizonMs?: number | undefined;
  readonly concurrency?: number | undefined;
  readonly allowPending?: boolean | undefined;
  readonly hosts: Record<string, unknown>;
  readonly state?: (() => State) | undefined;
  readonly choices: (w: TearWorldLike<State, Snapshots>) => unknown;
  readonly act?: ((w: TearWorldLike<State, Snapshots>, action: Act) => void | Promise<void>) | undefined;
  readonly reply?:
    | ((w: TearWorldLike<State, Snapshots>, sent: unknown, reply: unknown) => void | Promise<void>)
    | undefined;
  readonly check?: ((w: TearWorldLike<State, Snapshots>) => void | Promise<void>) | undefined;
}

/** Mapped Spock step label returned by `WithSpockOptions.action` or `WithSpockOptions.step`. */
export type MappedAction =
  | string
  | Readonly<{ action: string; args?: TraceArgs | undefined }>
  | undefined;

/** Options for wrapping a Tear MBT `Test` with `withSpock(test, options)`. */
export type WithSpockOptions<
  Act = unknown,
  State = unknown,
  Snapshots = Record<string, unknown>,
> = CheckTraceOptions &
  Readonly<{
    /**
     * Extract the observed Spock `State` fields from Tear's quiet world (`w.snapshots`, etc.).
     * Must read real post-state from the implementation, never model predictions.
     */
    observe: (w: TearWorldLike<State, Snapshots>) => TraceState;
    /**
     * Optional mapper from a single Tear action to a Spock action name (and optional args).
     * Omit (or return `undefined`) to let `spock trace` match any action or hidden steps.
     * Ignored when a concurrent step (`concurrency >= 2`) executes multiple actions in one tick
     * unless `step` is provided.
     */
    action?: ((act: Act, w: TearWorldLike<State, Snapshots>) => MappedAction) | undefined;
    /**
     * Optional mapper for an entire step's action list (supports `concurrency >= 2`).
     * Takes precedence over `action` when provided.
     */
    step?:
      | ((actions: readonly Act[], w: TearWorldLike<State, Snapshots>) => MappedAction)
      | undefined;
    /**
     * When to invoke `spock trace` during a trial:
     * - `"every-step"` (default): validates after boot and every step so failures stop at the
     *   exact offending step and Tear shrinks to the minimal failing sequence.
     * - `"end"`: validates only when `w.step === test.maxSteps` (or on boot if `maxSteps` is unset).
     * - Predicate `(w) => boolean`: custom validation schedule.
     */
    validate?:
      | "every-step"
      | "end"
      | ((w: TearWorldLike<State, Snapshots>) => boolean)
      | undefined;
  }>;
