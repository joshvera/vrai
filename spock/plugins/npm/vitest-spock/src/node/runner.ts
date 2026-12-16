import { spawn } from "node:child_process";
import { isAbsolute, resolve } from "node:path";
import type {
  MissingBinaryPolicy,
  SpockLocation,
  SpockTransport,
  TraceCheckRequest,
  TraceReport,
} from "../types.js";
import { findSpockBinary } from "./binary.js";

export type NodeRunnerOptions = Readonly<{
  /** Base directory for resolving relative `.spock` paths. Defaults to `process.cwd()`. */
  rootDir?: string | undefined;
  /** Source root for `use` imports (`--root`). */
  root?: string | undefined;
  /** Maximum candidate states tracked per trace line (`--max-states`). */
  maxStates?: number | undefined;
  /** Explicit path to the `spock` executable. */
  spockBin?: string | undefined;
  /** Default policy when the `spock` binary cannot be found. Defaults to `"fail"`. */
  onMissingBinary?: MissingBinaryPolicy | undefined;
  /** Default timeout in milliseconds per `spock` invocation. Defaults to `30_000`. */
  timeoutMs?: number | undefined;
  /** Trace checks run locally. Requesting a daemon returns an error. */
  daemon?: boolean | undefined;
  /** A configured socket is unsupported even when daemon is false. */
  socket?: string | undefined;
}>;

export type CheckCommandOptions = Readonly<{
  model?: string | undefined;
  symbolic?: boolean | undefined;
  depth?: number | undefined;
  solver?: "z3" | "cvc5" | undefined;
  noCache?: boolean | undefined;
  timeoutMs?: number | undefined;
  rootDir?: string | undefined;
  spockBin?: string | undefined;
}>;

export type ProveCommandOptions = Readonly<{
  model?: string | undefined;
  solver?: "z3" | "cvc5" | undefined;
  timeoutSeconds?: number | undefined;
  timeoutMs?: number | undefined;
  rootDir?: string | undefined;
  spockBin?: string | undefined;
}>;

export type SpockCliJsonReport = Readonly<Record<string, unknown>> & {
  readonly version: number;
  readonly spec: string;
  readonly model: string | null;
  readonly outcome: Readonly<{ kind: string; [key: string]: unknown }>;
};

function resolveSpecPath(spec: string, rootDir?: string | undefined): string {
  if (isAbsolute(spec)) return spec;
  return resolve(rootDir ?? process.cwd(), spec);
}

const MAX_STDOUT_BYTES = 4 * 1024 * 1024;
const MAX_STDERR_BYTES = 64 * 1024;

function spawnSpock(
  bin: string,
  args: readonly string[],
  input: string | undefined,
  timeoutMs: number,
): Promise<{ status: number; stdout: string; stderr: string }> {
  return new Promise((resolvePromise, reject) => {
    const child = spawn(bin, [...args], {
      stdio: ["pipe", "pipe", "pipe"],
      env: { ...process.env, NO_COLOR: "1" },
    });
    const stdoutChunks: Buffer[] = [];
    const stderrChunks: Buffer[] = [];
    let stdoutBytes = 0;
    let stderrBytes = 0;
    let settled = false;

    const fail = (err: Error): void => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      try {
        child.kill("SIGKILL");
      } catch {
        // Ignore kill errors if the child already exited.
      }
      reject(err);
    };

    const timer = setTimeout(() => {
      fail(new Error(`spock timed out after ${timeoutMs} ms (${args.join(" ")})`));
    }, timeoutMs);
    timer.unref?.();

    child.stdout.on("data", (chunk: Buffer) => {
      stdoutBytes += chunk.length;
      if (stdoutBytes > MAX_STDOUT_BYTES) {
        fail(new Error(`spock stdout exceeded ${MAX_STDOUT_BYTES} bytes`));
        return;
      }
      stdoutChunks.push(chunk);
    });
    child.stderr.on("data", (chunk: Buffer) => {
      stderrBytes += chunk.length;
      if (stderrBytes > MAX_STDERR_BYTES) {
        fail(new Error(`spock stderr exceeded ${MAX_STDERR_BYTES} bytes`));
        return;
      }
      stderrChunks.push(chunk);
    });
    // Ignore EPIPE when spock exits early on a spec or parse error.
    child.stdin.on("error", () => {});
    child.on("error", (err) => fail(err));
    child.on("close", (code) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      resolvePromise({
        status: code ?? 1,
        stdout: Buffer.concat(stdoutChunks).toString("utf8"),
        stderr: Buffer.concat(stderrChunks).toString("utf8"),
      });
    });

    if (input !== undefined) {
      child.stdin.end(input, "utf8");
    } else {
      child.stdin.end();
    }
  });
}

function errorReport(
  spec: string,
  model: string | null,
  message: string,
  location: SpockLocation | null = null,
): TraceReport {
  return {
    version: 1,
    spec,
    model,
    trace: "-",
    outcome: { kind: "error", message, location, line: null },
    states: 0,
    matched: 0,
    most: 0,
    generated: 0,
    seconds: 0,
    behavior: [],
  };
}

function skippedReport(spec: string, model: string | null, reason: string): TraceReport {
  return {
    version: 1,
    spec,
    model,
    trace: "-",
    outcome: { kind: "skipped", reason },
    states: 0,
    matched: 0,
    most: 0,
    generated: 0,
    seconds: 0,
    behavior: [],
  };
}

function parseTraceJson(
  stdout: string,
  stderr: string,
  status: number,
  spec: string,
  model: string | null,
): TraceReport {
  const trimmed = stdout.trim();
  if (trimmed.length > 0) {
    try {
      const parsed = JSON.parse(trimmed) as Partial<TraceReport>;
      if (parsed && typeof parsed === "object" && parsed.outcome && typeof parsed.outcome.kind === "string") {
        return parsed as TraceReport;
      }
    } catch {
      // Fall through to error report below.
    }
  }
  const combined = `${stdout}\n${stderr}`.trim();
  return errorReport(
    spec,
    model,
    combined.length > 0 ? combined : `spock trace exited with status ${status}`,
  );
}

/** Run `spock trace <spec> - [--model <model>] --json` on the Node host. */
export async function runSpockTrace(
  request: TraceCheckRequest,
  options?: NodeRunnerOptions | undefined,
): Promise<TraceReport> {
  const model = request.model ?? null;
  const daemon = request.daemon ?? options?.daemon;
  // A local override does not clear a socket configured on the transport.
  if (daemon === true || request.socket || options?.socket) {
    return errorReport(
      request.spec,
      model,
      "spock trace checks run locally. Omit the socket and set daemon to false or leave it unset.",
    );
  }

  const rootDir = options?.rootDir ?? process.cwd();
  const bin = findSpockBinary({ spockBin: options?.spockBin, rootDir });
  const missingPolicy = request.onMissingBinary ?? options?.onMissingBinary ?? "fail";
  if (bin === null) {
    const reason =
      "spock binary not found (install `spock-cli` via npm/bun or `cargo install spock-cli`, or set SPOCK_BIN)";
    if (missingPolicy === "skip") {
      return skippedReport(request.spec, model, reason);
    }
    return errorReport(request.spec, model, reason);
  }

  const specPath = resolveSpecPath(request.spec, rootDir);
  const args: string[] = ["trace", specPath, "-"];
  if (request.model) {
    args.push("--model", request.model);
  }
  const root = request.root ?? options?.root;
  if (root) {
    args.push("--root", resolveSpecPath(root, rootDir));
  }
  const maxStates = request.maxStates ?? options?.maxStates;
  if (maxStates !== undefined) {
    args.push("--max-states", String(maxStates));
  }
  if (daemon === false) args.push("--no-daemon");
  args.push("--json");

  const timeoutMs = request.timeoutMs ?? options?.timeoutMs ?? 30_000;
  try {
    const { status, stdout, stderr } = await spawnSpock(bin, args, request.ndjson, timeoutMs);
    return parseTraceJson(stdout, stderr, status, request.spec, model);
  } catch (err) {
    const message = err instanceof Error ? err.message : String(err);
    return errorReport(request.spec, model, message);
  }
}

/** Run `spock check <spec> --json` on the Node host. */
export async function runSpockCheck(
  spec: string,
  options?: CheckCommandOptions | undefined,
): Promise<{ status: number; report: SpockCliJsonReport | null; stdout: string; stderr: string }> {
  const rootDir = options?.rootDir ?? process.cwd();
  const bin = findSpockBinary({ spockBin: options?.spockBin, rootDir });
  if (bin === null) {
    throw new Error("spock binary not found (install `spock-cli` or set SPOCK_BIN)");
  }
  // Transport reports are actual engine outcomes, not model-regression expectations.
  const args: string[] = ["check", resolveSpecPath(spec, rootDir), "--ignore-expect"];
  if (options?.model) args.push("--model", options.model);
  if (options?.symbolic) args.push("--symbolic");
  if (options?.depth !== undefined) args.push("--depth", String(options.depth));
  if (options?.solver) args.push("--solver", options.solver);
  if (options?.noCache) args.push("--no-cache");
  args.push("--json");

  const { status, stdout, stderr } = await spawnSpock(bin, args, undefined, options?.timeoutMs ?? 60_000);
  let report: SpockCliJsonReport | null = null;
  try {
    report = JSON.parse(stdout) as SpockCliJsonReport;
  } catch {
    report = null;
  }
  return { status, report, stdout, stderr };
}

/** Run `spock prove <spec> --json` on the Node host. */
export async function runSpockProve(
  spec: string,
  options?: ProveCommandOptions | undefined,
): Promise<{ status: number; report: SpockCliJsonReport | null; stdout: string; stderr: string }> {
  const rootDir = options?.rootDir ?? process.cwd();
  const bin = findSpockBinary({ spockBin: options?.spockBin, rootDir });
  if (bin === null) {
    throw new Error("spock binary not found (install `spock-cli` or set SPOCK_BIN)");
  }
  const args: string[] = ["prove", resolveSpecPath(spec, rootDir), "--ignore-expect"];
  if (options?.model) args.push("--model", options.model);
  if (options?.solver) args.push("--solver", options.solver);
  if (options?.timeoutSeconds !== undefined) args.push("--timeout", String(options.timeoutSeconds));
  args.push("--json");

  const { status, stdout, stderr } = await spawnSpock(bin, args, undefined, options?.timeoutMs ?? 120_000);
  let report: SpockCliJsonReport | null = null;
  try {
    report = JSON.parse(stdout) as SpockCliJsonReport;
  } catch {
    report = null;
  }
  return { status, report, stdout, stderr };
}

/** Create a Node-side `SpockTransport` backed directly by the local `spock` binary. */
export function createNodeTransport(options?: NodeRunnerOptions | undefined): SpockTransport {
  return {
    name: "node",
    checkTrace(request) {
      return runSpockTrace(request, options);
    },
  };
}
