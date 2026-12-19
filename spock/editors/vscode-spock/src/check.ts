// Runs `spock check` on one saved file and turns its machine-readable output into results the
// editor may show. No `vscode` import, so tests run it under plain Node against a real spock.
//
// A result is returned only when it is bound to this invocation and to the bytes of the file the
// checker read (docs/check-integration.md). Anything that does not hold is `stale` or `failed`,
// never a verdict.
import { spawn } from 'node:child_process';
import { isObject, parseJson, sha256, text, type Json } from './wire';
import { publication, type Report } from './publication';
import { mkdtemp, readFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { basename, dirname, join } from 'node:path';

export const CHECK_SETTING = 'spock.experimental.check';
export const CHECK_MODEL_SETTING = 'spock.experimental.checkModel';
export const DEFAULT_TIMEOUT_MS = 300_000;

function render(value: Json): string {
  if (typeof value === 'string') return value;
  if (typeof value === 'bigint') return value.toString();
  if (Array.isArray(value)) return `[${value.map(item => (typeof item === 'string' ? JSON.stringify(item) : render(item))).join(',')}]`;
  if (isObject(value)) {
    return `{${Object.entries(value).map(([k, v]) => `${JSON.stringify(k)}:${typeof v === 'string' ? JSON.stringify(v) : render(v)}`).join(',')}}`;
  }
  return JSON.stringify(value);
}

/** A position in the document: zero-based line and UTF-16 character, as VS Code counts them. */
export interface Position {
  line: number;
  character: number;
}

export interface Range {
  start: Position;
  end: Position;
}

/** Where a failure is shown. `declaration` is verified source; `file` is a plain statement that none is. */
export type Location =
  | { kind: 'declaration'; file: string; range: Range; selected: string }
  | { kind: 'file'; module: string | null };

/** One state of the counterexample, as the checker reported it. */
export interface TraceStep {
  index: number;
  /** The action taken to reach this state; null for the initial state. */
  action: string | null;
  args: string[];
  fields: { name: string; value: string }[];
  /** Names of the fields whose value differs from the previous state. */
  changed: string[];
  /** Failures the checker attributes to this state (`detail.state`), with their locations if verified. */
  failures: Finding[];
}

export interface Finding {
  code: string;
  message: string;
  /** The reported state the failure was observed at, when the checker named one. */
  state: number | null;
  location: Location;
}

/** What the checker said about one model. Never a certification: this is the Rust engine alone. */
export type ModelResult =
  | { kind: 'clean'; model: string }
  /** `expected` is the model's own `expect`, which makes the exit code 0 although the model is not safe. */
  | { kind: 'violation'; model: string; expected: boolean; invariant: string; findings: Finding[]; trace: TraceStep[] }
  | { kind: 'error'; model: string | null; message: string }
  | { kind: 'other'; model: string; outcome: string };

export type CheckResult =
  | { kind: 'done'; models: ModelResult[]; sources: ReadonlyMap<string, Buffer> }
  | { kind: 'stale'; reason: string }
  | { kind: 'failed'; message: string };

export interface CheckOptions {
  /** The spock executable. */
  spock: string;
  /** The saved file to check. */
  file: string;
  model?: string;
  env?: NodeJS.ProcessEnv;
  /** Cancels the run and kills the checker. */
  signal?: AbortSignal;
  /** Asked once the checker exits: whether the document is still the one the run started from. */
  isCurrent?: () => boolean;
  timeoutMs?: number;
  documentText?: string;
}

/** A report with every field the verdict rests on present and well typed, or why not. */
function parseReport(line: string): Report | string {
  const json = parseJson(line);
  if (!isObject(json) || json.version !== 1n) return 'unrecognized report';
  const { outcome, spec, model, unchecked, trace } = json;
  const kind = isObject(outcome) ? text(outcome.kind) : undefined;
  if (!isObject(outcome) || kind === undefined) return 'the report has no outcome';
  if (typeof spec !== 'string') return 'the report names no spec';
  if (model !== null && typeof model !== 'string') return 'the report\'s model is malformed';
  if (typeof json.expectation_matched !== 'boolean' || typeof json.passed !== 'boolean') {
    return 'the report\'s expectation fields are malformed';
  }
  if (!Array.isArray(unchecked) || !Array.isArray(trace)) return 'the report\'s unchecked or trace field is malformed';
  if (model === null && kind !== 'error') return 'the report names no model';
  return {
    line,
    spec,
    model,
    outcome: kind,
    invariant: text(outcome.name) ?? null,
    expectationMatched: json.expectation_matched,
    unchecked: unchecked.length,
    message: text(outcome.message) ?? null,
    trace,
  };
}

function show(value: Json): string {
  return render(value);
}

/** The states of the report's trace, or undefined when the trace is not the shape the checker documents. */
function parseTrace(raw: Json[], findings: Finding[]): TraceStep[] | undefined {
  const steps: TraceStep[] = [];
  for (const [index, entry] of raw.entries()) {
    if (!isObject(entry) || !isObject(entry.state) || !Array.isArray(entry.args)) return undefined;
    const action = entry.action;
    if (action !== null && typeof action !== 'string') return undefined;
    const fields = Object.entries(entry.state).map(([name, value]) => ({ name, value: show(value) }));
    const previous = steps[index - 1]?.fields ?? [];
    const changed = index === 0
      ? []
      : fields.filter(f => previous.find(p => p.name === f.name)?.value !== f.value).map(f => f.name);
    steps.push({
      index,
      action,
      args: entry.args.map(show),
      fields,
      changed,
      failures: findings.filter(f => f.state === index),
    });
  }
  return steps;
}

interface Run {
  code: number | null;
  stdout: string;
  stderr: string;
  aborted: boolean;
  timedOut: boolean;
  spawnError: string | null;
}

function execute(command: string, args: string[], cwd: string, options: CheckOptions): Promise<Run> {
  return new Promise(resolve => {
    const run: Run = { code: null, stdout: '', stderr: '', aborted: false, timedOut: false, spawnError: null };
    const child = spawn(command, args, { cwd, env: options.env ?? process.env, stdio: ['ignore', 'pipe', 'pipe'] });
    const stop = (): void => {
      child.kill('SIGKILL');
    };
    const timer = setTimeout(() => {
      run.timedOut = true;
      stop();
    }, options.timeoutMs ?? DEFAULT_TIMEOUT_MS);
    const abort = (): void => {
      run.aborted = true;
      stop();
    };
    if (options.signal?.aborted) abort();
    options.signal?.addEventListener('abort', abort, { once: true });
    child.stdout.setEncoding('utf8');
    child.stderr.setEncoding('utf8');
    child.stdout.on('data', chunk => (run.stdout += chunk));
    child.stderr.on('data', chunk => (run.stderr += chunk));
    child.on('error', error => {
      run.spawnError = error.message;
    });
    child.on('close', code => {
      clearTimeout(timer);
      options.signal?.removeEventListener('abort', abort);
      run.code = code;
      resolve(run);
    });
  });
}

function failed(message: string): CheckResult {
  return { kind: 'failed', message };
}

function stale(reason: string): CheckResult {
  return { kind: 'stale', reason };
}

export function matchesDocument(bytes: Buffer, document: string): boolean {
  const normalize = (value: string): string => value.replace(/^\uFEFF/, '').replaceAll('\r\n', '\n');
  return normalize(bytes.toString('utf8')) === normalize(document);
}

/** Runs `spock check` on `options.file` and returns only results bound to this run and file. */
export async function runCheck(options: CheckOptions): Promise<CheckResult> {
  const entry = basename(options.file);
  const before = await readFile(options.file).catch(() => undefined);
  if (before === undefined) return failed(`${options.file} could not be read`);
  if (options.documentText !== undefined && !matchesDocument(before, options.documentText)) {
    return stale('the document is not the file that would be checked');
  }
  const entryDigest = sha256(before);
  const dir = await mkdtemp(join(tmpdir(), 'spock-check-'));
  try {
    const diagnostics = join(dir, 'diagnostics.jsonl');
    const requested = options.model !== undefined && options.model !== '' ? options.model : undefined;
    const args = ['check', '--local', '--json', '--no-cache'];
    if (requested !== undefined) args.push('--model', requested);
    args.push('--diagnostics-json', diagnostics, entry);
    const run = await execute(options.spock, args, dirname(options.file), options);
    if (run.aborted) return stale('the run was superseded');
    if (run.spawnError !== null) return failed(`could not start ${options.spock}: ${run.spawnError}`);
    if (run.timedOut) return failed('the check timed out');
    if (run.code === null) return failed('the checker was killed by a signal');

    // Binding: the file the checker read is the file we hashed, and the editor still shows it.
    const after = await readFile(options.file).catch(() => undefined);
    if (after === undefined || sha256(after) !== entryDigest) return stale('the file changed during the check');
    if (options.isCurrent?.() === false) return stale('the document changed during the check');

    const lines = run.stdout === '' ? [] : run.stdout.split('\n');
    if (lines.length && lines.pop() !== '') return failed('incomplete report stream');
    const reports: Report[] = [];
    for (const line of lines) {
      const report = parseReport(line);
      if (typeof report === 'string') return failed(`${report}: ${run.stderr.trim() || line.slice(0, 200)}`);
      if (report.spec !== entry) return failed(`the report is for ${report.spec}, not ${entry}`);
      if (requested !== undefined && report.model !== null && report.model !== requested) {
        return failed(`the report is for model ${report.model}, not ${requested}`);
      }
      reports.push(report);
    }
    if (reports.length === 0) {
      return failed(`no report (exit ${run.code}): ${run.stderr.trim().split('\n').slice(-3).join(' ') || 'no output'}`);
    }

    const verified = await publication(options.file, before, diagnostics, run.stderr, run.code, reports);
    if (verified.kind !== 'verified') return verified;
    const models = reports.map((report, index): ModelResult => {
      const { status, findings } = verified.results[index];
      if (status === 'success' && report.outcome === 'ok' && report.model !== null && !report.unchecked) {
        return { kind: 'clean', model: report.model };
      }
      if (report.outcome === 'error') {
        return { kind: 'error', model: report.model, message: report.message ?? 'the checker reported an error' };
      }
      if (findings.length && report.model !== null) {
        const trace = parseTrace(report.trace, findings);
        if (trace === undefined) return { kind: 'error', model: report.model, message: 'the report\'s trace is malformed' };
        return {
          kind: 'violation',
          model: report.model,
          expected: report.expectationMatched,
          invariant: report.invariant ?? '',
          findings,
          trace,
        };
      }
      const outcome = report.unchecked && report.outcome === 'ok' ? 'unchecked claims' : report.outcome;
      return { kind: 'other', model: report.model ?? '', outcome: `${status} (${outcome})` };
    });
    if (options.signal?.aborted || options.isCurrent?.() === false) return stale('the check was superseded');
    return { kind: 'done', models, sources: verified.sources };
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
}
