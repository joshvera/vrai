// Runs `spock check` on one saved file and turns its machine-readable output into results the
// editor may show. No `vscode` import, so tests run it under plain Node against a real spock.
//
// A result is returned only when it is bound to this invocation and to the bytes of the file the
// checker read (docs/check-integration.md). Anything that does not hold is `stale` or `failed`,
// never a verdict.
import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtemp, readFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { basename, dirname, join } from 'node:path';

export const CHECK_SETTING = 'spock.experimental.check';
export const CHECK_MODEL_SETTING = 'spock.experimental.checkModel';
export const DEFAULT_TIMEOUT_MS = 300_000;

type Json = null | boolean | number | string | Json[] | { [key: string]: Json };
type JsonObject = { [key: string]: Json };

function isObject(value: Json | undefined): value is JsonObject {
  return typeof value === 'object' && value !== null && !Array.isArray(value);
}

function parseJson(text: string): Json | undefined {
  try {
    const value: Json = JSON.parse(text);
    return value;
  } catch {
    return undefined;
  }
}

function text(value: Json | undefined): string | undefined {
  return typeof value === 'string' ? value : undefined;
}

function sha256(bytes: Uint8Array | string): string {
  return createHash('sha256').update(bytes).digest('hex');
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
  | { kind: 'declaration'; range: Range; selected: string }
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
  | { kind: 'safe'; model: string }
  /** `expected` is the model's own `expect`, which makes the exit code 0 although the model is not safe. */
  | { kind: 'violation'; model: string; expected: boolean; invariant: string; findings: Finding[]; trace: TraceStep[] }
  | { kind: 'error'; model: string | null; message: string }
  | { kind: 'other'; model: string; outcome: string };

export type CheckResult =
  | { kind: 'done'; models: ModelResult[] }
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
}

/** The UTF-16 position of byte `offset` in `bytes`, which must be UTF-8 text. */
export function positionAt(bytes: Buffer, offset: number): Position {
  const before = bytes.subarray(0, offset).toString('utf8');
  const line = before.split('\n').length - 1;
  return { line, character: before.length - (before.lastIndexOf('\n') + 1) };
}

interface Report {
  line: string;
  model: string;
  outcome: string;
  invariant: string | null;
  expectationMatched: boolean;
  unchecked: number;
  message: string | null;
  trace: Json[] | undefined;
}

function parseReport(line: string): Report | undefined {
  const json = parseJson(line);
  if (!isObject(json) || json.version !== 1) return undefined;
  const outcome = json.outcome;
  if (!isObject(outcome)) return undefined;
  const kind = text(outcome.kind);
  if (kind === undefined) return undefined;
  return {
    line,
    model: text(json.model) ?? '',
    outcome: kind,
    invariant: text(outcome.name) ?? null,
    expectationMatched: json.expectation_matched === true,
    unchecked: Array.isArray(json.unchecked) ? json.unchecked.length : 0,
    message: text(outcome.message) ?? null,
    trace: Array.isArray(json.trace) ? json.trace : undefined,
  };
}

function show(value: Json): string {
  return typeof value === 'string' ? value : JSON.stringify(value);
}

/** The states of the report's trace, or undefined when the trace is not the shape the checker documents. */
function parseTrace(raw: Json[] | undefined, findings: Finding[]): TraceStep[] | undefined {
  if (raw === undefined) return undefined;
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

interface Diagnostic {
  code: string;
  message: string;
  entry: string;
  entryDigest: string | undefined;
  model: string;
  state: number | null;
  module: string | null;
  span: { file: string; lo: number; hi: number; selected: string } | null;
  reportDigest: string | undefined;
}

function parseDiagnostic(line: string): Diagnostic | undefined {
  const json = parseJson(line);
  if (!isObject(json) || json.version !== 1) return undefined;
  const source = json.source;
  const model = json.model;
  if (!isObject(source) || !isObject(model)) return undefined;
  const entry = text(source.entry);
  const code = text(json.code);
  const message = text(json.message);
  const modelName = text(model.name);
  if (entry === undefined || code === undefined || message === undefined || modelName === undefined) return undefined;
  const files = source.files;
  const claim = json.claim;
  const detail = json.detail;
  const evidence = Array.isArray(json.evidence) ? json.evidence[0] : undefined;
  const span = json.span;
  let located: Diagnostic['span'] = null;
  if (isObject(span)) {
    const file = text(span.file);
    const selected = text(span.selected);
    const { lo, hi } = span;
    if (file === undefined || selected === undefined || typeof lo !== 'number' || typeof hi !== 'number') return undefined;
    located = { file, lo, hi, selected };
  } else if (span !== null) {
    return undefined;
  }
  return {
    code,
    message,
    entry,
    entryDigest: isObject(files) ? text(files[entry]) : undefined,
    model: modelName,
    state: isObject(detail) && typeof detail.state === 'number' ? detail.state : null,
    module: isObject(claim) ? (text(claim.module) ?? null) : null,
    span: located,
    reportDigest: isObject(evidence) ? text(evidence.sha256) : undefined,
  };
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

function finding(diagnostic: Diagnostic, bytes: Buffer): Finding {
  const { span } = diagnostic;
  const base = { code: diagnostic.code, message: diagnostic.message, state: diagnostic.state };
  if (span === null) return { ...base, location: { kind: 'file', module: diagnostic.module } };
  const range = { start: positionAt(bytes, span.lo), end: positionAt(bytes, span.hi) };
  return { ...base, location: { kind: 'declaration', range, selected: span.selected } };
}

/** Runs `spock check` on `options.file` and returns only results bound to this run and file. */
export async function runCheck(options: CheckOptions): Promise<CheckResult> {
  const entry = basename(options.file);
  const before = await readFile(options.file).catch(() => undefined);
  if (before === undefined) return failed(`${options.file} could not be read`);
  const entryDigest = sha256(before);
  const dir = await mkdtemp(join(tmpdir(), 'spock-check-'));
  try {
    const diagnostics = join(dir, 'diagnostics.jsonl');
    const args = ['check', '--json', '--no-cache'];
    if (options.model !== undefined && options.model !== '') args.push('--model', options.model);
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

    const lines = run.stdout.split('\n').filter(line => line !== '');
    const reports: Report[] = [];
    for (const line of lines) {
      const report = parseReport(line);
      if (report === undefined) return failed(`unrecognized checker output: ${run.stderr.trim() || line.slice(0, 200)}`);
      reports.push(report);
    }
    if (reports.length === 0) {
      return failed(`no report (exit ${run.code}): ${run.stderr.trim().split('\n').slice(-3).join(' ') || 'no output'}`);
    }

    const raw = await readFile(diagnostics, 'utf8').catch(() => '');
    const parsed: Diagnostic[] = [];
    for (const line of raw.split('\n').filter(l => l !== '')) {
      const diagnostic = parseDiagnostic(line);
      if (diagnostic === undefined) return failed('the diagnostics file is truncated or malformed');
      parsed.push(diagnostic);
    }
    const digests = new Map(reports.map(report => [sha256(report.line), report]));
    const owned = new Map<Report, Diagnostic[]>();
    for (const diagnostic of parsed) {
      const report = diagnostic.reportDigest === undefined ? undefined : digests.get(diagnostic.reportDigest);
      if (report === undefined) return stale('a diagnostic is not bound to this run\'s report');
      if (diagnostic.entry !== entry || diagnostic.entryDigest !== entryDigest) {
        return stale('a diagnostic names different file contents');
      }
      if (diagnostic.model !== report.model) return stale('a diagnostic names a different model');
      if (diagnostic.span !== null && diagnostic.span.file !== entry) return stale('a diagnostic span is in another file');
      owned.set(report, [...(owned.get(report) ?? []), diagnostic]);
    }

    const models = reports.map((report): ModelResult => {
      if (report.outcome === 'ok') {
        return report.unchecked > 0
          ? { kind: 'other', model: report.model, outcome: 'ok with unchecked claims' }
          : { kind: 'safe', model: report.model };
      }
      if (report.outcome === 'error') {
        return { kind: 'error', model: report.model || null, message: report.message ?? 'the checker reported an error' };
      }
      if (report.outcome === 'invariant') {
        const found = owned.get(report) ?? [];
        if (found.length === 0) {
          return { kind: 'error', model: report.model, message: 'invariant violated, but no diagnostic was bound to it' };
        }
        const findings = found.map(d => finding(d, before));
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
      return { kind: 'other', model: report.model, outcome: report.outcome };
    });
    return { kind: 'done', models };
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
}
