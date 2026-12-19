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

/** JSON with integers kept exact: spock's Int is an i64, which a double cannot hold. */
type Json = null | boolean | number | bigint | string | Json[] | { [key: string]: Json };
type JsonObject = { [key: string]: Json };

function isObject(value: Json | undefined): value is JsonObject {
  return typeof value === 'object' && value !== null && !Array.isArray(value);
}

/** An integer small enough to be exact as a number (versions, offsets, indexes). */
function smallInt(value: Json | undefined): number | undefined {
  if (typeof value === 'bigint') return value >= 0n && value <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(value) : undefined;
  return undefined;
}

const NUMBER = /-?\d+(\.\d+)?([eE][+-]?\d+)?/y;

/** Strict JSON parse whose integer literals are bigint. Undefined for anything that is not one JSON document. */
function parseJson(source: string): Json | undefined {
  let at = 0;
  const skip = (): void => {
    while (at < source.length && ' \t\n\r'.includes(source.charAt(at))) at++;
  };
  const string = (): string | undefined => {
    const start = at;
    at++;
    while (at < source.length && source.charAt(at) !== '"') at += source.charAt(at) === '\\' ? 2 : 1;
    if (at >= source.length) return undefined;
    at++;
    try {
      const parsed: unknown = JSON.parse(source.slice(start, at));
      return typeof parsed === 'string' ? parsed : undefined;
    } catch {
      return undefined;
    }
  };
  const value = (depth: number): Json | undefined => {
    skip();
    if (depth > 64 || at >= source.length) return undefined;
    const c = source.charAt(at);
    if (c === '"') return string();
    if (c === '[') {
      at++;
      const items: Json[] = [];
      skip();
      if (source.charAt(at) === ']') return (at++, items);
      for (;;) {
        const item = value(depth + 1);
        if (item === undefined) return undefined;
        items.push(item);
        skip();
        const next = source.charAt(at++);
        if (next === ']') return items;
        if (next !== ',') return undefined;
      }
    }
    if (c === '{') {
      at++;
      const entries: [string, Json][] = [];
      skip();
      if (source.charAt(at) === '}') return (at++, {});
      for (;;) {
        skip();
        if (source.charAt(at) !== '"') return undefined;
        const key = string();
        skip();
        if (key === undefined || source.charAt(at++) !== ':') return undefined;
        const item = value(depth + 1);
        if (item === undefined) return undefined;
        entries.push([key, item]);
        skip();
        const next = source.charAt(at++);
        if (next === '}') return Object.fromEntries(entries);
        if (next !== ',') return undefined;
      }
    }
    const words: [string, boolean | null][] = [['true', true], ['false', false], ['null', null]];
    for (const [word, literal] of words) {
      if (source.startsWith(word, at)) return (at += word.length, literal);
    }
    NUMBER.lastIndex = at;
    const match = NUMBER.exec(source);
    if (match === null) return undefined;
    at += match[0].length;
    return match[1] === undefined && match[2] === undefined ? BigInt(match[0]) : Number(match[0]);
  };
  const parsed = value(0);
  skip();
  return at === source.length ? parsed : undefined;
}

function render(value: Json): string {
  if (typeof value === 'string') return value;
  if (typeof value === 'bigint') return value.toString();
  if (Array.isArray(value)) return `[${value.map(item => (typeof item === 'string' ? JSON.stringify(item) : render(item))).join(',')}]`;
  if (isObject(value)) {
    return `{${Object.entries(value).map(([k, v]) => `${JSON.stringify(k)}:${typeof v === 'string' ? JSON.stringify(v) : render(v)}`).join(',')}}`;
  }
  return JSON.stringify(value);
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
  /**
   * A clean report. It carries no source identity (#559), so it cannot be bound to the bytes that were
   * checked and is never shown as safe.
   */
  | { kind: 'unbound'; model: string }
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
  documentText?: string;
}

/** The UTF-16 position of byte `offset` in `bytes`, which must be UTF-8 text. */
export function positionAt(bytes: Buffer, offset: number): Position {
  const before = bytes.subarray(0, offset).toString('utf8');
  const line = before.split('\n').length - 1;
  return { line, character: before.length - (before.lastIndexOf('\n') + 1) };
}

interface Report {
  line: string;
  spec: string;
  model: string | null;
  outcome: string;
  invariant: string | null;
  expectationMatched: boolean;
  unchecked: number;
  message: string | null;
  trace: Json[];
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

interface Diagnostic {
  code: string;
  message: string;
  entry: string;
  entryDigest: string | undefined;
  model: string;
  state: number | null;
  pointer: string | undefined;
  module: string | null;
  span: { file: string; lo: number; hi: number; selected: string } | null;
  reportDigest: string | undefined;
}

function parseDiagnostic(line: string): Diagnostic | undefined {
  const json = parseJson(line);
  if (!isObject(json) || json.version !== 1n) return undefined;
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
    const lo = smallInt(span.lo);
    const hi = smallInt(span.hi);
    if (file === undefined || selected === undefined || lo === undefined || hi === undefined) return undefined;
    located = { file, lo, hi, selected };
  } else if (span !== null) {
    return undefined;
  }
  const state = isObject(detail) && detail.state !== undefined ? smallInt(detail.state) : null;
  if (state === undefined) return undefined;
  return {
    code,
    message,
    entry,
    entryDigest: isObject(files) ? text(files[entry]) : undefined,
    model: modelName,
    state,
    pointer: isObject(evidence) ? text(evidence.pointer) : undefined,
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
  if (options.documentText !== undefined) {
    const normalize = (value: string): string => value.replace(/^﻿/, '').replaceAll('\r\n', '\n');
    if (normalize(before.toString('utf8')) !== normalize(options.documentText)) {
      return stale('the document is not the file that would be checked');
    }
  }
  const entryDigest = sha256(before);
  const dir = await mkdtemp(join(tmpdir(), 'spock-check-'));
  try {
    const diagnostics = join(dir, 'diagnostics.jsonl');
    const requested = options.model !== undefined && options.model !== '' ? options.model : undefined;
    const args = ['check', '--json', '--no-cache'];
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

    const lines = run.stdout.split('\n').filter(line => line !== '');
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
      const invalid = invalidity(diagnostic, report, before, entry);
      if (invalid !== undefined) return failed(invalid);
      owned.set(report, [...(owned.get(report) ?? []), diagnostic]);
    }

    const models = reports.map((report): ModelResult => {
      if (report.outcome === 'ok') {
        return report.unchecked > 0 || report.model === null
          ? { kind: 'other', model: report.model ?? '', outcome: 'ok with unchecked claims' }
          : { kind: 'unbound', model: report.model };
      }
      if (report.outcome === 'error') {
        return { kind: 'error', model: report.model, message: report.message ?? 'the checker reported an error' };
      }
      if (report.outcome === 'invariant' && report.model !== null) {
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
      return { kind: 'other', model: report.model ?? '', outcome: report.outcome };
    });
    return { kind: 'done', models };
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
}

/** Why a bound diagnostic still cannot be shown, or undefined. The failing state and span are checked, not trusted. */
function invalidity(diagnostic: Diagnostic, report: Report, bytes: Buffer, entry: string): string | undefined {
  // The producer attributes an invariant failure to the final recorded state, or to the outcome when none was.
  const last = report.trace.length - 1;
  const expectedState = last >= 0 ? last : null;
  const expectedPointer = last >= 0 ? `/trace/${last}` : '/outcome';
  if (diagnostic.state !== expectedState || diagnostic.pointer !== expectedPointer) {
    return 'a diagnostic does not name the final state of the trace';
  }
  const { span } = diagnostic;
  if (span === null) return undefined;
  if (span.file !== entry) return 'a diagnostic span is in another file';
  if (span.lo > span.hi || span.hi > bytes.length) return 'a diagnostic span is outside the file';
  if (bytes.subarray(span.lo, span.hi).toString('utf8') !== span.selected) {
    return 'a diagnostic span does not select the name it reports';
  }
  const member = report.invariant?.split('::').pop();
  if (member === undefined || span.selected !== member) return 'a diagnostic span is not the violated invariant\'s name';
  return undefined;
}
