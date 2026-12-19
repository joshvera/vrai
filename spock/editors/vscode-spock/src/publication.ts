// The publication receipt is the commit point. Validate the whole suite before
// giving the editor even a single location or clean result.
import { readFile, realpath } from 'node:fs/promises';
import { basename, dirname, isAbsolute, relative, resolve, sep } from 'node:path';
import { isObject, parseJson, sha256, smallInt, type Json, type JsonObject } from './wire';
import type { Position, Finding } from './check';

export interface Report {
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

/** The UTF-16 position of byte `offset` in `bytes`, which must be UTF-8 text. */
function positionAt(bytes: Buffer, offset: number): Position {
  const before = bytes.subarray(0, offset).toString('utf8').replace(/^\uFEFF/, '');
  const line = before.split('\n').length - 1;
  return { line, character: before.length - (before.lastIndexOf('\n') + 1) };
}

type Status = 'success' | 'findings' | 'unsupported' | 'incomplete' | 'execution_failed';
interface Bound {
  status: Status;
  findings: Finding[];
  item: JsonObject;
}
type Publication =
  | { kind: 'verified'; results: Bound[]; sources: Map<string, Buffer> }
  | { kind: 'failed'; message: string }
  | { kind: 'stale'; reason: string };

// Match SourceRoot::infer_on_disk for the CLI's single relative entry.
function sourceRoot(file: string): string {
  const dir = dirname(file);
  for (let at = dir; at !== dirname(at); at = dirname(at)) {
    if (basename(at) === 'spec') return at;
  }
  return dir;
}

function underneath(root: string, file: string): boolean {
  const name = relative(root, file);
  return !isAbsolute(name) && name !== '..' && !name.startsWith('..' + sep);
}

// Snapshot::digests hashes compact JSON in UTF-8 key order, escaping each
// non-ASCII UTF-16 code unit (including both halves of a surrogate pair).
function quoted(s: string): string {
  return JSON.stringify(s).replace(/[\u007f-\uffff]/g, c => '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0'));
}

async function verifyGraph(root: string, entry: string, before: Buffer, files: JsonObject, graph: string,
  sources: Map<string, Buffer>): Promise<boolean> {
  if (files[entry] !== sha256(before)) return false;
  const physicalRoot = await realpath(root);
  const pairs: string[] = [];
  for (const name of Object.keys(files).sort((a, b) => Buffer.compare(Buffer.from(a), Buffer.from(b)))) {
    const file = resolve(root, name);
    if (!underneath(root, file) || relative(root, file).split(sep).join('/') !== name ||
        !underneath(physicalRoot, await realpath(file))) return false;
    const bytes = sources.get(file) ?? await readFile(file);
    if (sha256(bytes) !== files[name]) return false;
    sources.set(file, bytes);
    pairs.push(quoted(name) + ':' + quoted(bytes.toString('utf8')));
  }
  return sha256('{' + pairs.join(',') + '}') === graph;
}

function finding(row: JsonObject, report: Report, item: JsonObject, root: string, entry: string,
  sources: Map<string, Buffer>): Finding | string {
  const { code, message, source, claim, model, detail, evidence } = row;
  if (row.version !== 1n || code !== 'check.invariant_false' || typeof message !== 'string' ||
      !isObject(model) || model.name !== report.model || !isObject(source) || source.entry !== entry ||
      source.graph !== item.graph || !isObject(item.files) || !isObject(source.files)) return 'unbound diagnostic';
  const files = source.files;
  if (Object.keys(files).length !== Object.keys(item.files).length ||
      Object.entries(item.files).some(([name, digest]) => files[name] !== digest)) return 'different source files';
  const last = report.trace.length - 1;
  const proof = Array.isArray(evidence) && evidence.length === 1 ? evidence[0] : undefined;
  const state = isObject(detail) && detail.state !== undefined ? smallInt(detail.state) : null;
  if (!isObject(proof) || proof.role !== 'report' || proof.sha256 !== item.sha256 ||
      state !== (last < 0 ? null : last) || proof.pointer !== (last < 0 ? '/outcome' : `/trace/${last}`)) {
    return 'a diagnostic does not name the final state of the trace';
  }
  const base = { code, message, state };
  if (claim === null && row.span === null) return { ...base, location: { kind: 'file', module: null } };
  // Lowering leaves entry declarations unqualified and prefixes imports
  // with their module path. A namesake in another file can have identical bytes.
  const parts = report.invariant?.split('::') ?? [];
  const imported = parts.length > 2;
  const module = imported ? parts.slice(0, -2).join('/') + '.spock' : entry;
  if (parts.length < 2 || (imported && module === entry) || !Object.hasOwn(files, module) ||
      !isObject(claim) || claim.kind !== 'invariant' || claim.module !== module ||
      claim.member !== parts.at(-1) || claim.owner !== parts.at(-2)) {
    return 'a diagnostic does not match the violated invariant';
  }
  if (imported ? row.span !== null : claim.declaration !== undefined) return 'conflicting declaration location';
  const span = imported ? claim.declaration : row.span;
  if (span === null || span === undefined) return { ...base, location: { kind: 'file', module: claim.module } };
  if (!isObject(span) || span.file !== claim.module || span.precision !== 'declaration' ||
      typeof span.selected !== 'string' || span.selected !== claim.member) return 'span is not the violated invariant';
  const file = resolve(root, claim.module);
  const bytes = sources.get(file);
  const lo = smallInt(span.lo);
  const hi = smallInt(span.hi);
  if (!bytes || lo === undefined || hi === undefined || lo >= hi || hi > bytes.length ||
      !bytes.subarray(lo, hi).equals(Buffer.from(span.selected))) return 'invalid declaration bytes';
  const range = { start: positionAt(bytes, lo), end: positionAt(bytes, hi) };
  return { ...base, location: { kind: 'declaration', file, range, selected: span.selected } };
}

export async function publication(file: string, before: Buffer, path: string, stderr: string, exit: number,
  reports: Report[]): Promise<Publication> {
  const receipt = parseJson(stderr.split('\n').at(-2) ?? '');
  if (!stderr.endsWith('\n') || !isObject(receipt) || receipt.schema !== 'vrai.diagnostics-publication/1' ||
      receipt.path !== path || smallInt(receipt.suite_exit) !== exit || receipt.outcome !== 'published' ||
      typeof receipt.invocation !== 'string' || !/^[a-f0-9]{64}$/.test(receipt.invocation) ||
      !Array.isArray(receipt.reports) || receipt.reports.length !== reports.length) {
    return { kind: 'failed', message: 'Missing, failed or mismatched diagnostics publication' };
  }

  const data = await readFile(path).catch(() => undefined);
  if (!data || sha256(data) !== receipt.sha256 || (data.length && data.at(-1) !== 10)) {
    return { kind: 'failed', message: 'Missing or truncated diagnostics file' };
  }
  const lines = data.length ? data.toString('utf8').slice(0, -1).split('\n') : [];
  if (lines.length !== smallInt(receipt.findings)) return { kind: 'failed', message: 'Wrong finding count' };

  const root = sourceRoot(resolve(file));
  const entry = relative(root, resolve(file)).split(sep).join('/');
  const results: Bound[] = [];
  const sources = new Map<string, Buffer>();
  for (const [i, report] of reports.entries()) {
    const item = receipt.reports[i];
    if (!isObject(item) || item.spec !== report.spec || item.model !== report.model || item.sha256 !== sha256(report.line)) {
      return { kind: 'stale', reason: 'Receipt does not match report' };
    }
    const status = item.status;
    const raw = smallInt(item.raw_exit);
    if (raw === undefined || !validStatus(status, raw, report)) {
      return { kind: 'failed', message: 'Inconsistent report status' };
    }
    if (status !== 'execution_failed' || item.graph !== undefined || item.files !== undefined) {
      if (!isObject(item.files) || typeof item.graph !== 'string' ||
          !await verifyGraph(root, entry, before, item.files, item.graph, sources).catch(() => false)) {
        return { kind: 'stale', reason: 'The checked source graph no longer matches the files' };
      }
    }
    results.push({ status, findings: [], item });
  }
  for (const line of lines) {
    const row = parseJson(line);
    const index = isObject(row) ? smallInt(row.report_index) : undefined;
    if (!isObject(row) || row.invocation !== receipt.invocation || index === undefined ||
        results[index]?.status !== 'findings' || results[index].findings.length) {
      return { kind: 'failed', message: 'Unexpected or unbound diagnostic' };
    }
    const found = finding(row, reports[index], results[index].item, root, entry, sources);
    if (typeof found === 'string') return { kind: 'failed', message: found };
    results[index].findings.push(found);
  }
  if (results.some(r => r.status === 'findings' && !r.findings.length)) {
    return { kind: 'failed', message: 'Missing invariant diagnostic' };
  }
  return { kind: 'verified', results, sources };
}

// Mirror the engine's raw outcome, independently of suite expectation grading.
// In particular, expected violations can exit zero and still have findings.
function validStatus(status: Json, raw: number, report: Report): status is Status {
  const { outcome, unchecked } = report;
  if (outcome === 'error') {
    return (raw === 150 || raw === 20) && (status === 'execution_failed' || status === 'unsupported');
  }
  const codes = new Map([['ok', 0], ['assumption', 10], ['deadlock', 11], ['invariant', 12],
    ['step_property', 13], ['property', 13]]);
  if (codes.get(outcome) !== raw) return false;
  if (status === 'findings') return outcome === 'invariant' && !!report.invariant;
  if (unchecked > 0) return status === 'incomplete';
  return status === (outcome === 'ok' ? 'success' : 'unsupported');
}
