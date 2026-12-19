// Tests of the check integration against real `spock check` executions on small models.
// Needs a spock built with `experimental-diagnostics`: SPOCK=/path/to/spock.
// Wrapper scripts run the real checker and then alter what the editor would read, to show that
// stale or tampered results are rejected.
import { strict as assert } from 'node:assert';
import { spawnSync } from 'node:child_process';
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { after, describe, test } from 'node:test';
import { runCheck, type CheckResult, type ModelResult } from '../check';

const work = mkdtempSync(join(tmpdir(), 'spock-check-test-'));
after(() => rmSync(work, { recursive: true, force: true }));

const spock = ((): string => {
  const named = process.env.SPOCK;
  assert(named, 'Set SPOCK to a spock built with --features experimental-diagnostics');
  const help = spawnSync(named, ['check', '--help'], { encoding: 'utf8' });
  assert(help.stdout.includes('--diagnostics-json'), `${named} was built without experimental-diagnostics`);
  return resolve(named);
})();

const LIB = `struct State { x: Int }
impl State {
 action init() -> State { State { x: 0 } }
 action inc(self) -> State { Self { ..self, x: self.x + 1 } }
 /* λ */ fn ok(self) -> Bool { self.x > 0 }
}
`;
const BOUNDED = LIB.replace('self.x + 1', 'if self.x < 3 { self.x + 1 } else { self.x }').replace('> 0', '>= 0');
const model = (extra = '') => `model m { init = State::init; next = State::inc; invariants = [State::ok];${extra} }\n`;

let counter = 0;
function fixture(files: Record<string, string>): string {
  const dir = join(work, `case${counter++}`);
  mkdirSync(dir);
  for (const [name, contents] of Object.entries(files)) writeFileSync(join(dir, name), contents);
  return dir;
}

/** A spock stand-in that runs the real checker and then `after`, a shell snippet using $rc and "$@". */
function wrapper(after: string): string {
  const path = join(work, `wrap${counter++}.sh`);
  writeFileSync(path, `#!/bin/sh\n"${spock}" "$@"\nrc=$?\n${after}\nexit $rc\n`);
  chmodSync(path, 0o755);
  return path;
}

/** A spock stand-in whose stdout is the real checker's, rewritten by sed expression `expr`. */
function filtered(expr: string): string {
  const path = join(work, `filter${counter++}.sh`);
  writeFileSync(path, `#!/bin/sh\n"${spock}" "$@" | sed '${expr}'\n`);
  chmodSync(path, 0o755);
  return path;
}

const DIAGNOSTICS_PATH = 'for a in "$@"; do if [ "$p" = --diagnostics-json ]; then d=$a; fi; p=$a; done';

/** A spock stand-in that rewrites the diagnostics file the real checker wrote, with sed expression `expr`. */
function diagnosticsRewritten(expr: string): string {
  return alteredPublication(`data = spawnSync('sed', [${JSON.stringify(expr)}], {input: data, encoding: 'utf8'}).stdout`);
}

function done(result: CheckResult): ModelResult[] {
  assert.equal(result.kind, 'done', JSON.stringify(result));
  return result.kind === 'done' ? result.models : [];
}

describe('a violated invariant', () => {
  test('is shown at its declaration, in UTF-16 columns', async () => {
    const source = LIB + model();
    const dir = fixture({ 'main.spock': source });
    const [result] = done(await runCheck({ spock, file: join(dir, 'main.spock') }));
    assert.equal(result.kind, 'violation');
    if (result.kind !== 'violation') return;
    assert.equal(result.expected, false);
    assert.equal(result.invariant, 'State::ok');
    const line = source.split('\n').findIndex(l => l.includes('fn ok'));
    const character = source.split('\n')[line].indexOf('ok(');
    assert.deepEqual(result.findings.map(f => f.location), [{
      kind: 'declaration',
      file: join(dir, 'main.spock'),
      selected: 'ok',
      range: { start: { line, character }, end: { line, character: character + 2 } },
    }]);
  });

  test('is not safe when the model expects it: exit 0, yet a violation', async () => {
    const dir = fixture({ 'main.spock': LIB + model(' expect = invariant(State::ok);') });
    const direct = spawnSync(spock, ['check', '--json', '--no-cache', 'main.spock'], { cwd: dir, encoding: 'utf8' });
    assert.equal(direct.status, 0, 'precondition: grading makes an expected violation exit 0');
    const [result] = done(await runCheck({ spock, file: join(dir, 'main.spock') }));
    assert.equal(result.kind, 'violation');
    assert.equal(result.kind === 'violation' && result.expected, true);
  });

  test('targets the imported declaration despite an entry namesake, then clears after repair', async () => {
    const dir = fixture({
      'lib.spock': LIB,
      'main.spock': `use lib;\n${LIB}\n${model().replaceAll('State::', 'lib::State::')}`,
    });
    const file = join(dir, 'main.spock');
    const [result] = done(await runCheck({ spock, file }));
    assert.equal(result.kind, 'violation');
    if (result.kind !== 'violation') return;
    const line = LIB.split('\n').findIndex(l => l.includes('fn ok'));
    const character = LIB.split('\n')[line].indexOf('ok(');
    assert.deepEqual(result.findings.map(f => f.location), [{
      kind: 'declaration', file: join(dir, 'lib.spock'), selected: 'ok',
      range: { start: { line, character }, end: { line, character: character + 2 } },
    }]);
    assert.deepEqual(result.trace[0].failures, result.findings);
    writeFileSync(join(dir, 'lib.spock'), BOUNDED);
    assert.deepEqual(done(await runCheck({ spock, file })), [{ kind: 'clean', model: 'm' }]);
  });

  test('rejects a qualified invariant redirected to an identical local declaration', async () => {
    const prefix = 'use lib;\n';
    const dir = fixture({
      'lib.spock': LIB,
      'main.spock': prefix + LIB + model().replaceAll('State::', 'lib::State::'),
    });
    const redirect = alteredPublication(`
      const row = JSON.parse(data);
      const span = row.claim.declaration;
      row.claim.module = 'main.spock';
      row.span = { ...span, file: 'main.spock', line: span.line + 1,
        lo: span.lo + ${Buffer.byteLength(prefix)}, hi: span.hi + ${Buffer.byteLength(prefix)} };
      delete row.claim.declaration;
      data = JSON.stringify(row) + '\\n';
    `);
    const result = await runCheck({ spock: redirect, file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed', JSON.stringify(result.kind === 'done' && result.models));
  });

  test('requires the whole module path even for two identical imported declarations', async () => {
    const dir = fixture({
      'main.spock': 'use pkg::lib;\nuse other;\n' + model().replaceAll('State::', 'lib::State::'),
      'other.spock': LIB,
    });
    mkdirSync(join(dir, 'pkg'));
    writeFileSync(join(dir, 'pkg/lib.spock'), LIB);
    const file = join(dir, 'main.spock');
    const [result] = done(await runCheck({ spock, file }));
    assert(result.kind === 'violation' && result.invariant === 'pkg::lib::State::ok');
    const redirect = alteredPublication(`
      const row = JSON.parse(data);
      row.claim.module = row.claim.declaration.file = 'other.spock';
      data = JSON.stringify(row) + '\\n';
    `);
    assert.equal((await runCheck({ spock: redirect, file })).kind, 'failed');
  });

  test('resolves imports from the enclosing spec root and rejects crossed declaration metadata', async () => {
    const dir = fixture({});
    mkdirSync(join(dir, 'spec/sub'), { recursive: true });
    const file = join(dir, 'spec/sub/main.spock');
    const library = join(dir, 'spec/lib.spock');
    writeFileSync(file, `use lib;\n${model().replaceAll('State::', 'lib::State::')}`);
    writeFileSync(library, LIB.replace('λ', '🐣'));
    const [result] = done(await runCheck({ spock, file }));
    assert(result.kind === 'violation');
    const location = result.findings[0].location;
    assert(location.kind === 'declaration');
    assert.equal(location.file, library);
    assert.equal(location.range.start.character, ' /* 🐣 */ fn '.length);
    const edit = `const row = JSON.parse(data); row.claim.declaration.file = 'sub/main.spock'; data = JSON.stringify(row) + '\\n'`;
    assert.equal((await runCheck({ spock: alteredPublication(edit), file })).kind, 'failed');
  });

  test('rejects a changed import even on a clean run', async () => {
    for (const lib of [LIB, BOUNDED]) {
      const dir = fixture({ 'lib.spock': lib, 'main.spock': `use lib;\n${model().replaceAll('State::', 'lib::State::')}` });
      const result = await runCheck({ spock: wrapper('echo "// edit" >> lib.spock'), file: join(dir, 'main.spock') });
      assert.equal(result.kind, 'stale', JSON.stringify(result));
    }
  });
});

describe('a clean report', () => {
  test('needs a complete published receipt and an existing empty artifact', async () => {
    const dir = fixture({ 'main.spock': BOUNDED + model() });
    const file = join(dir, 'main.spock');
    for (const mutation of ['rm "$d"', 'printf "truncated" >> "$d"', 'echo "interrupted" >&2', 'kill -KILL $$']) {
      const result = await runCheck({ spock: wrapper(`${DIAGNOSTICS_PATH}; ${mutation}`), file });
      assert.equal(result.kind, 'failed', `${mutation}: ${JSON.stringify(result)}`);
    }
    assert.deepEqual(done(await runCheck({ spock, file })), [{ kind: 'clean', model: 'm' }]);
  });

  test('must name the requested spec', async () => {
    const dir = fixture({ 'main.spock': BOUNDED + model() });
    const result = await runCheck({ spock: filtered('s/"spec":"main.spock"/"spec":"other.spock"/'), file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });

  test('must name the requested model', async () => {
    const dir = fixture({ 'main.spock': BOUNDED + model() });
    const result = await runCheck({
      spock: filtered('s/"model":"m"/"model":"z"/'),
      file: join(dir, 'main.spock'),
      model: 'm',
    });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });

  test('is rejected when a verdict field is malformed, each for its own reason', async () => {
    const dir = fixture({ 'main.spock': BOUNDED + model() });
    const cases: [string, RegExp][] = [
      // `[[]]` is a bracket expression holding `[`, then a literal `]`: no backslashes to lose in a JS string.
      ['s/"unchecked":[[]]/"unchecked":null/', /unchecked or trace field is malformed/],
      ['s/"trace":[[]]/"trace":{}/', /unchecked or trace field is malformed/],
      ['s/"expectation_matched":true/"expectation_matched":"yes"/', /expectation fields are malformed/],
      ['s/"passed":true/"passed":1/', /expectation fields are malformed/],
    ];
    for (const [expr, reason] of cases) {
      const direct = spawnSync('/bin/sh', ['-c', `printf '%s' '{"unchecked":[],"trace":[]}' | sed '${expr}'`], { encoding: 'utf8' });
      assert.equal(direct.status, 0, `the sed expression must be valid: ${direct.stderr}`);
      const result = await runCheck({ spock: filtered(expr), file: join(dir, 'main.spock') });
      assert.equal(result.kind, 'failed', `${expr}: ${JSON.stringify(result)}`);
      assert.match(result.kind === 'failed' ? result.message : '', reason, expr);
    }
  });
});

describe('failures that are not verdicts', () => {
  test('a source error is an error result carrying the checker\'s message', async () => {
    const dir = fixture({ 'main.spock': 'this is not spock\n' });
    const [result] = done(await runCheck({ spock, file: join(dir, 'main.spock') }));
    assert.equal(result.kind, 'error');
    if (result.kind !== 'error') return;
    assert.equal(result.model, null);
    assert.match(result.message, /expected `use`.*found `this`/);
  });

  test('a binary without diagnostics support fails visibly', async () => {
    const dir = fixture({ 'main.spock': LIB + model() });
    const path = join(work, 'old-spock.sh');
    writeFileSync(path, '#!/bin/sh\necho "error: unexpected argument --diagnostics-json" >&2\nexit 2\n');
    chmodSync(path, 0o755);
    const result = await runCheck({ spock: path, file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed');
  });

  test('a missing executable fails visibly', async () => {
    const dir = fixture({ 'main.spock': LIB + model() });
    const result = await runCheck({ spock: join(work, 'absent'), file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed');
  });
});

describe('stale results are rejected', () => {
  const violating = () => fixture({ 'main.spock': LIB + model() });

  test('when the file changes while the checker runs', async () => {
    const dir = violating();
    const result = await runCheck({ spock: wrapper('echo "// edit" >> main.spock'), file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'stale');
  });

  test('when the document is no longer the one the run started from', async () => {
    const dir = violating();
    const result = await runCheck({ spock, file: join(dir, 'main.spock'), isCurrent: () => false });
    assert.equal(result.kind, 'stale');
  });

  test('when the run is superseded, the checker is killed', async () => {
    const dir = violating();
    const slow = join(work, 'slow.sh');
    writeFileSync(slow, '#!/bin/sh\nsleep 30\n');
    chmodSync(slow, 0o755);
    const controller = new AbortController();
    const pending = runCheck({ spock: slow, file: join(dir, 'main.spock'), signal: controller.signal });
    controller.abort();
    assert.equal((await pending).kind, 'stale');
  });

  test('when the report was altered after the digest was taken', async () => {
    const dir = violating();
    const tampered = alteredPublication(`child.stdout = child.stdout.replace('"generated":', '"generated":9')`);
    const result = await runCheck({ spock: tampered, file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'stale', JSON.stringify(result));
  });

  test('when an earlier run\'s diagnostics file is already in place', async () => {
    const dir = violating();
    const earlier = fixture({ 'main.spock': LIB.replace('x: 0', 'x: 0 + 0') + model() });
    spawnSync(spock, ['check', '--json', '--no-cache', '--diagnostics-json', 'old.jsonl', 'main.spock'], { cwd: earlier });
    const planted = join(work, 'plant.sh');
    writeFileSync(
      planted,
      `#!/bin/sh\nfor a in "$@"; do if [ "$p" = --diagnostics-json ]; then d=$a; fi; p=$a; done\ncp "${join(earlier, 'old.jsonl')}" "$d"\n"${spock}" "$@"\n`,
    );
    chmodSync(planted, 0o755);
    const result = await runCheck({ spock: planted, file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });

  test('when the diagnostics file is truncated', async () => {
    const dir = violating();
    const truncated = wrapper(
      'for a in "$@"; do if [ "$p" = --diagnostics-json ]; then d=$a; fi; p=$a; done; head -c 40 "$d" > "$d.cut"; mv "$d.cut" "$d"',
    );
    const result = await runCheck({ spock: truncated, file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });
});

describe('the displayed document', () => {
  test('must hold the bytes that were checked', async () => {
    const dir = fixture({ 'main.spock': LIB + model() });
    const shown = await runCheck({ spock, file: join(dir, 'main.spock'), documentText: LIB.replace('x > 0', 'x > 1') + model() });
    assert.equal(shown.kind, 'stale', JSON.stringify(shown));
    const same = await runCheck({ spock, file: join(dir, 'main.spock'), documentText: (LIB + model()).replaceAll('\n', '\r\n') });
    assert.equal(same.kind, 'done', 'line endings alone do not make a document different');
  });
});

describe('diagnostics that do not fit the report or the file', () => {
  const source = LIB + model();
  const at = (needle: string) => Buffer.byteLength(source.slice(0, source.indexOf(needle)));

  test('a failing state outside the trace is rejected', async () => {
    const dir = fixture({ 'main.spock': source });
    const result = await runCheck({ spock: diagnosticsRewritten('s/"detail":{"state":0}/"detail":{"state":7}/'), file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });

  test('a failing state that disagrees with the evidence pointer is rejected', async () => {
    const dir = fixture({ 'main.spock': source });
    const result = await runCheck({ spock: diagnosticsRewritten('s#"pointer":"/trace/0"#"pointer":"/trace/1"#'), file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });

  test('a span that selects other bytes than it names is rejected', async () => {
    const dir = fixture({ 'main.spock': source });
    const ok = at('ok(');
    const fn = at('fn ok');
    const result = await runCheck({
      spock: diagnosticsRewritten(`s/"lo":${ok},"hi":${ok + 2}/"lo":${fn},"hi":${fn + 2}/`),
      file: join(dir, 'main.spock'),
    });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });

  test('a diagnostic without a failing state is rejected', async () => {
    const dir = fixture({ 'main.spock': source });
    const result = await runCheck({ spock: diagnosticsRewritten('s/,"detail":{"state":0}//'), file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });

  test('a failing state that is not the final state is rejected, even with a matching pointer', async () => {
    const lost = readFileSync(resolve(__dirname, '../../../../specs/lost_update.spock'), 'utf8');
    const dir = fixture({ 'main.spock': lost });
    const result = await runCheck({
      spock: diagnosticsRewritten('s/"detail":{"state":4}/"detail":{"state":0}/;s#"pointer":"/trace/4"#"pointer":"/trace/0"#'),
      file: join(dir, 'main.spock'),
      model: 'two_procs',
    });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
    assert.match(result.kind === 'failed' ? result.message : '', /final state/);
  });

  test('a span that names another declaration than the violated invariant is rejected', async () => {
    const dir = fixture({ 'main.spock': source });
    const ok = at('ok(');
    const fn = at('fn ok');
    const result = await runCheck({
      spock: diagnosticsRewritten(`s/"lo":${ok},"hi":${ok + 2}/"lo":${fn},"hi":${fn + 2}/;s/"selected":"ok"/"selected":"fn"/`),
      file: join(dir, 'main.spock'),
    });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
    assert.match(result.kind === 'failed' ? result.message : '', /violated invariant/);
  });

  test('a span outside the file is rejected', async () => {
    const dir = fixture({ 'main.spock': source });
    const ok = at('ok(');
    const result = await runCheck({
      spock: diagnosticsRewritten(`s/"lo":${ok},"hi":${ok + 2}/"lo":99990,"hi":99992/`),
      file: join(dir, 'main.spock'),
    });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });
});

describe('integers are exact', () => {
  test('neighbouring i64 values beyond 2^53 are different states', async () => {
    const big = `struct State { x: Int }
impl State {
 action init() -> State { State { x: 9007199254740992 } }
 action inc(self) -> State { Self { ..self, x: self.x + 1 } }
 fn ok(self) -> Bool { self.x == 9007199254740992 }
}
`;
    const dir = fixture({ 'main.spock': big + model() });
    const [result] = done(await runCheck({ spock, file: join(dir, 'main.spock') }));
    assert.equal(result.kind, 'violation');
    if (result.kind !== 'violation') return;
    assert.deepEqual(result.trace.map(step => step.fields[0].value), ['9007199254740992', '9007199254740993']);
    assert.deepEqual(result.trace[1].changed, ['x']);
  });
});

test('the manifest gates the command behind the experimental setting, off by default', () => {
  const manifest = JSON.parse(readFileSync(resolve(__dirname, '../../package.json'), 'utf8'));
  assert.equal(manifest.contributes.configuration.properties['spock.experimental.check'].default, false);
  const command = manifest.contributes.commands.find((c: { command: string }) => c.command === 'spock.checkModel');
  assert.equal(command.enablement, 'config.spock.experimental.check');
});
// Mutate only the publication boundary of a real CLI run. Recompute the outer
// digest so tests of the inner evidence cannot pass on a checksum failure.
function alteredPublication(edit: string): string {
  const path = join(work, `publication${counter++}.cjs`);
  writeFileSync(path, `#!/usr/bin/env node
const { spawnSync } = require('node:child_process');
const { readFileSync, writeFileSync } = require('node:fs');
const args = process.argv.slice(2);
const path = args[args.indexOf('--diagnostics-json') + 1];
const child = spawnSync(${JSON.stringify(spock)}, args, { encoding: 'utf8' });
const receipt = JSON.parse(child.stderr.trim().split('\\n').pop());
let data = readFileSync(path, 'utf8');
${edit}
writeFileSync(path, data);
receipt.sha256 = require('node:crypto').createHash('sha256').update(data).digest('hex');
process.stdout.write(child.stdout);
console.error(JSON.stringify(receipt));
process.exitCode = child.status;
`);
  chmodSync(path, 0o755);
  return path;
}

describe('publication identity', () => {
  test('an unsupported failure with an empty stream cannot clear as clean', async () => {
    const source = LIB.replace('Self { ..self, x: self.x + 1 }', 'require false; self');
    const dir = fixture({ 'main.spock': source + model().replace('invariants = [State::ok];', '') });
    const [result] = done(await runCheck({ spock, file: join(dir, 'main.spock') }));
    assert.deepEqual(result, { kind: 'other', model: 'm', outcome: 'unsupported (deadlock)' });
  });

  test('a false incomplete status cannot be attached to a fully checked clean model', async () => {
    const dir = fixture({ 'main.spock': BOUNDED + model() });
    const changed = alteredPublication('receipt.reports[0].status = "incomplete"');
    const result = await runCheck({ spock: changed, file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });

  test('publication failure at an unwritable destination cannot look clean', async () => {
    const dir = fixture({ 'main.spock': BOUNDED + model() });
    const script = join(dir, 'blocked.sh');
    writeFileSync(script, `#!/bin/sh\n${DIAGNOSTICS_PATH}; mkdir "$d"; exec "${spock}" "$@"\n`);
    chmodSync(script, 0o755);
    const result = await runCheck({ spock: script, file: join(dir, 'main.spock') });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });

  for (const [label, mutation] of Object.entries({
    'another invocation': 'receipt.invocation = "0".repeat(64)',
    'another destination': 'receipt.path += ".old"',
    'a conflicting raw exit': 'receipt.reports[0].raw_exit = 0',
    'a different exit': 'receipt.suite_exit += 1',
    'a crossed report': 'receipt.reports[0].sha256 = "0".repeat(64)',
    'a different graph': 'receipt.reports[0].graph = "0".repeat(64)',
    'a conflicting model': 'receipt.reports[0].model = "other"',
    'a wrong count': 'receipt.findings += 1',
    'a missing final newline': 'data = data.trimEnd()',
    'a different report index': 'data = data.replace(/"report_index":0/, \'"report_index":1\')',
    'a failed publication': 'receipt.outcome = "failed"',
    'a success with findings': 'receipt.reports[0].status = "success"',
  })) {
    test(`rejects ${label}`, async () => {
      const dir = fixture({ 'main.spock': LIB + model() });
      const result = await runCheck({ spock: alteredPublication(mutation), file: join(dir, 'main.spock') });
      assert.notEqual(result.kind, 'done', JSON.stringify(result));
    });
  }

  test('rejects a missing complete record even when the remaining JSON is valid', async () => {
    const dir = fixture({ 'main.spock': LIB + model() + model().replace('model m', 'model n') });
    const file = join(dir, 'main.spock');
    assert.equal(done(await runCheck({ spock, file })).length, 2);
    const result = await runCheck({ spock: wrapper(`${DIAGNOSTICS_PATH}; sed -n '1p' "$d" > "$d.cut"; mv "$d.cut" "$d"`), file });
    assert.equal(result.kind, 'failed', JSON.stringify(result));
  });
});
