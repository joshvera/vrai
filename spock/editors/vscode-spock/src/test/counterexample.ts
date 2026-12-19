// Counterexample navigation, from the trace of real `spock check` runs on failing models.
// Needs a spock built with `experimental-diagnostics`: SPOCK=/path/to/spock.
import { strict as assert } from 'node:assert';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { after, describe, test } from 'node:test';
import { runCheck, type TraceStep } from '../check';
import { declarationAt, describeAction, renderStep, selectWalk, Session, Walk } from '../counterexample';

const work = mkdtempSync(join(tmpdir(), 'spock-cex-test-'));
after(() => rmSync(work, { recursive: true, force: true }));

const spock = ((): string => {
  const named = process.env.SPOCK;
  assert(named, 'Set SPOCK to a spock built with --features experimental-diagnostics');
  const help = spawnSync(named, ['check', '--help'], { encoding: 'utf8' });
  assert(help.stdout.includes('--diagnostics-json'), `${named} was built without experimental-diagnostics`);
  return resolve(named);
})();

async function counterexample(source: string, model: string): Promise<{ steps: TraceStep[]; source: string }> {
  const dir = mkdtempSync(join(work, 'm-'));
  const file = join(dir, 'main.spock');
  writeFileSync(file, source);
  const result = await runCheck({ spock, file, model });
  assert.equal(result.kind, 'done', JSON.stringify(result));
  if (result.kind !== 'done') return { steps: [], source };
  const [violation] = result.models;
  assert.equal(violation.kind, 'violation', JSON.stringify(violation));
  return { steps: violation.kind === 'violation' ? violation.trace : [], source };
}

const LOST_UPDATE = readFileSync(resolve(__dirname, '../../../../specs/lost_update.spock'), 'utf8');

describe('the lost-update counterexample', () => {
  test('has every state, the action taken to reach it and what that action changed', async () => {
    const { steps } = await counterexample(LOST_UPDATE, 'two_procs');
    assert.equal(steps.length, 5);
    assert.deepEqual(steps.map(describeAction), [
      'initial state', 'State::read(a)', 'State::read(b)', 'State::write(a)', 'State::write(b)',
    ]);
    assert.deepEqual(steps[0].fields.map(f => f.name), ['x', 'pc', 'reg']);
    assert.deepEqual(steps[0].changed, []);
    // The first write publishes a's register into x; the second then overwrites it with a stale value.
    assert.ok(steps[3].changed.includes('x') && steps[3].changed.includes('pc'));
    assert.equal(steps[4].fields.find(f => f.name === 'x')?.value, steps[3].fields.find(f => f.name === 'x')?.value);
  });

  test('links only the failing state to its verified declaration', async () => {
    const { steps, source } = await counterexample(LOST_UPDATE, 'two_procs');
    assert.deepEqual(steps.slice(0, 4).map(declarationAt), [undefined, undefined, undefined, undefined]);
    const link = declarationAt(steps[4]);
    assert.ok(link);
    const line = source.split('\n').findIndex(l => l.includes('fn no_lost_update'));
    assert.equal(link.range.start.line, line);
    assert.equal(link.selected, 'no_lost_update');
  });

  test('renders values, changes and the failure', async () => {
    const { steps } = await counterexample(LOST_UPDATE, 'two_procs');
    const text = renderStep(steps[4], steps.length);
    assert.match(text, /^State 4 of 4: State::write\(b\)/);
    assert.match(text, /x = \d+/);
    assert.match(text, /\(changed\)/);
    assert.match(text, /! invariant State::no_lost_update failed at state 4 \(declared at line \d+\)/);
  });
});

describe('a one-state counterexample from a small model', () => {
  const source = `struct State { x: Int }
impl State {
 action init() -> State { State { x: 0 } }
 action inc(self) -> State { Self { ..self, x: self.x + 1 } }
 fn ok(self) -> Bool { self.x > 0 }
}
model m { init = State::init; next = State::inc; invariants = [State::ok]; }
`;

  test('is the initial state, which carries the failure', async () => {
    const { steps } = await counterexample(source, 'm');
    assert.equal(steps.length, 1);
    assert.equal(describeAction(steps[0]), 'initial state');
    assert.deepEqual(steps[0].fields, [{ name: 'x', value: '0' }]);
    assert.equal(declarationAt(steps[0])?.selected, 'ok');
  });
});

describe('walking', () => {
  test('stays inside the trace in both directions', async () => {
    const { steps } = await counterexample(LOST_UPDATE, 'two_procs');
    const walk = new Walk('two_procs', steps);
    assert.equal(walk.previous()?.index, 0);
    assert.deepEqual([1, 2, 3, 4, 4].map(() => walk.next()?.index), [1, 2, 3, 4, 4]);
    assert.equal(walk.jump(2)?.index, 2);
    assert.equal(walk.jump(99)?.index, 2);
    assert.equal(walk.previous()?.index, 1);
  });

  test('has no current state when the trace is empty', () => {
    const walk = new Walk('m', []);
    assert.equal(walk.current(), undefined);
    assert.equal(walk.next(), undefined);
  });
});

describe('the session of shown counterexamples', () => {
  const walks = [new Walk('m', [])];

  test('starting a run drops the previous counterexample', () => {
    const session = new Session();
    session.publish('doc', 3, walks);
    assert.ok(session.current('doc', 3));
    session.begin('doc');
    assert.equal(session.current('doc', 3), undefined);
  });

  test('a counterexample is current only at the document version it was found at', () => {
    const session = new Session();
    session.publish('doc', 3, walks);
    assert.equal(session.current('doc', 4), undefined);
  });

  test('a lease taken before an edit or a rerun is no longer valid after it', () => {
    const session = new Session();
    session.publish('doc', 3, walks);
    const lease = session.current('doc', 3);
    assert.ok(lease);
    assert.equal(session.valid('doc', lease, 3), true);
    assert.equal(session.valid('doc', lease, 4), false, 'edited while a picker was open');
    session.publish('doc', 3, walks);
    assert.equal(session.valid('doc', lease, 3), false, 'a newer run replaced it');
    const newer = session.current('doc', 3);
    assert.ok(newer);
    session.invalidate('doc');
    assert.equal(session.valid('doc', newer, 3), false);
  });
});

describe('choosing among several counterexamples', () => {
  const two = [new Walk('a', []), new Walk('b', [])];

  test('returns the chosen walk while the run and document are unchanged', async () => {
    const session = new Session();
    session.publish('doc', 3, two);
    const chosen = await selectWalk(session, 'doc', () => 3, async walks => walks[1]);
    assert.equal(chosen?.walk.model, 'b');
  });

  test('an edit while the model picker is open yields nothing, so no later picker is built', async () => {
    const session = new Session();
    session.publish('doc', 3, two);
    let version = 3;
    const chosen = await selectWalk(session, 'doc', () => version, async walks => {
      version = 4; // the user typed while choosing
      return walks[0];
    });
    assert.equal(chosen, undefined);
  });

  test('a newer run while the picker is open yields nothing', async () => {
    const session = new Session();
    session.publish('doc', 3, two);
    const chosen = await selectWalk(session, 'doc', () => 3, async walks => {
      session.begin('doc');
      session.publish('doc', 3, [new Walk('c', [])]);
      return walks[0];
    });
    assert.equal(chosen, undefined);
  });
});
