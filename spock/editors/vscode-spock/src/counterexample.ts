// Stepping through a counterexample. No `vscode` import: plain data in, plain data out.
import type { Location, TraceStep } from './check';

/** A cursor over the states of one counterexample. It never leaves the trace. */
export class Walk {
  private position = 0;

  constructor(readonly model: string, readonly steps: readonly TraceStep[]) {}

  get index(): number {
    return this.position;
  }

  current(): TraceStep | undefined {
    return this.steps[this.position];
  }

  next(): TraceStep | undefined {
    this.position = Math.min(this.position + 1, this.steps.length - 1);
    return this.current();
  }

  previous(): TraceStep | undefined {
    this.position = Math.max(this.position - 1, 0);
    return this.current();
  }

  jump(index: number): TraceStep | undefined {
    if (index >= 0 && index < this.steps.length) this.position = index;
    return this.current();
  }
}

/** The step's action line, such as `State::read(a)`, or `initial state`. */
export function describeAction(step: TraceStep): string {
  return step.action === null ? 'initial state' : `${step.action}(${step.args.join(', ')})`;
}

/**
 * The source location linked to this step: the verified declaration of a failure the checker
 * attributes to this state. The report gives no location for the actions themselves, so a step
 * without a failure has none, and nothing is guessed.
 */
export function declarationAt(step: TraceStep): Extract<Location, { kind: 'declaration' }> | undefined {
  for (const failure of step.failures) {
    if (failure.location.kind === 'declaration') return failure.location;
  }
  return undefined;
}

/** Plain text of one step: header, then every field, marking the ones the action changed. */
export function renderStep(step: TraceStep, total: number): string {
  const lines = [`State ${step.index} of ${total - 1}: ${describeAction(step)}`];
  for (const field of step.fields) {
    lines.push(`  ${field.name} = ${field.value}${step.changed.includes(field.name) ? '  (changed)' : ''}`);
  }
  for (const failure of step.failures) {
    const where = failure.location.kind === 'declaration'
      ? `declared at line ${failure.location.range.start.line + 1}`
      : 'no verified source location';
    lines.push(`  ! ${failure.message} (${where})`);
  }
  return lines.join('\n');
}

/** What is shown for one document: the walks, and the document version they were found at. */
export interface Shown {
  readonly version: number;
  readonly walks: readonly Walk[];
}

/**
 * The counterexamples currently shown, per document. A holder that waits (a picker, an async run)
 * keeps the `Shown` it started from and asks `valid` before acting on it, so an edit or a newer run
 * in between makes it a no-op.
 */
export class Session {
  private readonly shown = new Map<string, Shown>();

  /** A new run starts: nothing from the previous one stays navigable. */
  begin(key: string): void {
    this.shown.delete(key);
  }

  publish(key: string, version: number, walks: readonly Walk[]): void {
    this.shown.set(key, { version, walks });
  }

  invalidate(key: string): void {
    this.shown.delete(key);
  }

  /** What is shown for `key`, only if it was found at this document version. */
  current(key: string, version: number): Shown | undefined {
    const shown = this.shown.get(key);
    return shown !== undefined && shown.version === version ? shown : undefined;
  }

  valid(key: string, lease: Shown, version: number): boolean {
    return this.shown.get(key) === lease && lease.version === version;
  }
}

export async function selectWalk(
  session: Session,
  key: string,
  version: () => number,
  pick: (walks: readonly Walk[]) => Promise<Walk | undefined>,
): Promise<{ lease: Shown; walk: Walk } | undefined> {
  const lease = session.current(key, version());
  if (lease === undefined || lease.walks.length === 0) return undefined;
  const walk = lease.walks.length === 1 ? lease.walks[0] : await pick(lease.walks);
  // The picker was open across an await: an edit or a newer run makes the choice stale.
  if (walk === undefined || !session.valid(key, lease, version())) return undefined;
  return { lease, walk };
}
