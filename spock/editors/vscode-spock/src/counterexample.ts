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
