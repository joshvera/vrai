# The effects discipline, checked in Lean

Status: implemented (`formal/Discipline`, CI `discipline.yml`).

## Purpose

The source calculus (`formal/Composed/Composed/EffectSource*.lean`) proves that opacity,
linearity and commit, stated as `WT` and `SCommitted` on terms `Source.Tm`, give adequacy, the
frame, representation independence and the driver theorem `Source.discipline`. This package
connects those theorems to Spock models: a Lean translator reads each exported IR action as a
term, a Lean checker decides `WT` and `SCommitted` of it, and proofs show that the term means
the IR action. The Rust typed check (`spock_types/src/effects/typed.rs`) is a fast first pass
that nothing relies on.

## What is proved

| theorem | file | statement |
|---|---|---|
| `disciplineB_sound` | Check.lean | an accepted term is `WT` and `SCommitted` |
| `evalF_clean` | Clean.lean | an expression the translator treats as data has one value whatever the handlers hold |
| `faithful` | Faithful.lean | without IR failures, the term's good runs under the model's handler end in exactly the action's successors, handle put back into the carrier |
| `faithful_init` | Faithful.lean | the same for `init`, from each handle the constructor makes |
| `faithful_err` | Faithful.lean | a failing term run implies a failing IR run (the converse fails on budget errors and on receivers the term does not evaluate) |
| `accepted_discipline` | Faithful.lean | `Source.discipline` stated on the IR action: a total driver simulating the model's handler, on an accepted action, goes on from every prefix, and each good end is an IR successor with a related handle |
| `accepted_discipline_init` | Faithful.lean | the same for `init` |

No `sorry`; the axioms are Lean's three (CI checks both).

## Scope

* One carrier field per model; a per-key carrier (`Map<K, H>`) or two carriers are refused
  (keyed_log).
* Per action: `init`, `next` and every action whose first parameter is the state. Everything
  `next` binds is translated inside it.
* Not translated: invariants, temporal properties, fairness, refinement maps. They may read
  the handler's state; the CI report lists those that do (echo, huang, lamport_mutex).
* Opacity on types: a state field other than the carrier, or an operation result, whose type
  can hold a handler, and a handler struct literal in a model action or function, are refused.

## Trusted

The JSON decoder (`SpockIR.Json`) and the `op` marks read beside it; that the Lean evaluator
(`evalF`, `stepD`) is Spock's semantics (tested by the walk diff); that the exported IR is what
the engine runs; the hypotheses above (`OpsPair`, `WellCalled`) are typing facts not re-checked.

## Results (CI)

21 of 23 effect models accept every action; the two keyed_log models are outside. IR mutants:
14 cases (single-rule violations refused, scope mutants outside, controls accepted).
