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
| `accepted_discipline_checked` | Instance.lean | `accepted_discipline` with the driver "the model's handler, or give up" (`orGiveUp`) and with `OpsPair`, `WellCalled` and the absence of IR failures discharged by boolean checks |
| `TokenRingBag.pass_discipline` | TokenRing.lean | the conclusion on a real model: `pass(s₀, 0)` of the token ring over a bag, from its initial state |
| `reach_upTo` | Instance.lean | where the listed layers are closed (`closedB`: every state at step `K+1` is, as a term, a state within `K` steps), every state the model reaches is one of the listed ones |
| `TokenRingBag.pass_discipline_reach`, `deliver_discipline_reach`, `pass_good_reach`, `deliver_good_reach` | TokenRing.lean | the conclusion for `pass` at every node and for `deliver`, at every state the ring reaches (six states; the layer fixpoint is `layers_closed`), and a good run for each successor there |
| `accepted_discipline_driver` | Instance.lean | `accepted_discipline` from boolean checks for any driver with `HSim`, `Total` and no loop; `accepted_discipline_checked` is its instance |
| `hsim_table`, `driver_good_run` | Driver.lean | a table driver over its own state type simulates the model's handler when the kernel checks each row against the evaluator; each successor is the end of a good run under the driver where `Composed.Source.runs` lists one |
| `TokenRingBag.pass_discipline_slot`, `deliver_discipline_slot`, `init_discipline_slot`, `pass_good_slot`, `deliver_good_slot`, `slot_pass_good_run`, `slot_init_good_run` | TokenRingSlot.lean | the conclusion and the good runs under a one-slot network with state `Option Nat` (six table rows), a state type and table separate from the model's handler, though each row is checked against the model's own evaluator, for `pass`, `deliver` and `init` |
| `TokenRingBag.slot_reflects_deliver`, `slot_fair_subst`, `slotCycle_fair` | SlotFair.lean | `ir_fair_subst` with the slot network as the driver: `Reflects` on `deliver`, and a fair behaviour of it that delivers infinitely often |
| `ESimWScope.esimW_iff_of_errFree`, `bag_esimW_iff`, `slot_not_esimW` | ESimWScope.lean | the scope of `ESimW`: against an error-free model handler it means "the driver never fails"; the slot network does not satisfy it |

No `sorry`; the axioms are Lean's three (CI checks both, the token-ring instance included).

## The hypotheses can be met

`accepted_discipline` assumes a driver that simulates the handler, whose operations return and
whose runs halt, and typing facts about the IR. Instance.lean meets each of them once for every
model: `orGiveUp h` runs the handler and turns a handler failure into a harness failure, so it
simulates `h` (`HSim Eq`), is total and loop-free; `opsPairB` checks that every handler action
with a result yields a pair literal; `WellCalled` and the absence of IR failures follow from a
run of the evaluator that returns `ok` (`hIR_of_runAction`).

A driver need not be the model's handler. Driver.lean gives a table driver over a state type of
its own: rows of (operation, arguments, state, result, next state), anything else a harness
failure. It is finite, so it answers finitely many (operation, state) pairs; that is a limit of
the table driver, not of `accepted_discipline`.

TokenRing.lean instantiates the result on `State::pass` of the token ring over a bag
(`examples/effects/token_ring.spock`, model `bag`). The program is a Lean term written from the
exported IR; the layout, the translation, the checker's verdict, `opsPairB`, the initial state
(the first successor of `init`) and the run of `pass` are each decided by the kernel
(`decide +kernel`, no `Lean.ofReduceBool`). The translator's `trStep` and `cleanE` are
structural recursions so that the kernel reduces them. The term is a snapshot: CI does not
regenerate it from the model.

## Operations and per-key carriers

An operation is named by its interface and operation, `OpName = (iface, op)`, not by the
handler action that implements it; `Den.impl` resolves the name in the model's handler. Two
models that differ only in the handler (token ring over bag, fifo, lossy) translate to terms
that differ only in the type annotations of their expressions (the interface's type is
substituted into `Expr.ty`); the operation terms are the same.

A carrier field of type `Map<K, H>` (keyed_log) is one handle: the whole map. The calculus is
unchanged; two operations are added to `OpE`:

* `call n (some k) args` runs the handler action on the map's entry at `k` (`opAt`: read with
  the IR's own indexing, `idxV`, then write back with `updatePath [.index k]`). The IR form is
  `bind x = op(self.f[k], ..)` with `k` a data local. The translator gives `k` the shape `key`
  (the key the operation read) and `x` the shape `inst`/`pairAt` (the instance it returned).
* A yield `{..self, .., f[k]: x}` with `x` such an instance and `k` its key puts the instance
  back: the term returns the handle the operation returned.
* An operation on such an instance (`bind g = op(h, ..)` with `h` the instance an operation
  at `k` returned, keyed_log's `bump`) is one more `call n (some k) args` on the map; the key is
  read from the first operation's arguments (`ADesc.argsK`). Its result is related to the same
  map and key as the first, since two updates at one key are the last (`updK_updK`), so the
  yield puts it back as above. The first instance's handle is consumed: an operation on it or
  a yield of it is refused.
* `fill m`, from `init`'s `f: {x -> h for x: D}` with `h` the constructor's handle, sets the
  handle to `m` with every value the handle's state (`fillMap`).

Soundness carries one more invariant, `HndOK`: every handle-shaped local names a variable that
holds a handle, whether or not the local is in range of the environments.

## From actions to models

[`ir-bridge.md`](ir-bridge.md) composes the per-action theorems into a model with effects
built from the IR (`EModel.ofIR`) and restates the driver, validator, substitution, commit and
contract theorems of `formal/Composed` on it. The `discipline` executable also reports, per
corpus model, whether the bridge's two hypotheses hold for `next` (pass, fail, or too big).

## Scope

* One carrier field per model, of the interface's type or `Map<K, H>`; two carriers are
  refused.
* Per action: `init`, `next` and every action whose first parameter is the state. Everything
  `next` binds is translated inside it.
* Not translated: invariants, temporal properties, fairness, refinement maps. They may read
  the handler's state; the CI report lists those that do (echo, huang, lamport_mutex).
* Opacity on types: a state field other than the carrier, or an operation result, whose type
  can hold a handler, and a handler struct literal in a model action or function, are refused.

## Trusted

The JSON decoder (`SpockIR.Json`) and the `op` marks read beside it; that the Lean evaluator
(`evalF`, `stepD`) is Spock's semantics (tested by the walk diff, F0014 §2 "The walk diff"); that the exported IR is what
the engine runs. In the general theorems the hypotheses `OpsPair` and `WellCalled` are typing
facts not re-checked; `accepted_discipline_checked` replaces them with checks, as on the token
ring.

## Results (CI)

All 23 effect models accept every action, keyed_log included; none is outside. IR mutants: 22
cases (single-rule violations refused, scope mutants outside, controls accepted), 8 of them on
keyed_log (a second operation at the key, the instance not put back, put back at another key,
a key that reads the handler, the carrier filled from data, an operation on an instance a
chained operation consumed, that instance put back, and the control).
