# The effects discipline, checked in Lean

## Opt in

Use [`effect` instead of `trait`](F0014-effects-and-certificates.md#opting-into-action-discipline)
for the interface whose handlers you want to track. The
[token ring](../spock/examples/effects/token_ring.spock) declares `effect Net`.
After sending, the action must store the returned network handle and
account for both delivery and loss. A read through `&self` alone does
not commit the step.

`spock check` runs the Rust checks. For a separate Lean verdict, export the
model with `spock check SPEC --model NAME --ir-json FILE`. Pass that file to the
`discipline` executable built in `formal/Discipline`. Read the per-action
`verdicts` for `init`, `next` and each state action. A refused action exits 1.
A `layout` reason means the checker could not check the actions. Use
`discipline --strict FILE` to make that outcome exit 1 too. The separate
`bridge` result for `next` does not affect the exit status.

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
| `disciplineRB_sound` | Check.lean | a term accepted with reads is `WT` and `SCommittedR RdE` (a read is no commit point; see Reads) |
| `evalF_clean` | Clean.lean | an expression the translator treats as data has one value whatever the handlers hold |
| `faithful` | Faithful.lean | without IR failures, the term's good runs under the model's handler end in exactly the action's successors, handle put back into the carrier |
| `faithful_init` | Faithful.lean | the same for `init`, from each handle the constructor makes |
| `faithful_err` | Faithful.lean | a failing term run implies a failing IR run (the converse fails on budget errors and on receivers the term does not evaluate) |
| `accepted_discipline` | Faithful.lean | `Source.discipline` stated on the IR action: a total driver simulating the model's handler, on an accepted action, goes on from every prefix, and each good end is an IR successor with a related handle |
| `accepted_discipline_init` | Faithful.lean | the same for `init` |
| `accepted_disciplineR`, `accepted_disciplineR_init` | Faithful.lean | `Source.disciplineR` stated on the IR action: as `accepted_discipline`, or every operation of the prefix is a read and, if the driver's reads change no handle, the prefix left the driver's handle as it started |
| `hd_pure` | Faithful.lean | the model's handler changes no handle on a read |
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

* `call n [.index k] args` runs the handler action on the map's entry at `k` (`opAt`: read
  with the IR's own indexing, `idxV`, then write back with `updatePath [.index k]`). The IR form is
  `bind x = op(self.f[k], ..)` with `k` a data local. The translator gives `k` the shape `key`
  (the key the operation read) and `x` the shape `inst`/`pairAt` (the instance it returned).
* A yield `{..self, .., f[k]: x}` with `x` such an instance and `k` its key puts the instance
  back: the term returns the handle the operation returned.
* An operation on such an instance (`bind g = op(h, ..)` with `h` the instance an operation
  at `k` returned, keyed_log's `bump`) is one more `call n [.index k] args` on the map; the key is
  read from the first operation's arguments (`ADesc.argsK`). Its result is related to the same
  map and key as the first, since two updates at one key are the last (`updK_updK`), so the
  yield puts it back as above. The first instance's handle is consumed: an operation on it or
  a yield of it is refused.
* `fill [] m`, from `init`'s `f: {x -> h for x: D}` with `h` the constructor's handle, sets
  the handle to `m` with every value the handle's state (`fillMap`).

Soundness carries one more invariant, `HndOK`: every handle-shaped local names a variable that
holds a handle, whether or not the local is in range of the environments.

## Several carrier fields

A model may bind several interfaces, one carrier field each (`bench/effects/replicated_log.
spock`: `net: Net` and `disks: Map<Node, Disk>`). `Layout.cf` lists the carrier fields in field
order, with one constructor (`Layout.ctor`) and key type each. With one carrier field nothing
below applies and the term is the one above.

With `n > 1` fields the calculus keeps one handle: the tuple of the carrier fields. The state
`s` is related to the placeholder state with `P` in every carrier field and the handle `t` by
`s = plugF cf fs t`, which sets field `cf[c]` to component `c` of `t` (`part`). An operation on
field `c` runs at the path `[.component c]`, plus `[.index k]` on a per-key field: `OpE.call n
path args` and `fill path m` take the path, and `hd` runs the handler action on the handle's
part there (`opAt`, `fillAt`). The IR forms and their terms:

* `init` starts with a row of `n` constructor binds, one per carrier field in any order
  (`ctorBlock`); each local gets the shape `inst h h c none`, the component `c` of the handle
  to come. Fields of one interface share a constructor action, so a call makes the field that
  the state literal after the row puts its local into (`Step.want`), or an instance an
  operation on it returns (`let (h, r) = l.op(..)`); `Layout.ctorAt` takes that field if the
  call's constructor is its and the row has not made it, and otherwise the first such field
  not yet made. The row and the literal may therefore list the fields in any order, as in the
  Rust front end, for which the calls are fresh instances of one constructor
  (`examples/effects/init_order.spock`). The choice is only a preference: the literal is
  checked as before, the proofs use only that the field's constructor is the call's
  (`Layout.ctorAt_some`), and `translate` still refuses a row that does not make each field
  once. The theorems take the handle from `CtorRun`: with one field, a run of its
  constructor; with several, a tuple whose component `c` is a run of field `c`'s constructor.
* An operation names its receiver by field: `self.f.op(..)`, `self.f[k].op(..)`, or an
  instance an earlier operation on the same field returned (`multiRecv`). Its result is an
  instance of field `c` of the new live handle.
* A yield returns the live state (`let s2 = act(s); s2`), an update `{..s, f: x, g[k]: y, ..}`
  that puts back every carrier field an operation took since `s` and only instances that are
  still current, or a state literal in `init` with one instance per field (fills for per-key
  fields). The term evaluates the update on the data fields only; the carrier fields come back
  in the returned handle.

The frame records the operations since its start, `(old, new, c)` (`Fr.steps`). A handle
variable is current for field `c` when no operation since it touched `c` (`Fr.current`); the
soundness invariant adds `CurOK`: a handle current for `c` agrees with the live handle on
component `c`. That is what lets an instance taken before an operation on another field be
put back, and refuses one taken before an operation on its own field.

Several carrier fields may hold one interface (`left: any Pipeline, right: any Pipeline`,
F0014 rev 2.15). Nothing above names a field by its interface: an operation's field is its
receiver's, and an instance goes back only into the field it came from. `translate` refuses a
handler type that implements two interfaces when two carrier fields hold it, since a field's
interface would then be unknown, and a row of constructors that does not make each field once.
`ci/discipline.sh` checks `two_counters` (three fields of one interface, one per key) and
`init_order` (the same with its init out of field order), and `ci/discipline_mutants.py`
refuses a swapped field, an operation on the other field of the interface, a stale receiver,
a missing constructor, and in `init_order` one instance in two fields and an instance an
operation in `init` consumed. With one field the theorems are unchanged; `faithful`, `faithful_init` and
`accepted_discipline` are stated with `plugL`/`carrierL`, which are `plug`/`carrier` on a
one-field layout (`plugL_one`, `carrierL_one`).

## Reads

A read is a function whose first parameter is a handler (`fn is_ready(&self) -> Bool`, F0014
rev 2.14). The translator accepts a call of one as a whole condition (`if`, `require`) or as
the value of a `let`, on a carrier field the step still holds, with clean further arguments
(`Layout.readCall`, `readPre`). It becomes an operation of the calculus that rebinds the live
handle to itself, `ITm.rd` with the command `OpE.read n path args`, so `WT` is unchanged. The
model's handler runs the function with the IR evaluator on the handle's part at `path` (the
field's component with several carrier fields) and leaves the handle as it was (`hd_pure`).
`Tr.rdIte` and `Tr.rdLet` specify the two forms, and `tr_fwd`/`tr_bwd` cover them, so
`faithful` and `faithful_init` hold as stated.

A read is not a commit point. `SCommittedR Rd` (`formal/Composed`, `EffectSourceReads.lean`;
`Prog.CommittedR` in `EffectCommitReads.lean`) is `SCommitted` where the code after operations
of `Rd` only is unrestricted: a guard after a read and before the first operation is allowed,
a guard after an operation is refused as before. Its theorems weaken the conclusion of
`Source.discipline` (`Prog.driver_commit`) by one case: the run goes on to an end, or every
operation of the prefix is a read (`Source.disciplineR`, `Prog.driver_commitR`); and if the
driver's reads change no handle (`PureOn`), such a prefix leaves the driver's handle where it
started (`sprefix_reads_state`, `prefixL_pure_state`). The checker decides it as
`disciplineRB` (`disciplineRB_sound`), and `accepted_disciplineR` is the IR theorem. The strict
check `disciplineB`, which counts a read as an operation, still gives `accepted_discipline` to
terms without a guard after a read. The `discipline` executable accepts with `disciplineRB` and
reports, for an action with reads, its reads and the strict verdict (`"reads"`, `"strict"`).
The IR bridge checks labels the same way (`ir-bridge.md`).

Refused, with the message: a read of an instance an operation returned, or at a key of a
per-key carrier ("a read of an instance, or at a key"); a read nested in a larger expression,
or as a further argument ("... reads a handler"). `ci/discipline_mutants.py` refuses a read of
a field an operation consumed, a guard after an operation that a read decides, and a handler
as a read's further argument.

## From actions to models

[`ir-bridge.md`](ir-bridge.md) composes the per-action theorems into a model with effects
built from the IR (`EModel.ofIR`) and restates the driver, validator, substitution, commit and
contract theorems of `formal/Composed` on it. The `discipline` executable also reports, per
corpus model, whether the bridge's two hypotheses hold for `next` (pass, fail, or too big).

## Scope

* Carrier fields of an interface's type or `Map<K, H>`, any number, several of one interface
  allowed, each made by one constructor call in `init`'s first row. One key per path.
* Per action: `init`, `next` and every action whose first parameter is the state. Everything
  `next` binds is translated inside it.
* Reads of a handler (`fn is_ready(&self) -> Bool`) as a whole condition or `let` value, on a
  carrier field the step holds (Reads). Leo's `dual_8/20/50` read in `left_publish` and
  `right_publish`, and accept all 7 actions.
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

The [full run](https://github.com/joshvera/vrai/actions/runs/49717471256)
compared original and `fmt --effects` sources for 293 core models and 56 effects
benchmarks. **49 of 349 models exercised action discipline** (8 core, 41
benchmarks). Lean accepted all 369 actions. The separate bridge check for
`next` passed on 31 models and exceeded its 2,000-state cap on 18.

The other 300 models have recorded refusal reasons. Of 51 models declaring
effects, Rust refused two shared-wire models because symmetry reduction
would miss states. Among the 298 without effects, 280 had no interface
operations, seven failed Rust lowering and eleven used types the Lean
decoder could not read. The full job runs nightly and on manual dispatch.

The shorter [discipline suite](../ci/discipline.sh) includes fixtures and
explicit opt-ins. It checks 43 models and runs seven positive controls,
33 action mutants and two layout mutants. Each mutant must produce its
[exact diagnostic](../ci/discipline_mutants.py). For example, a guard after
an operation must fail commitment even though a stale yield can fail typing
on the very same action.
