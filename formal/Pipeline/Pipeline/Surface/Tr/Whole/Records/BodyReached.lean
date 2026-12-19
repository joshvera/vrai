import Pipeline.Surface.Tr.Whole.Records.BodyProvenance
import Pipeline.Surface.Tr.Whole.Records.CheckerSchedule

/-!
# F0019, #440. Shared reachability interface, frozen at round 9

The expression, statement and record proofs use the same successful recording
history. A change to this interface needs a separate diff, counterexample and
review round. Import this module for the proved interface. The proof that
links these visits to selected requests is in `BodyDispatch`.

## Reading a visit

* `BodyHistory.At w i p` identifies the actual dispatch, recording owner and
  checked block. `At.installed` recovers the receiver and parameter bindings.
  `BodyEntry.CommittedEntry` also fixes the entire start state at the first
  dispatch of this key in the completed run. Its position j can differ from i.
* `BodyStmt.BlockTrace` records the actual checker loop (ICR #7).
  `OrdinaryTrace` brackets `Suffixes` with scope entry and exit. For a
  Result function using `?`, `ResultTrace` carries `ResultSuffixes` at
  `checkDepth`, including the checked operand and success binding. Each
  `Head` supplies the checker equations for its children. Continue in the
  head's post-state with the same tail, expectation, result and final state,
  through the empty suffix. `BodyBindings.patternTrace`, `Introduced` and
  `patternVisible` preserve ordered writes, their origins and shadowing.
* For selected roots, `BodyStmt.RootLookup` requires `BodyLimits.roots` success,
  `BodyEntry.Requested` and the final signature. `RootDeclaration` ties every
  visit of that key to the selected item, unit, kind, argument types and result.
  Init takes no arguments. Next and each indexed Boolean test take one state,
  either a receiver or one named parameter. `BodyStmt.checkedRoot` is conditional
  on this correspondence. It gives `BodyEntry.Entry` for the graph and
  `BodyEntry.Scope` under `StateBinding`. State-only replay also needs
  `w.source = BodyEntry.recordingStart st`.
-/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface

variable {g : Graph} {m : String} {st : Check.St}

/-- The position and the two projections of `BodyStmt.checkedStatements`.
A visit with no callable signature yields no block. -/
def Reached (w : BodyHistory.History g m st) (i : Nat) (v : BodyHistory.Visit) : Prop :=
  w.visits[i]? = some v ∧
  ∃ k sig a, BodyHistory.lookup v = .ok (k,sig,a) ∧
    match sig with
    | none => BodyHistory.blockAt v = none
    | some sig =>
      (∃ p, BodyHistory.At w i p ∧ p.key = k ∧ p.item = v.job.item ∧
        p.sig = sig ∧ BodyStmt.BlockTrace p) ∧
      (∃ j q, BodyHistory.At w j q ∧ q.key = k ∧
        BodyEntry.CommittedEntry st k q.start (.graph g m) ∧ BodyStmt.BlockTrace q)

/-- All and only visits in this completed history. Selection, limits, target
layouts and translation success play no part in the source derivation. -/
theorem checkedReached (hc : Check.checkModel g m true = .ok st) :
    ∃ w : BodyHistory.History g m st, ∀ i v, w.visits[i]? = some v ↔ Reached w i v := by
  obtain ⟨w, visits⟩ := BodyStmt.checkedStatements hc
  exact ⟨w, fun i v => ⟨fun pos => ⟨pos, visits i v pos⟩, fun h => h.1⟩⟩

/-!
## Checker effects and remaining obligations

`CheckerLemmas.lean` proves the three effects used for selected requests.

* `setupEffects` preserves the resolved input and accounts for declared
  functions and actions through ordinary jobs and pending instances.
* `visitEffects` preserves that input and earlier declarations while a
  completed ordinary or specialized visit can enqueue more instances.
* `loweringEffects` does the same across model and spec lowering, before
  the second drain. A selected generic initializer can still be pending here.

`BodySound.rootLookup` applies `BodyHistory.callableCoverage` and
`BodyHistory.declarationPreservation` to successful selection and the
selected declaration lookups. `BodySound.start` uses `recordingStartOfStable`
with `BodyHistory.resolvedInputStability` for the state-only replay equation.

The family proofs still owe descent from these checker equations to nested
occurrences, target scope and layout, lookup agreement, continuation and fuel
preservation, and the named limit split for `checkedCases` and `checkedSound`.
`Reached` alone makes no translation claim.
-/
end Pipeline.Surface.Tr.Fragment.Whole.Records
