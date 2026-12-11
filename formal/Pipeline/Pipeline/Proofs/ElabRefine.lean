import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.IncrementLocked
import Pipeline.Surface.Gen.IncrementLocked
import Pipeline.Surface.Gen.IncrementAbstract
import Pipeline.Surface.Gen.IncrementRacy
import Pipeline.Surface.GenG.Peterson
import Pipeline.Surface.Gen.Peterson
import Pipeline.Surface.Gen.Lock
import Pipeline.Surface.GenG.Paxos
import Pipeline.Surface.GenG.IncrementSeq
import Pipeline.Surface.GenG.LockHs
import Pipeline.Surface.GenG.EffectsTokenRing
import Pipeline.Surface.GenG.Gate
import Pipeline.Surface.Gen.GateSpec
import Pipeline.Surface.GenG.Phantom
import Pipeline.Surface.Gen.TickSpec

/-!
# Compiled refinements of `.spock` files

Corpus refinements of `ci/refines_expected.txt`, from `surface_ast_dump`'s source
graph of the model's file and the files it uses. Each theorem runs the typed translator's
refinement (`Frontend.refined`), the search, the ranks and `checkRefine` in one closed term that
`native_decide` evaluates. Axioms: Lean's three and that theorem's `native_decide` axiom.
-/

namespace Pipeline.Proofs.ElabRefine

open Pipeline.Surface

def incrementDeps : List (String × File) :=
  [("increment_abstract", Gen.incrementAbstract), ("increment_racy", Gen.incrementRacy)]

/-- **`increment_locked.spock`, `two_threads`, refines `increment_abstract::main`** via
`State::as_abstract` (9 states). -/
theorem incrementLockedAbstract : ElabRefines (Tr.Frontend.ofJson GenG.incrementLocked) "two_threads" 0 :=
  elabRefinesK (fuel := 100) (by native_decide)

/-- **`increment_locked.spock`, `two_threads`, refines `increment_racy::main`** via
`State::as_racy`. -/
theorem incrementLockedRacy : ElabRefines (Tr.Frontend.ofJson GenG.incrementLocked) "two_threads" 1 :=
  elabRefinesK (fuel := 100) (by native_decide)

/-- **`peterson.spock`, `two_procs`, refines `lock::main`** via `State::as_lock` (42 states). -/
theorem petersonLock : ElabRefines (Tr.Frontend.ofJson GenG.peterson) "two_procs" 0 :=
  elabRefinesK (fuel := 100) (by native_decide)

/-- **`paxos.spock`, `one_acceptor`, refines `voting::main`** via `State::as_voting` (25
states; the last four lines of `ci/refines_expected.txt`: the model declares a symmetry, and this is the model without
reduction). -/
theorem paxosOneAcceptorVoting : ElabRefines (Tr.Frontend.ofJson GenG.paxos) "one_acceptor" 0 :=
  elabRefinesK (fuel := 100) (by native_decide)

/-- **`increment_seq.spock`, `seq_threads`, refines `increment_abstract::main`** (9 states): a
state with a sequence built by comprehensions, in `elab`'s layout of sequences. -/
theorem incrementSeqAbstract : ElabRefines (Tr.Frontend.ofJson GenG.incrementSeq) "seq_threads" 0 :=
  elabRefinesK (fuel := 100) (by native_decide)

/-- **`increment_seq.spock`, `seq_threads`, refines `increment_racy::main`**. -/
theorem incrementSeqRacy : ElabRefines (Tr.Frontend.ofJson GenG.incrementSeq) "seq_threads" 1 :=
  elabRefinesK (fuel := 100) (by native_decide)

def lockHsDeps : List (String × File) := [("lock", Gen.lock), ("peterson", Gen.peterson)]

/-- **`lock_hs.spock`, `two_procs`, refines `lock::main`** via `State::as_lock` (28 states).
Its invariant `lock_inv` is `lock::State`'s, on the mapped state. -/
theorem lockHsLock : ElabRefines (Tr.Frontend.ofJson GenG.lockHs) "two_procs" 0 :=
  elabRefinesK (fuel := 100) (by native_decide)

/-- **`lock_hs.spock`, `two_procs`, refines `peterson::main`** via `State::as_peterson`. -/
theorem lockHsPeterson : ElabRefines (Tr.Frontend.ofJson GenG.lockHs) "two_procs" 1 :=
  elabRefinesK (fuel := 100) (by native_decide)

/-- **`examples/effects/token_ring.spock`, `live`, refines `ring_spec::main`** via
`State::as_spec` (6 states): the ring over the effect `Net` bound to the handler `Lossy`,
under `weakly_fair(State::deliver)`. -/
theorem effectsTokenRingLive :
    ElabRefines (Tr.Frontend.ofJson GenG.effectsTokenRing) "live" 0 :=
  elabRefinesK (fuel := 100) (by native_decide)

def gateDeps : List (String × File) := [("gate_spec", Gen.gateSpec)]

/-- **`ci/fair/gate.spock`, `fair`, refines `gate_spec::main`** (12 states; not corpus): weak
and strong fairness on both sides. -/
theorem gateFair : ElabRefines (Tr.Frontend.ofJson GenG.gate) "fair" 0 :=
  elabRefinesK (fuel := 100) (by native_decide)

/-- Negative tests (`ci/refines_expected.txt`, `starved` and `held`): `gate` with `take` only weakly fair, and with
`unlock` not fair. -/
example : checkElabRefine (Tr.Frontend.ofJson GenG.gate) "starved" 0 (fun M A f => !verifyRefineK M A f 100) =
    true := by native_decide

example : checkElabRefine (Tr.Frontend.ofJson GenG.gate) "held" 0 (fun M A f => !verifyRefineK M A f 100) =
    true := by native_decide

/-! ## Machine closure

`ci/vacuous/phantom.spock`: fairness of an action that is not a step of `next`. -/

def tickDeps : List (String × File) := [("tick_spec", Gen.tickSpec)]

/-- The control: `toggle` weakly fair and `next`. The verdict includes machine closure. -/
theorem phantomToggles : ElabRefines (Tr.Frontend.ofJson GenG.phantom) "toggles" 0 :=
  elabRefinesK (fuel := 100) (by native_decide)

/-- **A vacuous refinement.** `stuck` never steps and declares `toggle`, which is always
enabled, weakly fair: it has no fair behaviour, so it refines every spec under every mapping
(`refines_of_no_fairBehavior`). -/
theorem phantomStuck_vacuous : OfElabRefine (Tr.Frontend.ofJson GenG.phantom) "stuck" 0
    (fun M _ _ => ¬ ∃ σ, M.FairBehavior σ) :=
  checkElabRefine_sound (check := fun M _ _ => phantomB M (SearchK.search M 100) 0)
    (fun _ _ _ => phantomB_sound) (by native_decide)

/-- **It is rejected**, and by machine closure (the sub-action condition fails and so does the
exact test): also against the spec without its fairness, where nothing else is left to fail;
and without its own fairness it passes that. -/
theorem phantomStuck_rejected : checkElabRefine (Tr.Frontend.ofJson GenG.phantom) "stuck" 0
    (fun M A f => !verifyRefineK M A f 100 &&
      !verifyRefineK M { A with fairness := [] } f 100 &&
      verifyRefineK { M with fairness := [] } { A with fairness := [] } f 100) = true := by
  native_decide

/-- **Machine closed without the sub-action condition.** `avoids` declares `ghost`, no step of
`next`, strongly fair. A fair behaviour stops where `ghost` is disabled, so the fairness is
machine closed: the exact test (`closedB`, `formal/Cert`'s `mcB`) passes it. -/
theorem phantomAvoids : ElabRefines (Tr.Frontend.ofJson GenG.phantom) "avoids" 0 :=
  elabRefinesK (fuel := 100) (by native_decide)

/-- The sub-action condition does not hold of `avoids`: the exact test is what passes it. -/
example : checkElabRefine (Tr.Frontend.ofJson GenG.phantom) "avoids" 0
    (fun M _ _ => !(SearchK.search M 100).all fun s =>
      M.view.subB (succs M M.next s) (M.fairness.map fun a => succs M a.act s) s) = true := by
  native_decide

/-- Negative test, a wrong mapping: `as_racy` for `as_abstract`. `checkElabRefine` runs the
check on what `elabRefine` gives, here with the two mappings exchanged. -/
example : checkElabRefine (Tr.Frontend.ofJson GenG.incrementLocked) "two_threads" 0
    (fun M A _ => match (Tr.Frontend.ofJson GenG.incrementLocked).refined "two_threads" 1 with
      | .ok r => !verifyRefineK M A r.map 100
      | .error _ => false) = true := by native_decide

/-- Negative test, a spec the model does not refine: `peterson` against `lock::main` with
`next` weakly fair. `peterson` declares no fairness, so it may stop. -/
example : checkElabRefine (Tr.Frontend.ofJson GenG.peterson) "two_procs" 0
    (fun M A f => !verifyRefineK M { A with fairness := [⟨false, A.next⟩] } f 100) = true := by
  native_decide

/-- Negative test: a refinement the model does not declare is not verified. -/
example : checkElabRefine (Tr.Frontend.ofJson GenG.peterson) "two_procs" 1
    (verifyRefineK · · · 100) = false := by native_decide

end Pipeline.Proofs.ElabRefine

#print axioms Pipeline.Proofs.ElabRefine.incrementLockedAbstract
#print axioms Pipeline.Proofs.ElabRefine.incrementLockedRacy
#print axioms Pipeline.Proofs.ElabRefine.petersonLock
#print axioms Pipeline.Proofs.ElabRefine.paxosOneAcceptorVoting
#print axioms Pipeline.Proofs.ElabRefine.incrementSeqAbstract
#print axioms Pipeline.Proofs.ElabRefine.lockHsPeterson
#print axioms Pipeline.Proofs.ElabRefine.effectsTokenRingLive
#print axioms Pipeline.Proofs.ElabRefine.gateFair
#print axioms Pipeline.Proofs.ElabRefine.phantomStuck_vacuous
