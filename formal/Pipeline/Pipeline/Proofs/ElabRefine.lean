import Pipeline.Surface.Verify
import Pipeline.Surface.Gen.IncrementLocked
import Pipeline.Surface.Gen.IncrementAbstract
import Pipeline.Surface.Gen.IncrementRacy
import Pipeline.Surface.Gen.Peterson
import Pipeline.Surface.Gen.Lock
import Pipeline.Surface.Gen.Paxos
import Pipeline.Surface.Gen.Voting
import Pipeline.Surface.Gen.IncrementSeq
import Pipeline.Surface.Gen.LockHs
import Pipeline.Surface.Gen.EffectsTokenRing
import Pipeline.Surface.Gen.RingSpec
import Pipeline.Surface.Gen.Gate
import Pipeline.Surface.Gen.GateSpec
import Pipeline.Surface.Gen.Phantom
import Pipeline.Surface.Gen.TickSpec

/-!
# Kernel-checked refinements of `.spock` files

Corpus refinements of `ci/refines_expected.txt`, from `ast_dump`'s trees of the
model's file and of the files it uses. Each theorem runs `elabRefine`, the search, the ranks
and `checkRefine` in one closed term that `decide +kernel` evaluates. Axioms: Lean's three.
-/

namespace Pipeline.Proofs.ElabRefine

open Pipeline.Surface

def incrementDeps : List (String × File) :=
  [("increment_abstract", Gen.incrementAbstract), ("increment_racy", Gen.incrementRacy)]

/-- **`increment_locked.spock`, `two_threads`, refines `increment_abstract::main`** via
`State::as_abstract` (9 states). -/
theorem incrementLockedAbstract : ElabRefines (.elab Gen.incrementLocked incrementDeps) "two_threads" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **`increment_locked.spock`, `two_threads`, refines `increment_racy::main`** via
`State::as_racy`. -/
theorem incrementLockedRacy : ElabRefines (.elab Gen.incrementLocked incrementDeps) "two_threads" 1 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **`peterson.spock`, `two_procs`, refines `lock::main`** via `State::as_lock` (42 states). -/
theorem petersonLock : ElabRefines (.elab Gen.peterson [("lock", Gen.lock)]) "two_procs" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **`paxos.spock`, `one_acceptor`, refines `voting::main`** via `State::as_voting` (25
states; the last four lines of `ci/refines_expected.txt`: the model declares a symmetry, and this is the model without
reduction). -/
theorem paxosOneAcceptorVoting : ElabRefines (.elab Gen.paxos [("voting", Gen.voting)]) "one_acceptor" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **`increment_seq.spock`, `seq_threads`, refines `increment_abstract::main`** (9 states): a
state with a sequence built by comprehensions, in `elab`'s layout of sequences. -/
theorem incrementSeqAbstract : ElabRefines (.elab Gen.incrementSeq incrementDeps) "seq_threads" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **`increment_seq.spock`, `seq_threads`, refines `increment_racy::main`**. -/
theorem incrementSeqRacy : ElabRefines (.elab Gen.incrementSeq incrementDeps) "seq_threads" 1 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

def lockHsDeps : List (String × File) := [("lock", Gen.lock), ("peterson", Gen.peterson)]

/-- **`lock_hs.spock`, `two_procs`, refines `lock::main`** via `State::as_lock` (28 states).
Its invariant `lock_inv` is `lock::State`'s, on the mapped state. -/
theorem lockHsLock : ElabRefines (.elab Gen.lockHs lockHsDeps) "two_procs" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **`lock_hs.spock`, `two_procs`, refines `peterson::main`** via `State::as_peterson`. -/
theorem lockHsPeterson : ElabRefines (.elab Gen.lockHs lockHsDeps) "two_procs" 1 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **`examples/effects/token_ring.spock`, `live`, refines `ring_spec::main`** via
`State::as_spec` (6 states): the ring over the effect `Net` bound to the handler `Lossy`,
under `weakly_fair(State::deliver)`. -/
theorem effectsTokenRingLive :
    ElabRefines (.elab Gen.effectsTokenRing [("ring_spec", Gen.ringSpec)]) "live" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

def gateDeps : List (String × File) := [("gate_spec", Gen.gateSpec)]

/-- **`ci/fair/gate.spock`, `fair`, refines `gate_spec::main`** (12 states; not corpus): weak
and strong fairness on both sides. -/
theorem gateFair : ElabRefines (.elab Gen.gate gateDeps) "fair" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- Negative tests (`ci/refines_expected.txt`, `starved` and `held`): `gate` with `take` only weakly fair, and with
`unlock` not fair. -/
example : checkElabRefine (.elab Gen.gate gateDeps) "starved" 0 (fun M A f => !verifyRefineK M A f 100) =
    true := by decide +kernel

example : checkElabRefine (.elab Gen.gate gateDeps) "held" 0 (fun M A f => !verifyRefineK M A f 100) =
    true := by decide +kernel

/-! ## Machine closure

`ci/vacuous/phantom.spock`: fairness of an action that is not a step of `next`. -/

def tickDeps : List (String × File) := [("tick_spec", Gen.tickSpec)]

/-- The control: `toggle` weakly fair and `next`. The verdict includes machine closure. -/
theorem phantomToggles : ElabRefines (.elab Gen.phantom tickDeps) "toggles" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **A vacuous refinement.** `stuck` never steps and declares `toggle`, which is always
enabled, weakly fair: it has no fair behaviour, so it refines every spec under every mapping
(`refines_of_no_fairBehavior`). -/
theorem phantomStuck_vacuous : OfElabRefine (.elab Gen.phantom tickDeps) "stuck" 0
    (fun M _ _ => ¬ ∃ σ, M.FairBehavior σ) :=
  checkElabRefine_sound (check := fun M _ _ => phantomB M (SearchK.search M 100) 0)
    (fun _ _ _ => phantomB_sound) (by decide +kernel)

/-- **It is rejected**, and by machine closure (the sub-action condition fails and so does the
exact test): also against the spec without its fairness, where nothing else is left to fail;
and without its own fairness it passes that. -/
theorem phantomStuck_rejected : checkElabRefine (.elab Gen.phantom tickDeps) "stuck" 0
    (fun M A f => !verifyRefineK M A f 100 &&
      !verifyRefineK M { A with fairness := [] } f 100 &&
      verifyRefineK { M with fairness := [] } { A with fairness := [] } f 100) = true := by
  decide +kernel

/-- **Machine closed without the sub-action condition.** `avoids` declares `ghost`, no step of
`next`, strongly fair. A fair behaviour stops where `ghost` is disabled, so the fairness is
machine closed: the exact test (`closedB`, `formal/Cert`'s `mcB`) passes it. -/
theorem phantomAvoids : ElabRefines (.elab Gen.phantom tickDeps) "avoids" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- The sub-action condition does not hold of `avoids`: the exact test is what passes it. -/
example : checkElabRefine (.elab Gen.phantom tickDeps) "avoids" 0
    (fun M _ _ => !(SearchK.search M 100).all fun s =>
      M.view.subB (succs M M.next s) (M.fairness.map fun a => succs M a.act s) s) = true := by
  decide +kernel

/-- Negative test, a wrong mapping: `as_racy` for `as_abstract`. `checkElabRefine` runs the
check on what `elabRefine` gives, here with the two mappings exchanged. -/
example : checkElabRefine (.elab Gen.incrementLocked incrementDeps) "two_threads" 0
    (fun M A _ => match elabRefine Gen.incrementLocked incrementDeps "two_threads" 1 with
      | .ok r => !verifyRefineK M A r.map 100
      | .error _ => false) = true := by decide +kernel

/-- Negative test, a spec the model does not refine: `peterson` against `lock::main` with
`next` weakly fair. `peterson` declares no fairness, so it may stop. -/
example : checkElabRefine (.elab Gen.peterson [("lock", Gen.lock)]) "two_procs" 0
    (fun M A f => !verifyRefineK M { A with fairness := [⟨false, A.next⟩] } f 100) = true := by
  decide +kernel

/-- Negative test: a refinement the model does not declare is not verified. -/
example : checkElabRefine (.elab Gen.peterson [("lock", Gen.lock)]) "two_procs" 1
    (verifyRefineK · · · 100) = false := by decide +kernel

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
