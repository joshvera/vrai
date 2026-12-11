import Pipeline.Proofs.ElabRefineNative

/-!
# Compiled liveness violations of `.spock` files

As `Proofs/ElabLasso`, by `native_decide`: each theorem trusts the Lean compiler and carries
the one axiom `native_decide` adds for it. These are the fairness mutants that
`Proofs/ElabRefineNative` shows rejected, now refuted: what `elabRefine` gives for a corpus
refinement that holds, with one part of the fairness changed in the statement.
-/

namespace Pipeline.Proofs.ElabLasso

open Pipeline.Surface Pipeline.Proofs.ElabRefine

/-- A refuted mutant of refinement `k`: `mutant` of what `elabRefine` gives does not refine. -/
theorem notRefinesN {fe : Frontend} {name : String} {k : Nat}
    (mutant : Model → Model → Model × Model)
    (h : checkElabRefine fe name k
      (fun M A f => refuteRefineN (mutant M A).1 (mutant M A).2 f) = true) :
    OfElabRefine fe name k (fun M A f => ¬ Refines (mutant M A).1 (mutant M A).2 f) :=
  checkElabRefine_sound (fun _ _ _ => refuteRefineN_sound) h

/-- **`ewd840.spock`, `ring_of_3`, without its `weakly_fair(State::system)`, does not refine
`sync_termination_detection::main`** (302 states; with it, `ewd840Sync`): the model may stop
before the spec's `detect_termination`, which is weakly fair. -/
theorem ewd840Unfair_notRefines : OfElabRefine (.elab Gen.ewd840 [("sync_termination_detection", Gen.syncTerminationDetection)]) "ring_of_3" 0
    (fun M A f => ¬ Refines { M with fairness := [] } A f) :=
  notRefinesN (fun M A => ({ M with fairness := [] }, A)) (by native_decide)

/-- **`pcr_product.spock`, `five`, without the last of its four fairness conditions
(`extend`), does not refine `pcr_stages::main`** (305 states; with it, `pcrProductStages`). -/
theorem pcrProductDropped_notRefines : OfElabRefine (.elab Gen.pcrProduct pcrDeps) "five" 0
    (fun M A f => ¬ Refines { M with fairness := M.fairness.dropLast } A f) :=
  notRefinesN (fun M A => ({ M with fairness := M.fairness.dropLast }, A)) (by native_decide)

/-- **Strong fairness is needed on a corpus model**: `write_through_cache.spock`, `live`, with
its two strongly fair actions made weakly fair, does not refine `internal_memory`'s spec. The
cycle is fair only because those actions are disabled somewhere on it. -/
theorem writeThroughCacheWeak_notRefines : OfElabRefine (.elab Gen.writeThroughCache memoryDeps) "live" 0
    (fun M A f =>
      ¬ Refines { M with fairness := M.fairness.map fun a => { a with strong := false } } A f) :=
  notRefinesN
    (fun M A => ({ M with fairness := M.fairness.map fun a => { a with strong := false } }, A))
    (by native_decide)

/-- **`write_through_cache.spock`, `live`, without `weakly_fair(State::serve_mem_q)`, does
not refine.** -/
theorem writeThroughCacheDropped_notRefines :
    OfElabRefine (.elab Gen.writeThroughCache memoryDeps) "live" 0
      (fun M A f => ¬ Refines { M with fairness := M.fairness.dropLast } A f) :=
  notRefinesN (fun M A => ({ M with fairness := M.fairness.dropLast }, A)) (by native_decide)

/-- **A spec the model does not refine**: `paxos.spock`, `three_acceptors`, against
`voting::main` with `next` weakly fair. `paxos` declares no fairness, so it may stop. -/
theorem paxosSpecStronger_notRefines : OfElabRefine (.elab Gen.paxos [("voting", Gen.voting)])
    "three_acceptors" 0
    (fun M A f => ¬ Refines M { A with fairness := [⟨false, A.next⟩] } f) :=
  notRefinesN (fun M A => (M, { A with fairness := [⟨false, A.next⟩] })) (by native_decide)

/-- Negative tests: no lasso is found against `ewd840Sync`, `pcrProductStages` and
`writeThroughCacheLive`. -/
example : checkElabRefine (.elab Gen.ewd840 [("sync_termination_detection", Gen.syncTerminationDetection)]) "ring_of_3" 0 refuteRefineN =
    false := by native_decide

example : checkElabRefine (.elab Gen.pcrProduct pcrDeps) "five" 0 refuteRefineN = false := by
  native_decide

example : checkElabRefine (.elab Gen.writeThroughCache memoryDeps) "live" 0 refuteRefineN = false := by
  native_decide

end Pipeline.Proofs.ElabLasso

#print axioms Pipeline.Proofs.ElabLasso.ewd840Unfair_notRefines
#print axioms Pipeline.Proofs.ElabLasso.pcrProductDropped_notRefines
#print axioms Pipeline.Proofs.ElabLasso.writeThroughCacheWeak_notRefines
#print axioms Pipeline.Proofs.ElabLasso.writeThroughCacheDropped_notRefines
#print axioms Pipeline.Proofs.ElabLasso.paxosSpecStronger_notRefines
