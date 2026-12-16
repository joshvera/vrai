import Pipeline.Surface.Tr.Preservation.NamedForward
import Pipeline.Surface.Tr.Preservation.NamedReflection

/-! # Experimental #249, exact named replay for the Trace family -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open ScalarDemo (admitted)
open TypedTLA (Val)
open Pipeline.Witness (replayNamedInvC replayNamedInvC_sound)

variable {src : Source}

/-- Relabel the same chronological edges by their destination records.
Even a repeated value contributes one admitted step. -/
private theorem source_hops {start ls last}
    (path : Composed.Prog.Steps (sourceLine src) start ls last) :
    ∃ ns : List Int, ls = ns.map Val.int ∧
      Composed.Prog.Steps (sourceHop src) start (ns.map (row "n")) last := by
  induction path with
  | refl => exact ⟨[], rfl, .refl _⟩
  | step edge _ ih =>
    obtain ⟨ok, n, rfl, rfl⟩ := edge
    obtain ⟨ns, rfl, rest⟩ := ih
    exact ⟨n :: ns, rfl, .step ⟨ok, rfl⟩ rest⟩

variable {ss : List SStmt} {e : SExpr} {ps : TypeWrites} {xs : LocalWrites}
variable {req : InputFile} (trace : Trace ss e ps xs) (v : Valid (graphAt req ss e) req.key src)
include trace v

/-- Instantiate both directions with the same accepted model and reset. -/
private theorem Trace.named_replay :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ t.invNames = ["safe"] ∧
      src.invariant.path = ["S", "safe"] ∧ admitted src (initial src) (row "n" 0) ∧
      ForwardNamed src t.model.M 0 ∧
      ∀ tr i, replayNamedInvC t.model.M tr i = true → NamedFailure src 0 tr i := by
  obtain ⟨t, next, c, names, model⟩ := trace.replay_model v
  obtain ⟨reset, _, safe, preds⟩ := ScalarDemo.fixed (ss := ss) (e := e) v
  have init : admitted src (initial src) (row "n" 0) := by
    rw [reset]
    exact ⟨⟨_, rfl, .head _⟩, (preds 0).1⟩
  refine ⟨t, c, names, safe, init, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, agree⟩ := c
  rw [model] at agree ⊢
  constructor
  · intro rows r path
    obtain ⟨ns, k, labels, rfl, head, ok, valid⟩ :=
      sourceHop.forward_path agree (fun _ _ => rfl) path (n := 0) rfl (past := []) rfl rfl
    refine ⟨ns, labels, ?_⟩
    rw [List.map_cons, List.reverse_cons]
    refine ⟨ok, valid, ?_⟩
    intro i
    have inv : (Capture.target next).invs = [Capture.safeTerm.e] := rfl
    rw [replayNamedInvC, ok, valid, head, inv, (preds k).2]
    cases i with
    | succ j => simp
    | zero =>
      change (match TypedTLA.EvalRes.ok (Val.bool (decide (k < 2))) with
        | .ok (.bool false) => true | _ => false) = true ↔ _
      cases decide (k < 2) <;> simp
  intro tr i hit
  obtain ⟨clean, path, ⟨s, φ, head, inv, failed⟩, _⟩ := replayNamedInvC_sound hit
  change [Capture.safeTerm.e][i]? = some φ at inv
  cases i with
  | succ j => simp at inv
  | zero =>
    have eq : Capture.safeTerm.e = φ := Option.some.inj inv
    subst φ
    simp only [Pipeline.Witness.clean, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at clean
    obtain ⟨ls, n, rev, last, extend⟩ :=
      sourceLine.reflect_path (start := 0) rfl agree (fun n => (preds n).1) path clean.2
    obtain rfl := Option.some.inj (head.symm.trans last)
    change TypedTLA.EvalRes.ok (Val.bool (decide (n < 2))) = .ok (.bool false) at failed
    have bad : decide (n < 2) = false := by simpa using failed
    exact ⟨rfl, ls, row "n" n, rev, init, by simpa using extend (.refl _),
      (preds n).2.trans (congrArg some bad)⟩

/-- Every admitted path yields a clean trace, including a failing endpoint. -/
theorem Trace.forward_named :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ t.invNames = ["safe"] ∧
      src.invariant.path = ["S", "safe"] ∧ admitted src (initial src) (row "n" 0) ∧
      ForwardNamed src t.model.M 0 := by
  obtain ⟨t, c, names, safe, init, forward, _⟩ := trace.named_replay v
  exact ⟨t, c, names, safe, init, forward⟩

/-- Every successful named replay reflects an admitted source violation. -/
theorem Trace.reflect_named :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ t.invNames = ["safe"] ∧
      src.invariant.path = ["S", "safe"] ∧
      ∀ tr i, replayNamedInvC t.model.M tr i = true → NamedFailure src 0 tr i := by
  obtain ⟨t, c, names, safe, _, _, reflect⟩ := trace.named_replay v
  exact ⟨t, c, names, safe, reflect⟩

/-- One accepted model for every supplied trace and invariant index.
The reversed trace records reset and precisely the destinations of an
admitted execution. Only traversed origins need a complete expansion. -/
theorem Trace.named_iff :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ t.invNames = ["safe"] ∧
      src.invariant.path = ["S", "safe"] ∧
      ∀ tr i, replayNamedInvC t.model.M tr i = true ↔ NamedFailure src 0 tr i := by
  obtain ⟨t, c, names, safe, _, forward, reflect⟩ := trace.named_replay v
  refine ⟨t, c, names, safe, fun tr i => ⟨reflect tr i, ?_⟩⟩
  rintro ⟨index, ls, r, rev, _, path, bad⟩
  obtain ⟨ns, rfl, hops⟩ := source_hops path
  obtain ⟨ms, rows, _, _, named⟩ := forward hops
  obtain rfl := (List.map_inj_right (f := row "n") (by simp [row])).mp rows
  rw [← List.reverse_reverse tr, rev]
  exact (named i).mpr ⟨index, bad⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
