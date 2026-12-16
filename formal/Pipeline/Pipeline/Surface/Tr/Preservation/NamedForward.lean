import Pipeline.Surface.Tr.Preservation.ScalarReach

/-! # Experimental #249, replay an admitted source execution

Source labels are the actual destination records in chronological order.
Their integer shape follows from raw agreement. Only traversed origins
must expand without error, even when the final invariant is false.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open ScalarDemo (admitted)
open TypedTLA (Val)
open Pipeline (isTraceCB)
open Pipeline.Witness (clean replayNamedInvC)

/-- Label every admitted edge with its destination, including self-edges. -/
def sourceHop (src : Source) (r dst r' : Record) : Prop :=
  admitted src (successors src r) r' ∧ dst = r'

variable {src : Source} {m : Pipeline.Model}

/-- Extend a newest-first typed prefix by the remaining source steps. -/
private theorem forward_path
    (agree : ∀ n, Same "n" (successors src (row "n" n)) (m.evA (targetEnv n) m.next))
    (keep : ∀ n k, m.inModel (.int n) (.int k) = some true)
    {start rows last} (path : Composed.Prog.Steps (sourceHop src) start rows last)
    {n : Int} (here : start = row "n" n) {past : List Val}
    (ok : clean m (.int n :: past) = true) (valid : isTraceCB m (.int n :: past) = true) :
    ∃ ns : List Int, ∃ k, rows = ns.map (row "n") ∧ last = row "n" k ∧
      let tr := (ns.map Val.int).reverse ++ .int n :: past
      tr.head? = some (.int k) ∧ clean m tr = true ∧ isTraceCB m tr = true := by
  induction path generalizing n past with
  | refl => exact ⟨[], n, rfl, here, rfl, ok, valid⟩
  | @step r dst last label rows edge _ ih =>
    subst r
    obtain ⟨⟨⟨xs, expanded, mem⟩, _⟩, rfl⟩ := edge
    obtain ⟨candidates, raw, typed, err⟩ := agree n
    -- A surviving raw candidate alone cannot establish the error bit.
    unfold expansion at expanded
    split at expanded
    · contradiction
    next noError =>
      have good : (m.evA (targetEnv n) m.next).2 = false := by
        rw [← err]
        exact Bool.eq_false_iff.mpr noError
      rw [← Option.some.inj expanded, raw, List.mem_map] at mem
      obtain ⟨j, inside, rfl⟩ := mem
      have next : isTraceCB m (.int j :: .int n :: past) = true := by
        rw [isTraceCB, valid, Bool.true_and, Pipeline.memB_iff, Pipeline.succsC, List.mem_filter]
        refine ⟨?_, beq_iff_eq.mpr (keep n j)⟩
        unfold targetEnv at typed
        rw [typed]
        exact List.mem_map_of_mem inside
      have cleanNext : clean m (.int j :: .int n :: past) = true := by
        unfold targetEnv at good
        simpa [clean, good] using ok
      obtain ⟨ns, k, labels, final, checks⟩ := ih rfl cleanNext next
      refine ⟨j :: ns, k, by rw [List.map_cons, labels], final, ?_⟩
      simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using checks

/-- On every admitted path from reset the translated trace is clean and
valid. Named replay succeeds exactly at index zero when the source endpoint
fails safe. No source or typed expansion at the endpoint is required. -/
theorem Trace.forward_named {ss e ps xs} (trace : Trace ss e ps xs)
    (v : Valid (graph ss e) "demo" src) :
    ∃ t, Corresponds (graph ss e) src ps t ∧ t.invNames = ["safe"] ∧
      src.invariant.path = ["S", "safe"] ∧ admitted src (initial src) (row "n" 0) ∧
      ∀ {rows r}, Composed.Prog.Steps (sourceHop src) (row "n" 0) rows r →
        ∃ ns : List Int, rows = ns.map (row "n") ∧
          let tr := ((0 :: ns).map Val.int).reverse
          clean t.model.M tr = true ∧ isTraceCB t.model.M tr = true ∧
          ∀ i, replayNamedInvC t.model.M tr i = true ↔
            i = 0 ∧ predicate src.layout src.invariant r = some false := by
  obtain ⟨t, next, c, names, model⟩ := trace.replay_model v
  obtain ⟨reset, _, safe, preds⟩ := ScalarDemo.fixed (ss := ss) (e := e) v
  refine ⟨t, c, names, safe, ?_, ?_⟩
  · rw [reset]
    exact ⟨⟨_, rfl, .head _⟩, (preds 0).1⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, agree⟩ := c
  rw [model] at agree ⊢
  intro rows r path
  obtain ⟨ns, k, labels, rfl, head, ok, valid⟩ :=
    forward_path agree (fun _ _ => rfl) path rfl (past := []) rfl rfl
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

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
