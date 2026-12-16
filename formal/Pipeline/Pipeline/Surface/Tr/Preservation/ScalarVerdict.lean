import Pipeline.Surface.Tr.Preservation.ScalarReach

/-! # Experimental #249, named verdict for the scalar request

A witness only expands the origin. Proving safety requires every reachable
expansion to succeed, including the endpoint.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
open Export (state context)
open Pipeline (SafeC isTraceCB)
open Pipeline.Witness (clean replayNamedInvC)

namespace Family
variable {q : Int} {src : Source} {t : TFull} {p : SpockIR.Program} {req : InputFile} (h : Family p q src t req)
include h

theorem replay :
    clean t.model.M [.int q,.int 0] = true ∧ isTraceCB t.model.M [.int q,.int 0] = true ∧
    replayNamedInvC t.model.M [.int q,.int 0] 0 = decide (¬ q < 2) := by
  let m := t.model.M
  obtain ⟨_,_,_,_,_,first,allow,_⟩ := h.first.1
  unfold targetEnv at first
  have ok : clean m [.int q,.int 0] = true := by
    have a : m.assumes = [] := by unfold m; rw [h.link.scalar.exactModel]; rfl
    unfold clean
    rw [a,h.link.scalar.typedStart]
    simp [m,first]
  have trace : isTraceCB m [.int q,.int 0] = true := by
    unfold m
    simp only [isTraceCB,Bool.and_eq_true,Pipeline.memB_iff,Pipeline.initsC,
      Pipeline.succsC,first,h.link.scalar.typedStart,List.mem_filter,beq_iff_eq]
    exact ⟨⟨.head _,(h.link.scalar.all 0).2.1⟩,.head _,allow⟩
  refine ⟨ok,trace,?_⟩
  rw [replayNamedInvC,ok,trace,h.link.scalar.exactModel]
  change (match (Capture.target (step q)).ev (targetEnv q) Capture.safeTerm.e with
    | .ok (.bool false) => true | _ => false) = _
  have eval : (Capture.target (step q)).ev (targetEnv q) Capture.safeTerm.e =
      .ok (.bool (decide (q < 2))) := rfl
  rw [eval,decide_not]
  cases decide (q < 2) <;> rfl

/-- Extending the replay by one step forces expansion at q. Both
cleanliness and membership now require room for both increments. -/
theorem extended :
    clean t.model.M [.int q,.int q,.int 0] = decide (q ≤ SpockIR.i64max - 2) ∧
    isTraceCB t.model.M [.int q,.int q,.int 0] = decide (q ≤ SpockIR.i64max - 2) := by
  obtain ⟨_,_,_,_,_,first,_⟩ := h.first.1
  have a : t.model.M.assumes = [] := by rw [h.link.scalar.exactModel]; rfl
  rw [isTraceCB,h.replay.2.1,Bool.true_and]
  have keep : t.model.M.inModel (.int q) (.int q) = some true := by rw [h.link.scalar.exactModel]; rfl
  unfold targetEnv at first
  by_cases ok : q ≤ SpockIR.i64max - 2
  · have next := h.complete.2.1.mpr ok
    unfold targetEnv at next
    simp [clean,a,h.link.scalar.typedStart,first,ok,Pipeline.memB_iff,Pipeline.succsC,next,keep]
  · have next := (h.failed ok).2.2.1
    unfold targetEnv at next
    simp [clean,a,h.link.scalar.typedStart,first,ok,Pipeline.succsC,next,Pipeline.memB,Pipeline.memBy]

private theorem local_ok {n : Int} (small : n < 2)
    (edge : Export.AtState p q src t n (decide (n < 2))) :
    t.model.M.LocalC (.int n) := by
  obtain ⟨_,_,_,_,_,next,_,_⟩ := edge.1
  unfold targetEnv at next
  refine ⟨by rw [next],?_,?_,?_⟩
  · rw [h.link.scalar.exactModel]
    intro φ mem
    change φ ∈ [Capture.safeTerm.e] at mem
    obtain rfl := List.mem_singleton.mp mem
    change TypedTLA.EvalRes.ok (TypedTLA.Val.bool (decide (n < 2))) = _
    rw [decide_eq_true small]
  · intro _ empty
    rw [next] at empty
    contradiction
  · rw [h.link.scalar.exactModel]
    intro s _
    have keep : (Capture.target (step q)).inModel (.int n) s = some true := rfl
    simp only [Pipeline.Model.StepOk,keep]
    exact ⟨by decide,(fun nope => by cases nope),fun _ φ mem => by cases mem⟩

theorem safe : SafeC t.model.M ↔ q < 2 := by
  constructor
  · intro good
    apply Classical.byContradiction
    intro bad
    have named := h.replay.2.2.trans (decide_eq_true bad)
    exact (Pipeline.Witness.replayNamedInvC_sound named).2.2.2 good
  · intro small
    refine ⟨?_,fun s reach => ?_⟩
    · rw [h.link.scalar.exactModel]
      refine ⟨⟨(fun _ mem => by cases mem),rfl,.int 0,List.Mem.head _⟩,⟨.int 0,List.Mem.head _,rfl⟩,?_⟩
      intro s _
      have keep : (Capture.target (step q)).stateIn s = some true := rfl
      simp [Pipeline.Model.InitOk,keep]
    · rcases (h.typed s).mp reach with rfl | rfl
      · exact h.local_ok (n := 0) (by decide) h.first
      · exact h.local_ok small (h.last (by unfold SpockIR.i64max; omega))

theorem named :
    ((∀ r, sourceReach src r → predicate src.layout src.invariant r = some true) ↔ q < 2) ∧
    ((∀ s, typedReach t.model.M s → t.model.M.allOf (Pipeline.Model.env s) t.model.M.invs =
        some true) ↔ q < 2) ∧
    ((∀ s, (context p).Reach s → (context p).predicate 1 s = .ok true) ↔ q < 2) := by
  obtain ⟨_,_,_,sq,tq,_⟩ := h.link.scalar.all q
  have iq := (h.link.all q).2.1
  refine ⟨⟨fun all => ?_,fun small r reach => ?_⟩,⟨fun all => ?_,fun small s reach => ?_⟩,
    ⟨fun all => ?_,fun small s reach => ?_⟩⟩
  · exact of_decide_eq_true (Option.some.inj (sq.symm.trans (all _ ((h.source _).mpr (.inr rfl)))))
  · rcases (h.source r).mp reach with rfl | rfl
    · exact h.first.1.1
    · rw [sq,decide_eq_true small]
  · exact of_decide_eq_true (Option.some.inj (tq.symm.trans (all _ ((h.typed _).mpr (.inr rfl)))))
  · rcases (h.typed s).mp reach with rfl | rfl
    · exact h.first.1.2.1
    · exact tq.trans (by rw [decide_eq_true small])
  · exact of_decide_eq_true (Except.ok.inj (iq.symm.trans (all _ ((h.exported _).mpr (.inr rfl)))))
  · rcases (h.exported s).mp reach with rfl | rfl
    · exact h.first.2.1
    · rw [iq,decide_eq_true small]

end Family

/-- Both high endpoints refute safe by a clean edge. The destination
itself cannot serve as an origin for another replayed step. -/
theorem boundary (q : Int) (top : q = SpockIR.i64max ∨ q = SpockIR.i64max - 1) :
    ∃ src t, Family (Export.fixture q) q src t ∧ Failed (Export.fixture q) q src t ∧
      replayNamedInvC t.model.M [.int q,.int 0] 0 = true ∧
      clean t.model.M [.int q,.int q,.int 0] = false ∧
      isTraceCB t.model.M [.int q,.int q,.int 0] = false := by
  have fit : i64 q = true := by rcases top with rfl | rfl <;> decide
  have short : ¬ q ≤ SpockIR.i64max - 2 := by omega
  have bad : ¬ q < 2 := by unfold SpockIR.i64max at short; omega
  obtain ⟨src,t,h⟩ := (supported q).mpr fit
  exact ⟨src,t,h,h.failed short,h.replay.2.2.trans (decide_eq_true bad),
    h.extended.1.trans (decide_eq_false short),h.extended.2.trans (decide_eq_false short)⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
