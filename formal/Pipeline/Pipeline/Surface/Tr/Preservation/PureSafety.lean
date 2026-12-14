import Pipeline.Surface.Tr.Preservation.PureGuard

/-! # Experimental #249, a safe pure shadow and its one-literal neighbor

At 1 the inner x is one larger than the outer x. The enabled middle
arm must return the outer value. The trace uses actual admitted edges,
including the self-loop, without relying on reflexive reachability.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open TypedTLA (Val)
open ScalarDemo (sourceReach typedReach admitted)
open Pipeline (SafeC isTraceCB)
open Pipeline.Witness (clean replayNamedInvC)

variable {src : Source} {t : TFull}

/-- The two exhibited edges end at 1 and then k. Both traversed
origins expand completely and the named check reads the endpoint. -/
structure RestoredPath (src : Source) (t : TFull) (k : Int) : Prop where
  first : admitted src (successors src (row "n" 0)) (row "n" 1)
  second : admitted src (successors src (row "n" 1)) (row "n" k)
  reached : sourceReach src (row "n" k)
  typed : typedReach t.model.M (.int k)
  path : isTraceCB t.model.M [.int k,.int 1,.int 0] = true
  complete : clean t.model.M [.int k,.int 1,.int 0] = true
  named : replayNamedInvC t.model.M [.int k,.int 1,.int 0] 0 = decide (¬ k < 2)

theorem BoundAgreement.two_steps {e es w j k}
    (a : BoundAgreement e es w src t)
    (v : Valid (graph [bindAt e] (ChoiceList.choiceOf es)) "demo" src)
    (zero : successors src (row "n" 0) = ([1,j,j].map (row "n"),false))
    (one : successors src (row "n" 1) = ([1,k,k].map (row "n"),false)) :
    RestoredPath src t k := by
  obtain ⟨reset,_,_,preds⟩ := ScalarDemo.fixed (ss := [bindAt e]) (e := ChoiceList.choiceOf es) v
  have start : sourceReach src (row "n" 0) := by
    apply TypedTLA.Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
  have first : admitted src (successors src (row "n" 0)) (row "n" 1) := by
    rw [zero]
    exact ⟨⟨_,rfl,.head _⟩,(preds 1).1⟩
  have second : admitted src (successors src (row "n" 1)) (row "n" k) := by
    rw [one]
    exact ⟨⟨_,rfl,.tail _ (.head _)⟩,(preds k).1⟩
  have reached : sourceReach src (row "n" k) := .step (.step start (.inl first)) (.inl second)
  obtain ⟨n,eq,typed⟩ := a.paths.forward _ reached
  have same : n = k := by simpa [row,eq_comm] using eq
  subst n
  obtain ⟨next,model⟩ := a.exactModel
  have atZero := a.accepted.outcome zero
  have atOne := a.accepted.outcome one
  unfold targetEnv at atZero atOne
  have path : isTraceCB t.model.M [.int k,.int 1,.int 0] = true := by
    rw [isTraceCB,isTraceCB,Pipeline.succsC,Pipeline.succsC,atZero,atOne,model,Bool.and_eq_true]
    exact ⟨rfl,Pipeline.memB_iff.mpr (List.mem_filter.mpr ⟨.tail _ (.head _),rfl⟩)⟩
  have done : clean t.model.M [.int k,.int 1,.int 0] = true := by
    simp only [clean,List.tail_cons,List.all_cons,atZero,atOne]
    rw [model]
    rfl
  refine ⟨first,second,reached,typed,path,done,?_⟩
  rw [replayNamedInvC,done,path,model]
  change (match TypedTLA.EvalRes.ok (Val.bool (decide (k < 2))) with
    | .ok (.bool false) => true
    | _ => false) = _
  simp only [decide_not]
  cases decide (k < 2) <;> rfl

private theorem get {g n out} (v : Valid g "demo" src) (obs : observed g n out) :
    successors src (row "n" n) = out := by
  obtain ⟨other,u,r⟩ := obs
  obtain rfl := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr u))
  exact r

private theorem closed (reset : initial src = ([row "n" 0],false))
    (zero : successors src (row "n" 0) = ([1,0,0].map (row "n"),false))
    (one : successors src (row "n" 1) = ([1,1,1].map (row "n"),false)) :
    ∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1 := by
  intro r h
  induction h with
  | init h =>
    obtain ⟨⟨_,done,mem⟩,_⟩ := h
    rw [reset] at done
    cases done
    exact .inl (List.mem_singleton.mp mem)
  | step _ edge ih =>
    rcases edge with h | rfl
    · obtain ⟨⟨_,done,mem⟩,_⟩ := h
      rcases ih with rfl | rfl
      · rw [zero] at done
        cases done
        simpa [or_comm] using mem
      · rw [one] at done
        cases done
        right
        simpa using mem
    · exact ih

/-- The reachable cover closes. The intermediate addition can still
fail at MAX, so reflection must use completeness on reachable states. -/
theorem safe_pure :
    ∃ src t, Valid (adjustedModel (-1) 1 4) "demo" src ∧
      BoundAgreement (adjusted (-1)) (pureArms 1 4) pureWrites src t ∧
      RestoredPath src t 1 ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      (∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int 2) ∧ SourceSafe src ∧ SafeC t.model.M := by
  have z : observed (adjustedModel (-1) 1 4) 0 ([1,0,0].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,zero⟩ := z
  have one := get (n := 1) (out := ([1,1,1].map (row "n"),false)) v (by
    rw [observed_iff]; decide +kernel)
  have limit := get (n := SpockIR.i64max) (out := ([],true)) v (by
    rw [observed_iff]; decide +kernel)
  obtain ⟨t,a⟩ := adjusted_accepted v
  obtain ⟨reset,_,_,preds⟩ := ScalarDemo.fixed (ss := [bindAt (adjusted (-1))])
    (e := ChoiceList.choiceOf (pureArms 1 4)) v
  have cover := closed reset zero one
  have safe : SourceSafe src := by
    intro r h
    rcases cover r h with rfl | rfl
    · rw [zero]
      exact ⟨(preds 0).2,_,rfl,by simp⟩
    · rw [one]
      exact ⟨(preds 1).2,_,rfl,by simp⟩
  have exclude : ¬ typedReach t.model.M (.int 2) := by
    intro h
    obtain ⟨n,eq,reach⟩ := a.paths.reflect (fun r hr => by
      obtain ⟨_,done,_⟩ := (safe r hr).2
      exact ⟨_,done⟩) _ h
    cases eq
    have bad := cover _ reach
    simp [row] at bad
  refine ⟨src,t,v,a,a.two_steps v zero one,a.ordered.snapshot ?_,a.ordered.snapshot ?_,
    cover,by rw [limit]; rfl,exclude,safe,a.safety.mp safe⟩
  all_goals
    have f := (Witness.select_methods (i := implementation [bindAt (adjusted (-1))]
        (ChoiceList.choiceOf (pureArms 1 4))) v).fields
    generalize src.layout = s at f ⊢
    obtain ⟨_,_,fs⟩ := s
    change fs = _ at f
    subst fs
  · exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[0],rfl,rfl,rfl⟩ (.cons ⟨[0],rfl,rfl,rfl⟩ .nil))
  · exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[1],rfl,rfl,rfl⟩ .nil))

/-- Changing just the final outer addend from -1 to 0 gives a clean
two-edge violation. Even the endpoint has a complete nonempty expansion. -/
theorem unsafe_pure :
    ∃ src t, Valid (adjustedModel 0 1 4) "demo" src ∧
      BoundAgreement (adjusted 0) (pureArms 1 4) pureWrites src t ∧
      RestoredPath src t 2 ∧ predicate src.layout src.invariant (row "n" 2) = some false ∧
      expansion (successors src (row "n" 2)) = some ([1,3].map (row "n")) ∧
      ¬ SourceSafe src ∧ ¬ SafeC t.model.M := by
  have z : observed (adjustedModel 0 1 4) 0 ([1,1,1].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,zero⟩ := z
  have one := get (n := 1) (out := ([1,2,2].map (row "n"),false)) v (by
    rw [observed_iff]; decide +kernel)
  have two := get (n := 2) (out := ([1,3].map (row "n"),false)) v (by
    rw [observed_iff]; decide +kernel)
  obtain ⟨t,a⟩ := adjusted_accepted v
  have path := a.two_steps v zero one
  obtain ⟨_,_,_,preds⟩ := ScalarDemo.fixed (ss := [bindAt (adjusted 0)])
    (e := ChoiceList.choiceOf (pureArms 1 4)) v
  have bad : predicate src.layout src.invariant (row "n" 2) = some false := (preds 2).2
  have unsafeSrc : ¬ SourceSafe src := by
    intro ok
    have good := (ok _ path.reached).1
    rw [bad] at good
    contradiction
  exact ⟨src,t,v,a,path,bad,by rw [two]; rfl,unsafeSrc,fun ok => unsafeSrc (a.safety.mpr ok)⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
