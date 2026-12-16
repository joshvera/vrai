import Pipeline.Surface.Tr.Preservation.StrictLet

/-! # Experimental #249, a shadowing block with ordered siblings -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface _root_.Surface.Check
open Mixed (save write)
open IntLet (inScope)

def withSiblings (ss : List SStmt) := choice [
  .mk (.block (.mk ss useX ⟨116,181⟩)) ⟨116,181⟩,
  result 185 1, result 200 2, result 215 1]

def letChoice := withSiblings (bindings true)

def siblings := (returned 215 ++ returned 200) ++ returned 185
def choiceWrites := siblings ++ letWrites true

namespace Recording

variable {s : Schema} {h : Header} {id : Nat} {st : St} {ps : TypeWrites}

private theorem choice_step {ss : List SStmt} {xs : LocalWrites} (d : Nat)
    (a : Slots s h id st (siblings ++ ps))
    (first : ∀ {t}, Slots s h id t ps →
      (stepBlockAt (d+29) (.mk ss useX ⟨116,181⟩) (.def_ id)).run t =
        .ok ((),write id (headerKey h) t ps xs)) :
    (stepAt (d+31) (withSiblings ss) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (siblings ++ ps) xs) := by
  let start := inScope [] st
  let key := headerKey h
  let mid := write id key start ps xs
  obtain ⟨left,right⟩ := a.pushScope.split
  have rest : Slots s h id mid siblings := by
    unfold mid
    rw [← Mixed.commute]
    exact right.afterNames xs
  obtain ⟨a1,more⟩ := rest.split
  obtain ⟨a2,a3⟩ := more.split
  have arm : (stepBranchAt (d+30)
      (.mk (.block (.mk ss useX ⟨116,181⟩)) ⟨116,181⟩) (.def_ id)).run start =
      .ok ((),mid) := by
    rw [stepBranchAt]
    exact first left
  have lit (t : St) (lo : Nat) (i : Int) (b : Slots s h id t (returned lo)) :
      (stepBranchAt (d+30) (result lo i) (.def_ id)).run t =
        .ok ((),save id (headerKey h) t (returned lo)) := by
    rw [stepBranchAt]
    exact result_step (d+21) lo i b
  have one := lit _ 185 1 a1
  have two := lit _ 200 2 a2
  have three := lit _ 215 1 a3
  have empty (t : St) : (bindersAt (d+30) [] false).run t = .ok (([],[]),t) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  have frame : save id (headerKey h) (save id (headerKey h)
      (save id (headerKey h) mid (returned 185)) (returned 200)) (returned 215) =
      inScope [] (write id key st (siblings ++ ps) xs) := by
    rw [← write_scope]
    simp only [siblings,mid,start,key,write,save,List.foldr_append]
  rw [stepAt]
  simp only [withSiblings,choice,Expr.k]
  rw [arm_scope]
  unfold start inScope at arm
  simp only [StateT.run_bind,empty,ok_bind,List.forIn_cons,List.forIn_nil,arm,
    one,two,three,StateT.run_pure,pure_bind,frame]
  unfold key
  generalize write id (headerKey h) st (siblings ++ ps) xs = t
  rfl

theorem sibling_block {ss : List SStmt} {xs : LocalWrites} (d : Nat)
    (a : Slots s h id st (siblings ++ ps))
    (first : ∀ {t}, Slots s h id t ps →
      (stepBlockAt (d+29) (.mk ss useX ⟨116,181⟩) (.def_ id)).run t =
        .ok ((),write id (headerKey h) t ps xs)) :
    (stepBlockAt (d+32) (.mk [] (withSiblings ss) ⟨112,233⟩) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (siblings ++ ps) xs) := by
  have step := choice_step d a.pushScope first
  rw [write_scope] at step
  unfold inScope at step
  rw [stepBlockAt,arm_scope,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind,step]
  generalize write id (headerKey h) st (siblings ++ ps) xs = t
  rfl

theorem choice_block (d : Nat) (a : Slots s h id st choiceWrites)
    (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+32) (.mk [] letChoice ⟨112,233⟩) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st choiceWrites letNames) := by
  exact sibling_block (ss := bindings true) (ps := letWrites true) d a
    (fun b => let_block true _ d b self)

end Recording

theorem sibling_form {ss ps id st}
    (hits : Mixed.Reads id (Capture.stepCx st) (siblings ++ ps))
    (dispatch : Dispatch st)
    (inner : Preservation.Body id "n" (Capture.stepCx st) Γ 14 996 ss useX) :
    Preservation.Body id "n" (Capture.stepCx st) Γ 16 1000 [] (withSiblings ss) := by
  apply Preservation.Body.any
  intro arm mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact .block _ _ inner
  all_goals
    refine .ret _ _ rfl (hits (_, .state) ?_) (.lit _ ?_)
    · simp [siblings,returned]
    · apply dispatch; unfold Syntax.Inside; decide

theorem let_choice_trace : Trace [] letChoice choiceWrites letNames := by
  constructor
  · constructor <;> simp [choiceWrites,siblings,letWrites,secondWrites,returned,sumWrites,
      flatWrites,Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  · constructor <;> simp [letNames,Syntax.Inside]
  · exact fun a => Recording.choice_block 99968 a rfl
  · intro id st hits dispatch names
    exact sibling_form (ps := letWrites true) hits dispatch
      (let_form true 10 980 (fun w mem => hits w (List.mem_append_right _ mem)) dispatch names)

theorem let_choice_accepted {req : InputFile} {src} (v : Valid (graphAt req [] letChoice) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req [] letChoice) src choiceWrites t :=
  let_choice_trace.accepted v

/-- The overflow precedes three successful siblings. Neither stopping at
the error nor forgetting it yields the observed raw result. -/
theorem let_choice_control :
    ∃ src t, Valid (graph [] letChoice) "demo" src ∧
      Corresponds (graph [] letChoice) src choiceWrites t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 2,.int 1,.int 2,.int 1],false) ∧
      t.model.M.evA (targetEnv 9223372036854775807) t.model.M.next =
        ([.int 1,.int 2,.int 1],true) ∧
      expansion (successors src (row "n" 9223372036854775807)) = none ∧
      ¬ Same "n" (successors src (row "n" 9223372036854775807))
        ([.int 1,.int 2,.int 1],false) := by
  have normal : observed (graph [] letChoice) 7 ([2,1,2,1].map (row "n"),false) := by
    rw [observed_iff]
    decide +kernel
  have err : observed (graph [] letChoice) 9223372036854775807 ([1,2,1].map (row "n"),true) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,good⟩ := normal
  obtain ⟨other,w,bad⟩ := err
  obtain rfl := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr w))
  obtain ⟨t,c⟩ := let_choice_accepted v
  refine ⟨src,t,v,c,c.outcome good,c.outcome bad,by rw [bad]; rfl,?_⟩
  rw [bad]
  simp [Same]

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
