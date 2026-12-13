import Pipeline.Surface.Tr.Preservation.Sequence

/-! # Experimental #249, one action choice under a lexical binding -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface LocalTail

def readX (lo : Nat) := Witness.ret lo (lo+10) (Witness.ref "x" (lo+7))
def xNames (lo : Nat) : LocalWrites := [(⟨lo+7,lo+8⟩,"x")]

def branchX (ss : List SStmt) (e : SExpr) (p : Span) (lo : Nat) (sp : Span) : SExpr :=
  .mk (.any [] (.arms [.mk (.block (.mk ss e p)) p,readX lo])) sp

variable {s : Schema} {ss : List SStmt} {e : SExpr} {p sp : Span} {lo d k : Nat}

/-- The containing block, choice and block expression each contribute to
size depth. Only the two expressions consume independent evaluator fuel. -/
theorem branch_input {env l r sum binder stmt outer t}
    (run : block s true (expr s true (d+2)) env true (some .state)
      (.mk [.let_ (.mk (.path (Witness.path "x" binder)) ⟨binder,binder+1⟩) none
        (.mk (.binary .add l r) sum) stmt] (branchX ss e p lo sp) outer) = some t) :
    ∃ v, block s true (expr s true d) (("x",.int)::env) true (some .state)
      (.mk ss e p) = some v ∧ v.size.depth + 3 ≤ t.size.depth := by
  simp only [block,List.forIn_cons,List.forIn_nil,Option.mapM_none,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,⟨_,⟨_,name,_,rfl,a,init,_,_,rfl⟩,rest⟩,_,arms,rfl⟩ := run
  rw [show one (Witness.path "x" binder) = some "x" by simp [one,Witness.path,Witness.ident,short]; rfl] at name
  cases name
  cases rest
  rw [(sum_input (Or.inl rfl) (l := l) init).1] at arms
  unfold branchX at arms
  rw [expr] at arms
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at arms
  obtain ⟨_,_,sizes,branches,rfl⟩ := arms
  obtain ⟨_,first,small⟩ := sized_member branches _ (.head _)
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at first
  obtain ⟨_,inner,_,_,rfl⟩ := first
  rw [expr] at inner
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at inner
  obtain ⟨v,hit,rfl⟩ := inner
  have b := child_depth (x := v.size) (.head [])
  change (node [v.size]).depth < (node sizes).depth at small
  have c := child_depth (x := node sizes) (.head [node [leaf,a.size]])
  refine ⟨v,hit,?_⟩
  change v.size.depth + 3 ≤ (node [node sizes,node [leaf,a.size]]).depth
  omega

namespace Recording
open _root_.Surface.Check
open IntLet (inScope)
open Mixed (write)

variable {h : Header} {id : Nat} {st : St} {ps : TypeWrites} {xs : LocalWrites}

/-- Recurse with the caller's stack, then read through the restored choice
frame. The second return is checked after all writes of the first arm. -/
theorem branch_run
    (inner : ∀ {t}, Slots s h id t ps → Nested.Available ["x"] [] t →
      (stepBlockAt (d+29) (.mk ss e p) (.def_ id)).run t =
        .ok ((),write id (headerKey h) t ps xs))
    (a : Slots s h id st (returned lo ++ ps)) (live : Nested.Available ["x"] [] st) :
    (stepAt (d+31) (branchX ss e p lo sp) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (returned lo ++ ps) (xNames lo ++ xs)) := by
  let key := headerKey h
  let start := inScope [] st
  let mid := write id key start ps xs
  obtain ⟨before,after⟩ := a.pushScope.split
  have first : (stepBranchAt (d+30)
      (.mk (.block (.mk ss e p)) p) (.def_ id)).run start =
      .ok ((),mid) := by
    rw [stepBranchAt]
    exact inner before live.enter
  have later : Slots s h id mid (returned lo) := by
    unfold mid
    rw [← Mixed.commute]
    exact after.afterNames xs
  have see : (mid.body.scopes.findSome? fun sc => sc.lookup "x") = some (.int,.none) := by
    unfold mid write
    rw [(Mixed.frame _ _ _ _).2.2.2.2,(Mixed.local_frame _ _ _).2.2.1]
    exact live "x" (.head _)
  have second : (stepBranchAt (d+30) (readX lo) (.def_ id)).run mid =
      .ok ((),write id key mid (returned lo) (xNames lo)) := by
    rw [stepBranchAt]
    exact return_local (d+20) lo see later
  have empty : (bindersAt (d+30) [] false).run start = .ok (([],[]),start) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  have frame : write id key mid (returned lo) (xNames lo) =
      inScope [] (write id key st (returned lo ++ ps) (xNames lo ++ xs)) := by
    rw [← write_scope,Mixed.write_append]
  rw [stepAt]
  simp only [branchX,Expr.k]
  rw [arm_scope]
  unfold start inScope at first empty
  simp only [StateT.run_bind,empty,ok_bind,List.forIn_cons,List.forIn_nil,first,second,
    StateT.run_pure,pure_bind,frame]
  rfl

end Recording

/-- Translation of the sibling uses the incoming visible x. The nested
body is free to shadow that name without changing the sibling's scope. -/
theorem branch_form {cx Δ id ps xs}
    (visible : Visible [("x",.int)] cx Δ)
    (hits : Mixed.Reads id cx (returned lo ++ ps))
    (names : Mixed.Names cx (xNames lo ++ xs))
    (inner : Mixed.Reads id cx ps → Mixed.Names cx xs →
      Preservation.Body id "n" cx Δ (d+1) (k+6) ss e) :
    Preservation.Body id "n" cx Δ (d+3) (k+10) [] (branchX ss e p lo sp) := by
  obtain ⟨later,left⟩ := List.forall_mem_append.mp hits
  obtain ⟨outer,uses⟩ := List.forall_mem_append.mp names
  obtain ⟨bound,typed⟩ := visible "x" rfl
  apply Preservation.Body.any
  intro arm mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact .block _ _ (inner left uses)
  · refine .ret _ _ rfl (later _ (.head _))
      (.read (Witness.ident "x" (lo+7)) ?_ bound typed)
    exact outer _ (.head _)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
