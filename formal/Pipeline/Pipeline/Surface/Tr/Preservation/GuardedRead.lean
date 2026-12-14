import Pipeline.Surface.Tr.Preservation.ChoiceInput

/-!
# Experimental #249, require followed by a local return

The condition records both types and resolutions. The return uses the
scope after those writes. At evaluation time only a true condition
reaches the return, as in the existing Body.require rule.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail
open Mixed (write)
open IntLet (inScope)

variable {s : Schema} {e l r : SExpr} {w : Writes} {lo pos n : Nat} {sp : Span}

theorem Input.condition (a : Input s (guardedRead lo pos e)) :
    ∃ t, expr s true 14 [("x",.int),("self",.state)] false (some .bool) e = some t ∧
      t.size.depth ≤ 8 := by
  unfold guardedRead at a
  obtain ⟨_,run,size⟩ := a.block
  simp only [Fragment.block,List.forIn_cons,List.forIn_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,⟨_,⟨_,_,t,test,_,_,rfl⟩,rest⟩,out,_,rfl⟩ := run
  cases rest
  have inner := child_depth (x := t.size) (.head [])
  have outer := child_depth (x := node [t.size]) (.tail out.size (.head []))
  refine ⟨t,test,?_⟩
  change (node [out.size,node [t.size]]).depth ≤ 10 at size
  omega

/-- The shared comparison rule needs only the depth left after the
statement node in a depth-14 loop. The immediate return still gives
the tighter bound of eight in condition_lt. -/
theorem checked_lt {t} (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨89,233⟩ (.mk (.binary .lt l r) sp))
    (run : expr s true 14 [("x",.int),("self",.state)] false (some .bool)
      (.mk (.binary .lt l r) sp) = some t) (size : t.size.depth ≤ 12) :
    n ≤ t.size.depth ∧ LocalTail.Bound "x" w ∧
    ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → NumericSites cx → Mixed.Names cx w.names →
      ∃ term, Guard id cx "n" Δ 14 992 (.mk (.binary .lt l r) sp) term := by
  rw [expr] at run
  simp only [show (_root_.Surface.BinaryOp.lt == .eq) = false from rfl,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
  change binary .lt i.ty j.ty = some _ at ok
  have ti : i.ty = .int := by
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
    cases eq : i.ty <;> rw [eq] at ret <;> first | rfl | contradiction
  have tj := (agree ok).mp ti
  change (node [i.size,j.size]).depth ≤ 12 at size
  have il := child_depth (x := i.size) (.head [j.size])
  have jr := child_depth (x := j.size) (.tail i.size (.head []))
  cases test with
  | compare _ _ left right =>
    have a := operand_depth left hi
    have b := operand_depth right hj
    obtain ⟨ll,lr⟩ := Mixed.operands loc
    obtain ⟨bl,nl⟩ := operand_number (d := 13) (k := 989) left ll hi ti
      Aligned.start.integers (by omega) (by omega)
    obtain ⟨br,nr⟩ := operand_number (d := 13) (k := 989) right lr hj tj
      Aligned.start.integers (by omega) (by omega)
    refine ⟨by change _ ≤ (node [i.size,j.size]).depth; omega,?_,?_⟩
    · intro p mem
      have hit := ((visit_names _ _ _ _ p).mp mem).elim (bl p) (br p)
      simp only [List.lookup_cons] at hit
      split at hit <;> first | contradiction | exact eq_of_beq (by assumption)
    · intro id cx Δ vis disp names
      obtain ⟨_,lhs⟩ := nl (id := id) vis disp fun p h => names p ((visit_names _ _ _ _ p).mpr (.inl h))
      obtain ⟨_,rhs⟩ := nr (id := id) vis disp fun p h => names p ((visit_names _ _ _ _ p).mpr (.inr h))
      exact ⟨_,.lt sp lhs rhs (disp _ (Mixed.within ll)) (disp _ (Mixed.within lr))⟩

theorem condition_lt (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨89,233⟩ (.mk (.binary .lt l r) sp))
    (input : Input s (guardedRead lo pos (.mk (.binary .lt l r) sp))) :
    n ≤ 8 ∧ LocalTail.Bound "x" w ∧
    ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → NumericSites cx → Mixed.Names cx w.names →
      ∃ term, Guard id cx "n" Δ 14 992 (.mk (.binary .lt l r) sp) term := by
  obtain ⟨t,run,size⟩ := input.condition
  obtain ⟨height,rest⟩ := checked_lt test loc run (by omega)
  exact ⟨Nat.le_trans height size,rest⟩

open _root_.Surface.Check in
/-- Check a guard without changing the current frame. Its resolution and
type writes are visible to the continuation in the same block. -/
theorem require_step {h id st frame ps} (d : Nat) (stmt : Span)
    (test : Test "x" e w n) (fuel : 6*n ≤ d+24) (bound : LocalTail.Bound "x" w)
    (a : Recording.Slots s h id st (ps ++ w.types)) (live : Nested.Available ["x"] frame st) :
    let mid := write id (headerKey h) st w.types w.names
    (stepStmtAt (d+28) (.require e stmt)).run (inScope frame st) = .ok ((),inScope frame mid) ∧
      Recording.Slots s h id mid ps ∧ Nested.Available ["x"] frame mid := by
  obtain ⟨before,after⟩ := a.split
  have run := test.run ⟨(before.withFrame frame).ready,fun p mem => by
    rw [bound p mem]
    exact live "x" (.head _)⟩ fuel
  refine ⟨?_,?_,?_⟩
  · rw [stepStmtAt]
    simp only [StateT.run_bind,run,Recording.write_scope]
    rfl
  · have next := after.afterNames w.names
    rw [Mixed.commute] at next
    exact next
  · intro x mem
    unfold write
    rw [(Mixed.frame _ _ _ _).2.2.2.2,(Mixed.local_frame _ _ _).2.2.1]
    exact live x mem

open _root_.Surface.Check in
theorem require_read {h id st} (d pos : Nat) (stmt outer : Span)
    (test : Test "x" e w n) (fuel : 6*n ≤ d+24) (bound : LocalTail.Bound "x" w)
    (a : Recording.Slots s h id st (returned pos ++ w.types)) (live : Nested.Available ["x"] [] st) :
    (stepBlockAt (d+29) (.mk [.require e stmt] (readX pos) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (returned pos ++ w.types) (xNames pos ++ w.names)) := by
  obtain ⟨req,next,see⟩ := require_step d stmt test fuel bound a live
  have tail := Recording.return_local (d+19) pos (by exact see "x" (.head _)) (next.withFrame [])
  rw [Recording.write_scope] at tail
  rw [Mixed.write_append,stepBlockAt,arm_scope]
  unfold inScope at req tail
  simp only [readX,List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_pure,
    req,Recording.ok_bind,pure_bind,tail]
  rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
