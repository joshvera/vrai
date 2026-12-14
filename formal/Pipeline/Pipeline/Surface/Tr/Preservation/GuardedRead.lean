import Pipeline.Surface.Tr.Preservation.ChoiceInput

/-!
# Experimental #249, require followed by a local return

The condition records both types and resolutions. The return uses the
scope after those writes. At evaluation time only a true condition
reaches the return, as in the existing Body.require rule.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface

/-- Split at the visit boundary. The continuation sees both kinds
of writes, with the original frame still available. No constraint on
the names the continuation will introduce is needed. -/
theorem Recording.Slots.advance {s h id st ps ns frame} (u : LocalTail.Writes)
    (a : Recording.Slots s h id st (ps ++ u.types)) (live : Nested.Available ns frame st) :
    let mid := Mixed.write id (headerKey h) st u.types u.names
    Recording.Slots s h id st u.types ∧ Recording.Slots s h id mid ps ∧
      Nested.Available ns frame mid := by
  obtain ⟨before,after⟩ := a.split
  have next := after.afterNames u.names
  rw [Mixed.commute] at next
  refine ⟨before,next,?_⟩
  intro x mem
  unfold Mixed.write
  rw [(Mixed.frame _ _ _ _).2.2.2.2,(Mixed.local_frame _ _ _).2.2.1]
  exact live x mem

end Pipeline.Surface.Tr.Fragment.Preservation.Cases

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail
open Mixed (write)
open IntLet (inScope)

variable {s : Schema} {e l r : SExpr} {w : Writes} {lo pos n : Nat} {sp : Span}

theorem InputAt.condition {j d} (a : InputAt s j (d+1) (guardedRead lo pos e)) :
    ∃ t, expr s true d [("x",.int),("self",.state)] false (some .bool) e = some t ∧
      t.size.depth + j ≤ 8 := by
  unfold guardedRead at a
  obtain ⟨_,run,size⟩ := a.block
  simp only [Fragment.block,List.forIn_cons,List.forIn_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,⟨_,⟨_,_,t,test,_,_,rfl⟩,rest⟩,out,_,rfl⟩ := run
  cases rest
  have inner := child_depth (x := t.size) (.head [])
  have outer := child_depth (x := node [t.size]) (.tail out.size (.head []))
  refine ⟨t,test,?_⟩
  change (node [out.size,node [t.size]]).depth + j ≤ 10 at size
  omega

theorem Input.condition (a : Input s (guardedRead lo pos e)) :
    ∃ t, expr s true 14 [("x",.int),("self",.state)] false (some .bool) e = some t ∧
      t.size.depth ≤ 8 := by
  exact InputAt.condition (j := 0) a

/-- For less-than the name index of Test is unused. Each operand
resolves in the aligned scope, including names other than x. Depth
twelve leaves at most eleven levels per operand, costing 33 fuel. -/
theorem aligned_lt_at {t env sc k d} (ctx : Aligned env sc) (fuel : 33 ≤ k)
    (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨89,233⟩ (.mk (.binary .lt l r) sp))
    (run : expr s true d env false (some .bool)
      (.mk (.binary .lt l r) sp) = some t) (size : t.size.depth + 2 ≤ d) (cap : d ≤ 14) :
    n ≤ t.size.depth ∧ (∀ u ∈ w.names, sc.lookup u.2 = some .int) ∧
    ∀ {id cx Δ}, Visible sc cx Δ → NumericSites cx → Mixed.Names cx w.names →
      ∃ term, Guard id cx "n" Δ d (k+3) (.mk (.binary .lt l r) sp) term := by
  obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  rw [expr] at run
  simp only [show (_root_.Surface.BinaryOp.lt == .eq) = false from rfl,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
  change binary .lt i.ty j.ty = some _ at ok
  have ti : i.ty = .int := by
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
    cases eq : i.ty <;> rw [eq] at ret <;> first | rfl | contradiction
  have tj := (agree ok).mp ti
  change (node [i.size,j.size]).depth + 2 ≤ d+1 at size
  have il := child_depth (x := i.size) (.head [j.size])
  have jr := child_depth (x := j.size) (.tail i.size (.head []))
  cases test with
  | compare _ _ left right =>
    have a := operand_depth left hi
    have b := operand_depth right hj
    obtain ⟨ll,lr⟩ := Mixed.operands loc
    obtain ⟨bl,nl⟩ := operand_number (d := d) (k := k) left ll hi ti
      ctx.integers (by omega) (by omega)
    obtain ⟨br,nr⟩ := operand_number (d := d) (k := k) right lr hj tj
      ctx.integers (by omega) (by omega)
    refine ⟨by change _ ≤ (node [i.size,j.size]).depth; omega,?_,?_⟩
    · intro p mem
      exact ((visit_names _ _ _ _ p).mp mem).elim (bl p) (br p)
    · intro id cx Δ vis disp names
      obtain ⟨_,lhs⟩ := nl (id := id) vis disp fun p h => names p ((visit_names _ _ _ _ p).mpr (.inl h))
      obtain ⟨_,rhs⟩ := nr (id := id) vis disp fun p h => names p ((visit_names _ _ _ _ p).mpr (.inr h))
      exact ⟨_,.lt sp lhs rhs (disp _ (Mixed.within ll)) (disp _ (Mixed.within lr))⟩

theorem aligned_lt {t env sc k} (ctx : Aligned env sc) (fuel : 33 ≤ k)
    (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨89,233⟩ (.mk (.binary .lt l r) sp))
    (run : expr s true 14 env false (some .bool)
      (.mk (.binary .lt l r) sp) = some t) (size : t.size.depth ≤ 12) :
    n ≤ t.size.depth ∧ (∀ u ∈ w.names, sc.lookup u.2 = some .int) ∧
    ∀ {id cx Δ}, Visible sc cx Δ → NumericSites cx → Mixed.Names cx w.names →
      ∃ term, Guard id cx "n" Δ 14 (k+3) (.mk (.binary .lt l r) sp) term := by
  exact aligned_lt_at ctx fuel test loc run (by omega) (by decide)

theorem checked_lt_at {t d k} (fuel : 33 ≤ k) (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨89,233⟩ (.mk (.binary .lt l r) sp))
    (run : expr s true d [("x",.int),("self",.state)] false (some .bool)
      (.mk (.binary .lt l r) sp) = some t) (size : t.size.depth + 2 ≤ d) (cap : d ≤ 14) :
    n ≤ t.size.depth ∧ LocalTail.Bound "x" w ∧
    ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → NumericSites cx → Mixed.Names cx w.names →
      ∃ term, Guard id cx "n" Δ d (k+3) (.mk (.binary .lt l r) sp) term := by
  obtain ⟨height,visible,form⟩ := aligned_lt_at Aligned.start fuel test loc run size cap
  refine ⟨height,?_,form⟩
  intro p mem
  have hit := visible p mem
  simp only [List.lookup_cons] at hit
  split at hit <;> first | contradiction | exact eq_of_beq (by assumption)

theorem checked_lt {t} (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨89,233⟩ (.mk (.binary .lt l r) sp))
    (run : expr s true 14 [("x",.int),("self",.state)] false (some .bool)
      (.mk (.binary .lt l r) sp) = some t) (size : t.size.depth ≤ 12) :
    n ≤ t.size.depth ∧ LocalTail.Bound "x" w ∧
    ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → NumericSites cx → Mixed.Names cx w.names →
      ∃ term, Guard id cx "n" Δ 14 992 (.mk (.binary .lt l r) sp) term := by
  exact checked_lt_at (k := 989) (by decide) test loc run (by omega) (by decide)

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
theorem require_visible {h id st frame ps ns} (d : Nat) (stmt : Span)
    (test : Test "x" e w n) (fuel : 6*n ≤ d+24) (bound : ∀ p ∈ w.names, p.2 ∈ ns)
    (a : Recording.Slots s h id st (ps ++ w.types)) (live : Nested.Available ns frame st) :
    let mid := write id (headerKey h) st w.types w.names
    (stepStmtAt (d+28) (.require e stmt)).run (inScope frame st) = .ok ((),inScope frame mid) ∧
      Recording.Slots s h id mid ps ∧ Nested.Available ns frame mid := by
  obtain ⟨before,next,seen⟩ := a.advance w live
  have run := test.run ⟨(before.withFrame frame).ready,fun p mem => live _ (bound p mem)⟩ fuel
  refine ⟨?_,next,seen⟩
  rw [stepStmtAt]
  simp only [StateT.run_bind,run,Recording.write_scope]
  rfl

open _root_.Surface.Check in
theorem require_step {h id st frame ps} (d : Nat) (stmt : Span)
    (test : Test "x" e w n) (fuel : 6*n ≤ d+24) (bound : LocalTail.Bound "x" w)
    (a : Recording.Slots s h id st (ps ++ w.types)) (live : Nested.Available ["x"] frame st) :
    let mid := write id (headerKey h) st w.types w.names
    (stepStmtAt (d+28) (.require e stmt)).run (inScope frame st) = .ok ((),inScope frame mid) ∧
      Recording.Slots s h id mid ps ∧ Nested.Available ["x"] frame mid := by
  exact require_visible d stmt test fuel (fun p mem => List.mem_singleton.mpr (bound p mem)) a live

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
