import Pipeline.Surface.Tr.Preservation.Descent
import Pipeline.Surface.Tr.Preservation.GuardedSeries

/-! # Experimental #249, deriving each alternative from its source check -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail
open Mixed (write)
open IntLet (inScope)

/-- At the outer choice the checker has taken two steps from 100000.
The offset 99968 lets the existing block and return rules account for
their own costs. Each arm starts with source depth 15 and translation
fuel 996 after the outer let and choice. -/
structure Checked (e : SExpr) (w : Writes) : Prop where
  fit : Fits e.sp w
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available ["x"] [] st →
    (Check.stepBranchAt (99968+30) e (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    Preservation.Body id "n" cx Δ 15 996 [] e

variable {s : Schema} {e : SExpr} {w : Writes}

theorem Checked.block {p b} (fit : Fits p w) (a : Levels.Layer 99968 14 994 b w) :
    Checked (blockAt p b) w := by
  refine ⟨fit,?_,fun vis fn hits disp names => .block _ _ (a.form vis fn hits disp names)⟩
  intro s h id st slots live
  rw [Check.stepBranchAt]
  exact a.run _ slots live

private theorem local_fit (pos : Nat) : Fits ⟨pos,pos+10⟩ (localResult pos) := by
  constructor <;> constructor <;>
    simp [localResult,returned,xNames,Syntax.Inside,Mixed.Distinct,Span.mk.injEq]

private theorem read_layout {lo pos} (loc : Syntax.Located ⟨lo,pos⟩ e)
    (inside : Syntax.Inside ⟨143,230⟩ ⟨lo,pos+11⟩) (fit : Fits e.sp w) :
    Syntax.Located ⟨89,233⟩ e ∧ Fits ⟨lo,pos+11⟩ (w.thenWrite (localResult pos)) := by
  have part := Mixed.within loc
  have left : Syntax.Inside ⟨lo,pos+11⟩ e.sp := by
    unfold Syntax.Inside at part ⊢
    dsimp at part ⊢
    omega
  have right : Syntax.Inside ⟨lo,pos+11⟩ ⟨pos,pos+10⟩ := by
    unfold Syntax.Inside at part ⊢
    dsimp at part ⊢
    omega
  have wide : Syntax.Located ⟨89,233⟩ e := by
    obtain ⟨j,q,hit,ok⟩ := loc
    exact ⟨j,q,hit,Syntax.Inside.trans (by
      unfold Syntax.Inside at inside ok ⊢
      dsimp at inside ok ⊢
      omega) ok⟩
  have ret := local_fit pos
  exact ⟨wide,(Mixed.join .number fit.1 ret.1 left right part.2.2).2,
    (Mixed.local_join left right part.2.2 fit.2 ret.2).1⟩

theorem guarded_checked {lo pos l r sp n} (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨lo,pos⟩ (.mk (.binary .lt l r) sp))
    (inside : Syntax.Inside ⟨143,230⟩ ⟨lo,pos+11⟩)
    (input : Input s (guardedRead lo pos (.mk (.binary .lt l r) sp))) :
    Checked (guardedRead lo pos (.mk (.binary .lt l r) sp)) (w.thenWrite (localResult pos)) := by
  obtain ⟨wide,fit⟩ := read_layout loc inside (test.ranges loc)
  obtain ⟨height,bound,guard⟩ := condition_lt test wide input
  apply Checked.block fit
  constructor
  · intro s h id st p a live
    exact require_read 99968 pos _ p test (by omega) bound a live
  · intro id cx Δ visible _ hits disp names
    simp only [Writes.thenWrite] at hits names
    obtain ⟨later,uses⟩ := List.forall_mem_append.mp names
    obtain ⟨_,cond⟩ := guard (id := id) visible disp uses
    obtain ⟨seen,typed⟩ := visible "x" rfl
    exact .require _ cond (.ret _ _ rfl ((List.forall_mem_append.mp hits).1 _ (.head _))
      (.read (Witness.ident "x" (pos+7)) (later _ (.head _)) seen typed))

open _root_.Surface.Check in
/-- The new x is available only to the return. Its initializer must use
the preexisting scope, even when another arm has already shadowed x. -/
theorem bind_checked {lo pos flat n} (tree : Operand e w flat n) (bare : Unambiguous e)
    (loc : Syntax.Located ⟨lo,pos⟩ e) (inside : Syntax.Inside ⟨143,230⟩ (compute lo pos e).sp)
    (enums : s.enums = [("E",["A","B"])]) (input : Input s (compute lo pos e)) :
    Checked (compute lo pos e) (w.thenWrite (localResult pos)) := by
  obtain ⟨t,init,size⟩ := input.initializer
  have ty := series_int enums Aligned.start tree bare init
  have height := operand_depth tree init
  obtain ⟨wide,fit⟩ := read_layout loc inside (tree.ranges loc).1
  obtain ⟨bound,num⟩ := operand_number (d := 14) (k := 991) tree wide init ty
    Aligned.start.integers (by omega) (by omega)
  apply Checked.block fit
  constructor
  · intro s h id st p a live
    obtain ⟨before,after⟩ := Recording.Slots.split (ps := w.types) (qs := returned pos) a
    have first : (stepStmtAt (99968+28) (.let_ (.mk (.path (Witness.path "x" lo)) ⟨lo,lo+1⟩)
        none e ⟨lo,pos⟩)).run (inScope [] st) = .ok ((),inScope [("x",.int,.none)]
          (write id (headerKey h) st w.types w.names)) :=
      Recording.bind_local (Witness.ident "x" lo) ⟨lo,lo+1⟩ ⟨lo,lo+1⟩
        ⟨lo,pos⟩ [] (99968+24) tree before (by
        intro u mem
        have hit := bound u mem
        simp only [List.lookup_cons] at hit
        split at hit <;> try contradiction
        have eq : u.2 = "x" := eq_of_beq (by assumption)
        exact live u.2 (by simp [eq])) (by omega)
    have next := after.afterNames w.names
    rw [Mixed.commute] at next
    have last := Recording.return_local (99968+19) pos (by rfl)
      (next.withFrame [("x",.int,.none)])
    rw [Recording.write_scope] at last
    simp only [Writes.thenWrite]
    rw [Mixed.write_append,stepBlockAt,arm_scope]
    unfold inScope at first last
    simp only [readX,List.forIn_cons,List.forIn_nil,StateT.run_bind,
      StateT.run_pure,first,Recording.ok_bind,pure_bind,last]
    rfl
  · intro id cx Δ visible fn hits disp names
    simp only [Writes.thenWrite] at hits names
    obtain ⟨later,uses⟩ := List.forall_mem_append.mp names
    obtain ⟨_,value⟩ := num (id := id) visible disp uses
    have name : one (Witness.path "x" lo) = some "x" := by simp [one,Witness.path,Witness.ident,short]; rfl
    have dst : cx.name "x" ≠ "self" := by simp [Cx.name,fn]
    obtain ⟨seen,typed⟩ := visible.push "x" "x" rfl
    exact .bind (Witness.ident "x" lo) _ _ _ name (by change "x" ≠ "self"; decide) dst value
      (.ret _ _ rfl ((List.forall_mem_append.mp hits).1 _ (.head _))
        (.read (cx := cx.bind "x") (Witness.ident "x" (pos+7)) (later _ (.head _)) seen typed))

theorem nestedStatements {g start ss qs}
    (shape : start+4*qs.length ≤ 168 → Statements g ss (start+4*qs.length) w)
    (enums : s.enums = [("E",["A","B"])]) (lower : 143 ≤ start)
    (room : qs.length ≤ 2 → start+4*qs.length ≤ 168) (input : Input s (nestedAt start ss qs)) :
    qs.length ≤ 2 ∧ Checked (nestedAt start ss qs) (Levels.marks start w qs) := by
  unfold nestedAt at input
  obtain ⟨_,hit,depth⟩ := input.block
  obtain ⟨bound,fit,layer⟩ := Levels.descendStatements (qs := qs) (i := 0) (lo := start) (m := 99968)
    (k := 994) shape enums Aligned.start hit (by omega) lower (by simpa) rfl rfl rfl
  exact ⟨by omega,Checked.block fit layer⟩

theorem nested_checked {start ss qs} (shape : Series ss (start+4*qs.length) w)
    (enums : s.enums = [("E",["A","B"])]) (lower : 143 ≤ start)
    (room : qs.length ≤ 2 → start+4*qs.length ≤ 168) (input : Input s (nestedAt start ss qs)) :
    qs.length ≤ 2 ∧ Checked (nestedAt start ss qs) (Levels.marks start w qs) := by
  exact nestedStatements (g := false) (Statements.of_series shape) enums lower room input

theorem guarded_nested_checked {start ss qs} (shape : Guarded ss (start+4*qs.length) w)
    (enums : s.enums = [("E",["A","B"])]) (lower : 143 ≤ start)
    (input : Input s (nestedAt start ss qs)) :
    qs.length ≤ 2 ∧ Checked (nestedAt start ss qs) (Levels.marks start w qs) := by
  exact nestedStatements (g := true) (fun _ => shape) enums lower
    (fun _ => Nat.le_of_lt shape.room) input

theorem Arm.checked (shape : Arm e w) (enums : s.enums = [("E",["A","B"])])
    (inside : Syntax.Inside ⟨143,230⟩ e.sp) (input : Input s e) : Checked e w := by
  cases shape with
  | read pos =>
    refine ⟨local_fit pos,?_,?_⟩
    · intro s h id st a live
      rw [Check.stepBranchAt]
      exact Recording.return_local (99968+20) pos (live "x" (.head _)) a
    · intro id cx Δ vis _ hits _ names
      obtain ⟨seen,ty⟩ := vis "x" rfl
      exact .ret _ _ rfl (hits _ (.head _))
        (.read (Witness.ident "x" (pos+7)) (names _ (.head _)) seen ty)
  | literal pos n =>
    refine ⟨⟨(local_fit pos).1,by simp [Mixed.LocalRange]⟩,?_,?_⟩
    · intro s h id st a _
      rw [Check.stepBranchAt]
      exact Recording.result_step (99968+21) pos n a
    · intro id cx Δ _ _ hits disp _
      change Syntax.Inside ⟨143,230⟩ ⟨pos,pos+10⟩ at inside
      exact .ret _ _ rfl (hits _ (.head _)) (.lit n (disp _ (by
        unfold Syntax.Inside at inside ⊢
        dsimp at inside ⊢
        omega)))
  | prefixed shape =>
    obtain ⟨fit,layer⟩ := shape.layer enums inside.1 input
    exact Checked.block fit layer
  | requireSeries test loc rest =>
    obtain ⟨fit,layer⟩ := guarded_layer test loc rest enums inside.1 input
    exact Checked.block fit layer
  | requireLt test loc => exact guarded_checked test loc inside input
  | bind tree bare loc => exact bind_checked tree bare loc inside enums input
  | guarded start qs shape =>
    exact (guarded_nested_checked (start := start) (qs := qs) shape enums inside.1 input).2
  | nested qs shape =>
    exact (nested_checked (start := 143) (qs := qs) shape enums (by decide) (by omega) input).2
  | placed start qs shape room =>
    exact (nested_checked (start := start) (qs := qs) shape enums inside.1 (fun _ => room) input).2

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
