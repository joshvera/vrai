import Pipeline.Surface.Tr.Preservation.Descent

/-!
# Experimental #249, direct nested choices

The checker offset m counts down from 99968, with 30 more steps at
stepBranchAt. A direct choice spends two checker calls, one level of
source depth and two units of translation fuel. Siblings restart with
the same budgets and scope, keeping all earlier recordings.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail
open Mixed (write)
open IntLet (inScope)

structure CheckedAt (m d k : Nat) (e : SExpr) (w : Writes) : Prop where
  fit : Fits e.sp w
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available ["x"] [] st →
    (Check.stepBranchAt (m+30) e (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    Preservation.Body id "n" cx Δ d k [] e

def visitAt (m : Nat) (id : Nat) (es : List SExpr) : Check.M Unit := do
  for e in es do Check.stepBranchAt (m+30) e (.def_ id)

structure CheckedListAt (m d k lo hi : Nat) (es : List SExpr) (w : Writes) : Prop where
  fit : Fits ⟨lo,hi⟩ w
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available ["x"] [] st →
    (visitAt m id es).run st = .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    ∀ e ∈ es, Preservation.Body id "n" cx Δ d k [] e

variable {m d k lo hi j : Nat} {p : Span} {es : List SExpr} {w : Writes} {s : Schema}

theorem CheckedListAt.nil : CheckedListAt m d k lo hi [] ⟨[],[]⟩ := by
  refine ⟨⟨⟨by simp,by simp [Mixed.Distinct]⟩,by simp [Mixed.LocalRange]⟩,?_,?_⟩
  · intro s h id st a live
    simp only [visitAt,List.forIn_nil,Check.M]
    rfl
  · intro id cx Δ vis fn hits dispatch names e mem
    contradiction

theorem CheckedListAt.cons {e u} (first : CheckedAt m d k e u)
    (placed : Syntax.Inside ⟨lo,hi⟩ e.sp) (room : e.sp.hi < hi)
    (rest : CheckedListAt m d k e.sp.hi hi es w) :
    CheckedListAt m d k lo hi (e::es) (u.thenWrite w) := by
  constructor
  · exact first.fit.concat rest.fit placed
      ⟨Nat.le_trans placed.1 (Nat.le_of_lt placed.2.1),room,Nat.le_refl _⟩ (Nat.le_refl _)
  · intro s h id st a live
    obtain ⟨before,next,seen⟩ := Recording.Slots.advance (ps := w.types) u a live
    have head := first.run before live
    have tail := rest.run next seen
    simp only [Writes.thenWrite]
    rw [Mixed.write_append]
    unfold visitAt at tail ⊢
    simp only [List.forIn_cons,StateT.run_bind,head,Recording.ok_bind]
    exact tail
  · intro id cx Δ visible fn hits dispatch names a mem
    simp only [Writes.thenWrite] at hits names
    obtain ⟨later,earlier⟩ := List.forall_mem_append.mp hits
    obtain ⟨right,left⟩ := List.forall_mem_append.mp names
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first.form visible fn earlier dispatch left
    · exact rest.form visible fn later dispatch right a mem

open _root_.Surface.Check in
theorem CheckedListAt.runChoice (p : Span) {h id st} (all : CheckedListAt m d k lo hi es w)
    (a : Recording.Slots s h id st w.types) (live : Nested.Available ["x"] [] st) :
    (stepAt (m+31) (anyAt p es) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  have run := all.run a.pushScope live.enter
  rw [Recording.write_scope] at run
  have empty : (bindersAt (m+30) [] false).run (inScope [] st) =
      .ok (([],[]),inScope [] st) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  rw [stepAt]
  simp only [anyAt,Expr.k]
  rw [arm_scope]
  unfold visitAt at run
  unfold inScope at run empty
  simp only [StateT.run_bind] at run
  simp only [StateT.run_bind,empty,Recording.ok_bind]
  rw [run]
  rfl

theorem CheckedListAt.choice (all : CheckedListAt m d (k+1) (p.lo+1) p.hi es w)
    (room : p.lo+1 < p.hi) :
    CheckedAt (m+2) (d+1) (k+3) (anyAt p es) w := by
  refine ⟨Sequential.widen all.fit ⟨Nat.le_succ _,room,Nat.le_refl _⟩,?_,?_⟩
  · intro s h id st slots live
    rw [Check.stepBranchAt]
    exact all.runChoice p slots live
  · intro id cx Δ vis fn hits disp names
    exact .any p es (all.form vis fn hits disp names)

theorem CheckedAt.block {b} (fit : Fits p w) (a : Levels.Layer m d k b w) :
    CheckedAt m (d+1) (k+2) (blockAt p b) w := by
  refine ⟨fit,?_,fun vis fn hits disp names => .block _ _ (a.form vis fn hits disp names)⟩
  intro s h id st slots live
  rw [Check.stepBranchAt]
  exact a.run _ slots live

theorem localResult_fit (pos : Nat) : Fits ⟨pos,pos+10⟩ (localResult pos) := by
  constructor <;> constructor <;>
    simp [localResult,returned,xNames,Syntax.Inside,Mixed.Distinct,Span.mk.injEq]

theorem InputAt.children (input : InputAt s j (d+1) (anyAt p es)) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ ∀ e ∈ es, InputAt s (j+1) d e := by
  obtain ⟨_,run,size⟩ := input
  unfold anyAt at run
  rw [expr] at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,guarded,sizes,branches,rfl⟩ := run
  unfold guard at guarded
  split at guarded <;> try contradiction
  rename_i ok
  simp at ok
  refine ⟨List.length_pos_iff.mpr ok.1,ok.2,?_⟩
  intro e mem
  obtain ⟨_,hit,small⟩ := sized_member branches e mem
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨t,check,_,_,rfl⟩ := hit
  refine ⟨t,check,?_⟩
  change (node sizes).depth + j ≤ 11 at size
  omega

private theorem read_layout {lo pos e} (loc : Syntax.Located ⟨lo,pos⟩ e)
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
  have ret := localResult_fit pos
  exact ⟨wide,fit.concat ret left right part.2.2⟩

/-- Leave room for the block, the state record and its local read.
The independent depth charge bounds j even at the last legal level. -/
private theorem InputAt.room {e} (input : InputAt s j d e)
    (depth : d+j = 15) (fuel : k+2*j = 996) :
    ∃ a b, d = a+3 ∧ k = b+12 := by
  obtain ⟨_,_,h⟩ := input
  exact ⟨d-3,k-12,by omega,by omega⟩

theorem guarded_checked_at {lo pos l r sp n} (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨lo,pos⟩ (.mk (.binary .lt l r) sp))
    (inside : Syntax.Inside ⟨143,230⟩ ⟨lo,pos+11⟩)
    (input : InputAt s j d (guardedRead lo pos (.mk (.binary .lt l r) sp)))
    (depth : d+j = 15) (check : m+2*j = 99968) (fuel : k+2*j = 996) :
    CheckedAt m d k (guardedRead lo pos (.mk (.binary .lt l r) sp)) (w.thenWrite (localResult pos)) := by
  obtain ⟨d,k,rfl,rfl⟩ := input.room depth fuel
  obtain ⟨wide,fit⟩ := read_layout loc inside (test.ranges loc)
  obtain ⟨_,run,size⟩ := input.condition
  obtain ⟨height,names,guard⟩ := checked_lt_at (k := k+5) (by omega) test wide run
    (by omega) (by omega)
  apply CheckedAt.block fit
  constructor
  · intro s h id st p a live
    exact require_read m pos _ p test (by omega) names a live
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
theorem bind_checked_at {lo pos flat n e} (tree : Operand e w flat n) (bare : Unambiguous e)
    (loc : Syntax.Located ⟨lo,pos⟩ e) (inside : Syntax.Inside ⟨143,230⟩ (compute lo pos e).sp)
    (enums : s.enums = [("E",["A","B"])]) (input : InputAt s j d (compute lo pos e))
    (depth : d+j = 15) (check : m+2*j = 99968) (fuel : k+2*j = 996) :
    CheckedAt m d k (compute lo pos e) (w.thenWrite (localResult pos)) := by
  obtain ⟨d,k,rfl,rfl⟩ := input.room depth fuel
  obtain ⟨t,init,size⟩ := input.initializer
  have ty := series_int enums Aligned.start tree bare init
  have height := operand_depth tree init
  obtain ⟨wide,fit⟩ := read_layout loc inside (tree.ranges loc).1
  obtain ⟨bound,num⟩ := operand_number (d := d+2) (k := k+7) tree wide init ty
    Aligned.start.integers (by omega) (by omega)
  apply CheckedAt.block fit
  constructor
  · intro s h id st p a live
    obtain ⟨before,next,_⟩ := Recording.Slots.advance (ps := returned pos) w a live
    have first : (stepStmtAt (m+28) (.let_ (.mk (.path (Witness.path "x" lo)) ⟨lo,lo+1⟩)
        none e ⟨lo,pos⟩)).run (inScope [] st) = .ok ((),inScope [("x",.int,.none)]
          (write id (headerKey h) st w.types w.names)) :=
      Recording.bind_local (Witness.ident "x" lo) ⟨lo,lo+1⟩ ⟨lo,lo+1⟩
        ⟨lo,pos⟩ [] (m+24) tree before (by
        intro u mem
        have hit := bound u mem
        simp only [List.lookup_cons] at hit
        split at hit <;> try contradiction
        have eq : u.2 = "x" := eq_of_beq (by assumption)
        exact live u.2 (by simp [eq])) (by omega)
    have last := Recording.return_local (m+19) pos (by rfl)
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

theorem Leaf.checked {e} (leaf : Leaf e w) (enums : s.enums = [("E",["A","B"])])
    (inside : Syntax.Inside ⟨143,230⟩ e.sp) (input : InputAt s j d e)
    (depth : d+j = 15) (check : m+2*j = 99968) (fuel : k+2*j = 996) :
    CheckedAt m d k e w := by
  have bound : j ≤ 11 := by obtain ⟨_,_,h⟩ := input; omega
  obtain ⟨d,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+6 := ⟨k-6,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ a, k = a+2 := ⟨k-2,by omega⟩
  cases leaf with
  | read pos =>
    refine ⟨localResult_fit pos,?_,?_⟩
    · intro s h id st a live
      rw [Check.stepBranchAt]
      exact Recording.return_local (m+20) pos (live "x" (.head _)) a
    · intro id cx Δ vis _ hits _ names
      obtain ⟨seen,ty⟩ := vis "x" rfl
      exact .ret _ _ rfl (hits _ (.head _))
        (.read (Witness.ident "x" (pos+7)) (names _ (.head _)) seen ty)
  | literal pos n =>
    refine ⟨⟨(localResult_fit pos).1,by simp [Mixed.LocalRange]⟩,?_,?_⟩
    · intro s h id st a _
      rw [Check.stepBranchAt]
      exact Recording.result_step (m+21) pos n a
    · intro id cx Δ _ _ hits disp _
      change Syntax.Inside ⟨143,230⟩ ⟨pos,pos+10⟩ at inside
      exact .ret _ _ rfl (hits _ (.head _)) (.lit n (disp _ (by
        unfold Syntax.Inside at inside ⊢
        dsimp at inside ⊢
        omega)))
  | bind tree bare loc => exact bind_checked_at tree bare loc inside enums input depth check fuel
  | requireLt test loc => exact guarded_checked_at test loc inside input depth check fuel
  | levels start qs shape =>
    unfold nestedAt at input
    obtain ⟨_,hit,size⟩ := input.block
    obtain ⟨_,fit,layer⟩ := Levels.descendWithin (qs := qs) (i := 0) (j := j) (lo := start)
      (m := m) (k := c+6) (g := _) (fun _ => shape) enums Aligned.start hit (by omega)
      inside.1 (fun _ => shape.room) (by omega) (by omega) (by omega)
    exact CheckedAt.block fit layer

/-- Each recursive call receives a smaller source expression or the
remaining siblings. The budget equations are invariant across siblings. -/
theorem Direct.checked (tree : Direct lo hi es w) (enums : s.enums = [("E",["A","B"])])
    (lower : 143 ≤ lo) (upper : hi ≤ 230) (each : ∀ e ∈ es, InputAt s j d e)
    (depth : d+j = 15) (check : m+2*j = 99968) (fuel : k+2*j = 996) :
    CheckedListAt m d k lo hi es w := by
  induction tree generalizing j m d k with
  | nil => exact .nil
  | cons leaf left right _ ih =>
    have width := leaf.width
    exact .cons (leaf.checked enums ⟨Nat.le_trans lower left,by omega,Nat.le_trans (Nat.le_of_lt right) upper⟩
      (each _ (.head _)) depth check fuel)
      ⟨left,by omega,Nat.le_of_lt right⟩ right
      (ih (by omega) upper (fun e h => each e (.tail _ h)) depth check fuel)
  | fork p inner left right _ children tail =>
    have wide := inner.width (by simp)
    have first := each _ (.head _)
    have bound : j ≤ 11 := by obtain ⟨_,_,h⟩ := first; omega
    obtain ⟨d,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
    obtain ⟨m,rfl⟩ : ∃ a, m = a+2 := ⟨m-2,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
    have body := children (m := m) (k := k+1) (by omega) (by omega)
      first.children.2.2 (by omega) (by omega) (by omega)
    exact .cons (body.choice (p := p) (by omega))
      (show Syntax.Inside _ p from ⟨left,by omega,Nat.le_of_lt right⟩) right
      (tail (by omega) upper (fun e h => each e (.tail _ h)) depth check fuel)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
