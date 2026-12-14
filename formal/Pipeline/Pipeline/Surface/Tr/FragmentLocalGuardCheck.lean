import Pipeline.Surface.Tr.FragmentLeafGuards

/-! # Experimental F0019 / #248, popping guard blocks and retaining both tables -/

namespace Pipeline.Surface.Tr.Fragment.LocalGuards
open _root_.Surface _root_.Surface.Check Syntax Mixed LocalTail
open CompareGuards (view key)
open IntLet (inScope write_under)

variable {s : Schema} {h : Header} {ss : List SStmt} {sp p : Span} {w : Writes}
  {st : St} {id : Nat} {c : SExpr}

namespace Leaves

/-- The initializer runs before the binder is visible. The block pops
its entire scope, even when several binders have the same spelling. -/
theorem popVisit {stmt e b} {d : Nat}
    (visit : Ready s (view h) id st w.types →
      ∃ out, (Sequential.visitAt (d+3) (some .bool) (stmt :: ss) e).run (inScope [] st) =
        .ok ({ty := .bool},inScope out (write id (headerKey (view h)) st w.types w.names)))
    (ready : Ready s h id st ((sp,.flag) :: w.types)) (has : h.2.selfParam.isSome = true) :
    let after := write id (headerKey h) st ((sp,.flag) :: w.types) w.names
    (exprAt (d+4+3) (.mk (.block (.mk (stmt :: ss) e b)) sp) (some .bool)).run st =
      .ok ({ty := .bool},after) ∧ after.body = st.body ∧
    ∀ x, (Check.lookup x).run after =
      .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  have fresh : Ready s (view h) id st w.types := by
    have slots := ready.cons.2
    refine ⟨slots.scalar,?_,slots.distinct,?_⟩
    · rw [key]
      exact fun _ => slots.self has
    · rw [key]
      exact slots.fresh
  obtain ⟨_,run⟩ := visit fresh
  rw [key] at run
  intro after
  have same : after.body = st.body :=
    (frame _ _ _ _).2.2.2.2.trans (local_frame _ _ _).2.2.1
  refine ⟨?_,same,fun x => ?_⟩
  · refine (fresh_bool_step (d := d+4) (ready.locals w.names).cons.1
      (by simp [Expr.k]) (.inr rfl) ?_).1
    rw [exprBodyAt] <;> try simp
    exact Nested.pop run
  · simp only [Check.lookup,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,same]
    rfl

theorem block_run {stmt e b} (ok : Fusion.Checked s (view h) (stmt :: ss) e w)
    (loc : Located p (.mk (.block (.mk (stmt :: ss) e b)) sp))
    (ready : Ready s h id st ((sp,.flag) :: w.types)) (has : h.2.selfParam.isSome = true)
    {d : Nat} (fuel : 6 * 16 ≤ d) :
    let after := write id (headerKey h) st ((sp,.flag) :: w.types) w.names
    (exprAt (d+4+3) (.mk (.block (.mk (stmt :: ss) e b)) sp) (some .bool)).run st =
      .ok ({ty := .bool},after) ∧ after.body = st.body ∧
    ∀ x, (Check.lookup x).run after =
      .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  obtain ⟨_,_,_,_,inside⟩ := loc.suffix
  have live : Scope.Live (view h) id [] [] st := by
    intro x
    exact ⟨by simp,fun _ bad => by contradiction⟩
  exact popVisit (fun fresh => ok.visitDepth inside live fresh fuel) ready has

theorem consumeBlock {q e ty outer stmt rest tail b root}
    (visit : (exprAt (99991+4+3) (.mk (.block (.mk (stmt :: rest) tail b)) root)
      (some .bool)).run (inScope [] st) =
      .ok ({ty := .bool},write id (headerKey h) (inScope [] st) ((root,.flag)::w.types) w.names)) :
    (stepBlockAt checkDepth (.mk (.require (.mk (.block (.mk (stmt :: rest) tail b)) root) q :: ss)
      e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run
        (write id (headerKey h) st ((root,.flag)::w.types) w.names) := by
  rw [write_under] at visit
  have stmtRun : (stepStmtAt (99998+1)
      (.require (.mk (.block (.mk (stmt :: rest) tail b)) root) q)).run (inScope [] st) =
      .ok ((),inScope [] (write id (headerKey h) st ((root,.flag) :: w.types) w.names)) := by
    rw [stepStmtAt]
    simp only [StateT.run_bind,visit]
    rfl
  unfold inScope at stmtRun
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  rw [show checkDepth = 99998 + 2 from rfl]
  simp only [stepBlockAt,arm_scope,List.forIn_cons,StateT.run_bind,stmtRun,ok_bind,
    StateT.run_pure,pure_bind]

theorem Guard.consume {q e ty outer} (guard : Guard s h c w)
    (loc : Located p c) (ready : Ready s h id st w.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run (write id (headerKey h) st w.types w.names) := by
  cases guard with
  | plain tree small input => exact CompareGuards.consume tree small input loc ready has
  | @block stmt rest tail u b root _ ok =>
    have visit := (block_run ok loc (IntLet.under ready []) has (d := 99991) (by decide)).1
    exact consumeBlock (w := u) visit

theorem Plan.run {outer} (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (slots : Ready s h id st w.types) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  unfold Check.stepBlock
  induction plan generalizing st p with
  | done => exact step_block_state_ok 99994 outer (slots.self has) (slots.fresh _ (.head _))
  | @guard c _ _ u v head _ ih =>
    cases c
    obtain ⟨here,_,_,_,later⟩ := SuffixAt.require loc
    have fresh : Ready s h id st (v.types ++ u.types) := slots
    rw [head.consume here fresh.append.1 has,ih (st := write id (headerKey h) st u.types u.names) later ((fresh.locals u.names).append.2)]
    simp only [Writes.thenWrite,write_append]

end Leaves

namespace Blend

/-- The initializer runs before the binder is visible. The block pops
its entire scope, even when several binders have the same spelling. -/
theorem block_run {stmt e b} (ok : DualTail.Checked s (view h) (stmt :: ss) e w)
    (loc : Located p (.mk (.block (.mk (stmt :: ss) e b)) sp))
    (ready : Ready s h id st ((sp,.flag) :: w.types)) (has : h.2.selfParam.isSome = true)
    {d : Nat} (fuel : 6 * 16 ≤ d) :
    let after := write id (headerKey h) st ((sp,.flag) :: w.types) w.names
    (exprAt (d+4+3) (.mk (.block (.mk (stmt :: ss) e b)) sp) (some .bool)).run st =
      .ok ({ty := .bool},after) ∧ after.body = st.body ∧
    ∀ x, (Check.lookup x).run after =
      .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) :=
  Leaves.block_run (.previous ok) loc ready has fuel

theorem Guard.consume {q e ty outer} (guard : Guard s h c w)
    (loc : Located p c) (ready : Ready s h id st w.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run (write id (headerKey h) st w.types w.names) :=
  (Leaves.liftGuard guard).consume loc ready has

theorem Plan.run {outer} (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (slots : Ready s h id st w.types) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) :=
  (Leaves.liftPlan plan).run loc has slots

end Blend

namespace Links

/-- The initializer runs before the binder is visible. The block pops
its entire scope, even when several binders have the same spelling. -/
theorem block_run {stmt e b} (ok : LinkTail.Checked s (view h) [] (stmt :: ss) e w)
    (loc : Located p (.mk (.block (.mk (stmt :: ss) e b)) sp))
    (ready : Ready s h id st ((sp,.flag) :: w.types)) (has : h.2.selfParam.isSome = true)
    {d : Nat} (fuel : 6 * 16 ≤ d) :
    let after := write id (headerKey h) st ((sp,.flag) :: w.types) w.names
    (exprAt (d+4+3) (.mk (.block (.mk (stmt :: ss) e b)) sp) (some .bool)).run st =
      .ok ({ty := .bool},after) ∧ after.body = st.body ∧
    ∀ x, (Check.lookup x).run after =
      .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) :=
  Blend.block_run (.previous ok) loc ready has fuel

theorem Guard.consume {q e ty outer} (guard : Guard s h c w)
    (loc : Located p c) (ready : Ready s h id st w.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run (write id (headerKey h) st w.types w.names) :=
  (Blend.liftGuard guard).consume loc ready has

theorem Plan.run {outer} (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (slots : Ready s h id st w.types) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) :=
  (Blend.liftPlan plan).run loc has slots

end Links

namespace Flags

/-- The initializer runs before the binder is visible. The block pops
its entire scope, even when several binders have the same spelling. -/
theorem block_run {stmt e b} (ok : FlagTail.Checked s (view h) [] (stmt :: ss) e w)
    (loc : Located p (.mk (.block (.mk (stmt :: ss) e b)) sp))
    (ready : Ready s h id st ((sp,.flag) :: w.types)) (has : h.2.selfParam.isSome = true)
    {d : Nat} (fuel : 6 * 16 ≤ d) :
    let after := write id (headerKey h) st ((sp,.flag) :: w.types) w.names
    (exprAt (d+4+3) (.mk (.block (.mk (stmt :: ss) e b)) sp) (some .bool)).run st =
      .ok ({ty := .bool},after) ∧ after.body = st.body ∧
    ∀ x, (Check.lookup x).run after =
      .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) :=
  Links.block_run (.previous ok) loc ready has fuel

theorem Guard.consume {q e ty outer} (guard : Guard s h c w)
    (loc : Located p c) (ready : Ready s h id st w.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run (write id (headerKey h) st w.types w.names) :=
  (Links.liftGuard guard).consume loc ready has

theorem Plan.run {outer} (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (slots : Ready s h id st w.types) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) :=
  (Links.liftPlan plan).run loc has slots

end Flags

namespace Boolean

/-- The initializer runs before the binder is visible. The block pops
its entire scope, even when several binders have the same spelling. -/
theorem block_run {stmt e b} (ok : BoolTail.Checked s (view h) [] (stmt :: ss) e w)
    (loc : Located p (.mk (.block (.mk (stmt :: ss) e b)) sp))
    (ready : Ready s h id st ((sp,.flag) :: w.types)) (has : h.2.selfParam.isSome = true)
    {d : Nat} (fuel : 6 * 16 ≤ d) :
    let after := write id (headerKey h) st ((sp,.flag) :: w.types) w.names
    (exprAt (d+4+3) (.mk (.block (.mk (stmt :: ss) e b)) sp) (some .bool)).run st =
      .ok ({ty := .bool},after) ∧ after.body = st.body ∧
    ∀ x, (Check.lookup x).run after =
      .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) :=
  Flags.block_run (.previous ok) loc ready has fuel

theorem Guard.consume {q e ty outer} (guard : Guard s h c w)
    (loc : Located p c) (ready : Ready s h id st w.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run (write id (headerKey h) st w.types w.names) :=
  (Flags.liftGuard guard).consume loc ready has

theorem Plan.run {outer} (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (slots : Ready s h id st w.types) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) :=
  (Flags.liftPlan plan).run loc has slots

end Boolean

/-- The initializer runs before the binder is visible. The block pops
its entire scope, even when several binders have the same spelling. -/
theorem block_run {stmt e b} (ok : Scope.Checked s (view h) [] (stmt :: ss) e w)
    (loc : Located p (.mk (.block (.mk (stmt :: ss) e b)) sp))
    (ready : Ready s h id st ((sp,.flag) :: w.types)) (has : h.2.selfParam.isSome = true)
    {d : Nat} (fuel : 6 * 16 ≤ d) :
    let after := write id (headerKey h) st ((sp,.flag) :: w.types) w.names
    (exprAt (d+4+3) (.mk (.block (.mk (stmt :: ss) e b)) sp) (some .bool)).run st =
      .ok ({ty := .bool},after) ∧ after.body = st.body ∧
    ∀ x, (Check.lookup x).run after =
      .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) :=
  Boolean.block_run (Boolean.liftChecked ok) loc ready has fuel

theorem Guard.consume {q e ty outer} (guard : Guard s h c w)
    (loc : Located p c) (ready : Ready s h id st w.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run (write id (headerKey h) st w.types w.names) :=
  (Boolean.liftGuard guard).consume loc ready has

theorem Plan.run {outer} (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (slots : Ready s h id st w.types) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) :=
  (Boolean.liftPlan plan).run loc has slots

theorem ordered (st : St) (key : String) (id : Nat) (w : Writes) :
    (write id key st w.types w.names).typed.toList = st.typed.toList ++
      (if st.synthetic then [] else w.types.reverse.map fun a =>
        (st.units[st.cur]!.path,a.1,a.2.ty id)) := by
  have keep (xs : LocalWrites) :
      (Mixed.locals key st xs).typed = st.typed ∧ (Mixed.locals key st xs).units = st.units := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      change (saveLocal (Mixed.locals key st xs) key x.1 x.2).typed = _ ∧
        (saveLocal (Mixed.locals key st xs) key x.1 x.2).units = _
      unfold saveLocal
      split <;> exact ih
  obtain ⟨cur,syn,_⟩ := local_frame key st w.names
  rw [write,CompareGuards.ordered,(keep _).1,syn,(keep _).2,cur]

end Pipeline.Surface.Tr.Fragment.LocalGuards
