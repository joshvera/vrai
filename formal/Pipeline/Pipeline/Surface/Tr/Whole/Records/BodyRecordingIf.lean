import Pipeline.Surface.Tr.Whole.Records.BodyRecordingNodes
import Pipeline.Surface.Tr.Whole.Records.BodyExprPairs
import Pipeline.Surface.Tr.Whole.Records.BodyIfChain

/-! F0019, #440. Conditional expressions stamp every nested else-if at
the end of the chain. The outer stamp belongs to exprInnerAt. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (M V St)
open Slots (Focus Good)
open BodyLayout.Conditions (Chain Row finish close)

variable {k : Focus} {policy : Policy} {sites : Array Span} {rows : Array Row}
  {root last : SExpr} {sp : Span}

private theorem finalSource (src : Good k last) : Good k (finish last) := by
  unfold finish
  split
  · rename_i t s eq
    rw [← show Expr.mk last.k last.sp = last by cases last; rfl,eq] at src
    exact src.ofMk.takeExprKind_block.unwrapBlock.2
  · exact src

private theorem chainSources {rs : List Row} {ps : List Span}
    (chain : Chain root rs ps last) (src : Good k root) :
    (∀ r ∈ rs, Good k r.1 ∧ Good k r.2) ∧ (∀ p ∈ ps, k.clear p) ∧ Good k last := by
  induction chain with
  | last => exact ⟨by simp,by simp,finalSource src⟩
  | more tail ih =>
    obtain ⟨test,yes,no⟩ := src.ofMk.takeExprKind_if_
    obtain ⟨branches,spans,final⟩ := ih (no _ rfl)
    refine ⟨?_,?_,final⟩
    · exact List.forall_mem_cons.mpr ⟨⟨test,yes⟩,branches⟩
    · exact List.forall_mem_cons.mpr ⟨src.span (by intro h; cases h),spans⟩

/-- At the outer conditional only the children need separation. The
checker starts collecting spans at the first nested conditional. -/
theorem conditionalSources {test yes other}
    (chain : Chain (.mk (.if_ test yes (some other)) sp) rows.toList (sp :: sites.toList) last)
    (src : Good k (ExprKind.if_ test yes (some other))) :
    (∀ r ∈ rows.toList, Good k r.1 ∧ Good k r.2) ∧ Good k sites ∧ Good k last := by
  have children := src.takeExprKind_if_
  generalize rows.toList = rs at *
  cases chain with
  | more tail =>
    obtain ⟨branches,spans,final⟩ := chainSources tail (children.2.2 _ rfl)
    exact ⟨List.forall_mem_cons.mpr ⟨⟨children.1,children.2.1⟩,branches⟩,spans,final⟩

/-- Use the same stamp rule for a loop iteration returning a control
flag. The pure return exposes the type installed by this iteration. -/
private theorem stampStep {α : Type} {f : M α} (rules : ValueRules policy k.key)
    (away : k.clear sp) (ty : Check.Ty)
    (writes : Stamp sp (do let _ ← f; pure {ty := ty})) : Walks policy k f := by
  intro s y t run h
  have stamped : (do let _ ← f; pure ({ty := ty} : V) : M V).run s = .ok ({ty := ty},t) := by
    rw [StateT.run_bind,run,okBind]; rfl
  exact ⟨(writes stamped).2.2.1 h,.checked stamped (rules.stamp writes h away)⟩

theorem Walks.conditionalClose {first vs v}
    (rules : ValueRules policy k.key) (good : Good k sites) :
    Walks policy k (close sites first vs v) := by
  unfold close
  split
  all_goals
    apply Walks.bind
    · apply Walks.loop
      intro _ _ _
      dsimp only
      split <;> exact Walks.pure _
    intro ty
    apply Walks.read
    intro _ _
    split
    · apply Walks.bind
      · apply Walks.arrayLoop
        intro pos mem _
        apply stampStep rules (good pos mem) ty
        intro s y t run
        simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
        split at run
        case' isTrue => split at run
        all_goals
          cases run
          refine ⟨rfl,rfl,fun {_} h =>
            ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩,?_⟩
          first | exact .inl rfl | exact .inr ⟨Bool.eq_false_iff.mpr (by assumption),rfl⟩
      · intro _; exact Walks.pure _
    · exact Walks.pure _

variable {d : Nat} {w : Option Check.Ty}
  (expr : ∀ e hint, Good k e → Walks policy k (Check.exprAt d e hint))
  (block : ∀ t hint, Good k t → Walks policy k (Check.blockAt d t hint))

private theorem rowSource (src : ∀ r ∈ rows.toList, Good k r.1 ∧ Good k r.2)
    {i : Nat} (mem : i ∈ List.range rows.size) : Good k rows[i]!.1 ∧ Good k rows[i]!.2 := by
  rw [getElem!_pos rows i (List.mem_range.mp mem)]
  exact src _ (List.getElem_mem (l := rows.toList) (n := i) (by simpa using List.mem_range.mp mem))

include expr block in
private theorem completeIf {a prior}
    (rules : ValueRules policy k.key) (src : ∀ r ∈ rows.toList, Good k r.1 ∧ Good k r.2)
    (good : Good k sites) (final : Good k last) :
    Walks policy k (BodyLayout.Conditions.complete d rows sites last a prior) := by
  unfold BodyLayout.Conditions.complete
  apply Walks.bind
  · unfold BodyLayout.Conditions.loop
    apply Walks.loop
    intro i mem acc
    obtain ⟨test,yes⟩ := rowSource src mem
    apply Walks.bind (expr _ _ test)
    intro _
    split
    · apply Walks.bind (block _ _ yes)
      intro _
      dsimp only
      split <;> exact Walks.pure _
    · exact Walks.pure _
  · intro out
    cases prior with
    | some => exact (Walks.pure _).bind fun _ => Walks.conditionalClose rules good
    | none => exact (expr _ _ final).bind fun _ => Walks.conditionalClose rules good

theorem Walks.needsContext {e} : Walks policy k (Check.needsContext e) := by
  intro s x t run
  cases BodyExpr.contextProbe run
  exact .refl _

include expr block in
private theorem checkIf
    (rules : ValueRules policy k.key) (src : ∀ r ∈ rows.toList, Good k r.1 ∧ Good k r.2)
    (good : Good k sites) (final : Good k last) :
    Walks policy k (BodyLayout.Conditions.check d rows sites last w) := by
  unfold BodyLayout.Conditions.check
  apply Walks.bind Walks.needsContext
  intro flag
  split
  · intro s x t run
    obtain ⟨pick,a,lookup,step⟩ := bindRun run
    obtain ⟨rfl,index⟩ := BodyExpr.contextIndexRun
      (fun i => BodyLayout.Conditions.tail rows[i]!.2) lookup
    cases pick with
    | some i =>
      obtain ⟨y,b,early,rest⟩ := bindRun step
      exact (block _ _ (rowSource src (index i rfl)).2 early).trans
        (completeIf expr block rules src good final rest)
    | none =>
      obtain ⟨probe,b,look,choose⟩ := bindRun step
      cases BodyExpr.contextProbe look
      cases probe with
      | false =>
        obtain ⟨y,u,early,rest⟩ := bindRun choose
        exact (expr _ _ final early).trans (completeIf expr block rules src good final rest)
      | true =>
        simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at choose
        exact completeIf expr block rules src good final choose
  · exact completeIf expr block rules src good final

include expr block in
/-- A successful value conditional has an actual chain. Any branch
checked early to infer a type, including the unwrapped final else,
contributes its committed interval before the remaining rows. -/
theorem Walks.ifExprAt {test yes other}
    (rules : ValueRules policy k.key)
    (src : Good k (ExprKind.if_ test yes (some other))) :
    Walks policy k (Check.ifExprAt (d+1) (.mk (.if_ test yes (some other)) sp) w) := by
  intro s v t run
  obtain ⟨rs,ps,last,chain,body⟩ := BodyLayout.Conditions.checked run
  obtain ⟨branches,spans,final⟩ := conditionalSources chain src
  exact checkIf expr block rules branches spans final body

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
