import Pipeline.Surface.Tr.Whole.Records.BodyRecordingNodes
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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
