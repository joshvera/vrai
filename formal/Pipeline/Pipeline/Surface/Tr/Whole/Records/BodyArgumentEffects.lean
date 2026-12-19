import Pipeline.Surface.Tr.Whole.Records.BodyExprLexical

/-! F0019, #440. Lookup, diagnostics and reference recording keep the
ordinary expression type table, even at an overlapping source span. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface
open _root_.Surface.Check (St)
open BodyExpr.Lexical (Keeps)

abbrev entries (s : St) := s.tyAt

open Lean Elab Tactic in
elab "early_type_effect" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``entries).getPrefix ++ `Safe) (fun goal => goal.assumption) g
  replaceMainGoal []

variable {r : St}
local notation "Tracks" => Keeps (fun s => entries s = entries r)

theorem Safe.unit : Tracks (Check.unit) := by unfold Check.unit; early_type_effect

theorem Safe.q a : Tracks (Check.q a) := by unfold Check.q; early_type_effect

theorem Safe.scopedPath a : Tracks (Check.scopedPath a) := by
  unfold Check.scopedPath; early_type_effect

theorem Safe.qualify a : Tracks (Check.qualify a) := by unfold Check.qualify; early_type_effect

theorem Safe.defOf a : Tracks (Check.defOf a) := by unfold Check.defOf; early_type_effect

theorem Safe.showTy (t : Check.Ty) : Tracks (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> early_type_effect

theorem Safe.showQ a : Tracks (Check.showQ a) := by unfold Check.showQ; early_type_effect

theorem Safe.variantCtors a : Tracks (Check.variantCtors a) := by
  unfold Check.variantCtors; early_type_effect

theorem Safe.noteRes sp res : Tracks (Check.noteRes sp res) := by
  unfold Check.noteRes; early_type_effect

theorem Safe.defKey?At (n : Nat) ty : Tracks (Check.defKey?At n ty) := by
  cases n <;> rw [Check.defKey?At.eq_def] <;> dsimp only <;> early_type_effect

theorem Safe.methodKey owner name recv : Tracks (Check.methodKey owner name recv) := by
  unfold Check.methodKey; early_type_effect

theorem Safe.expectTy a b c : Tracks (Check.expectTy a b c) := by
  unfold Check.expectTy; early_type_effect

theorem Safe.addRef a : Tracks (Check.addRef a) := by unfold Check.addRef; early_type_effect

theorem Safe.scalarType? a : Tracks (Check.scalarType? a) := by
  unfold Check.scalarType?; early_type_effect

theorem Safe.bind {name ty plain} : Tracks (Check.bind name ty plain) := by
  unfold Check.bind; early_type_effect

theorem Safe.structFields a : Tracks (Check.structFields a) := by
  unfold Check.structFields; early_type_effect

theorem Safe.structPattern a b c d e f : Tracks (Check.structPattern a b c d e f) := by
  unfold Check.structPattern; early_type_effect

theorem Safe.letPatternAt (n : Nat) p ty plain : Tracks (Check.letPatternAt n p ty plain) := by
  induction n generalizing p ty plain <;> rw [Check.letPatternAt.eq_def] <;>
    dsimp only <;> early_type_effect

theorem Safe.notePat a b : Tracks (Check.notePat a b) := by
  unfold Check.notePat; early_type_effect

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
