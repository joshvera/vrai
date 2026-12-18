import Pipeline.Surface.Tr.Whole.Records.BodyStmtTagInstances

/-! F0019, #440. Built-in results and the checker queries used during elaboration. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
open _root_.Surface
open _root_.Surface.Check (M)
open BodyExpr.Lexical (Keeps seq ret)

theorem Safe.resultTy ok failure : Keeps Valid (Check.resultTy ok failure) := by
  unfold Check.resultTy
  apply BodyExpr.Lexical.read
  intro s _
  dsimp only
  split
  · exact ret
  apply seq (Safe.showTy _)
  intro left
  apply seq (Safe.showTy _)
  intro right
  apply BodyExpr.Lexical.read
  intro st _
  refine seq ?_ (fun _ => ret)
  apply BodyExpr.Lexical.changeState
  intro z pre
  exact pre.push (row := ⟨s!"Result<{left}, {right}>", .variant
    [⟨"Ok",[⟨"0",ok⟩]⟩,⟨"Err",[⟨"0",failure⟩]⟩]⟩) (by simp [Kind,Distinct]) rfl

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/- Discharge a nonrecursive checker leaf with the shared preservation tactic. -/
open Lean in
scoped macro "tag_leaf " op:ident args:ident* : command => do
  let rule := mkIdent (`Safe ++ op.getId)
  let fn := (``Check.St).getPrefix
  let check := mkIdent (fn ++ op.getId)
  `(theorem $rule $args* : Keeps Valid ($check $args*) := by unfold $check; tag_effect)

tag_leaf enter
tag_leaf leave
tag_leaf bind a b c
tag_leaf noteRes a b
tag_leaf notePat a b
tag_leaf scopedPath a
tag_leaf qualify a
tag_leaf showQ a
tag_leaf scalarType? a
tag_leaf bvWant a b c
tag_leaf structFields a
tag_leaf variantCtors a
tag_leaf defName? a
tag_leaf expectTy a b c
tag_leaf lookup a
tag_leaf addRef a
tag_leaf addStep a

variable {α : Type} {f : M α}
theorem Safe.withBody {b} (h : Keeps Valid f) : Keeps Valid (Check.withBody b f) := by
  unfold Check.withBody; tag_effect

theorem Safe.withSelfTy {t} (h : Keeps Valid f) : Keeps Valid (Check.withSelfTy t f) := by
  unfold Check.withSelfTy; tag_effect

theorem Safe.withSubst {sub} (h : Keeps Valid f) : Keeps Valid (Check.withSubst sub f) := by
  unfold Check.withSubst; tag_effect

theorem Safe.scope (h : Keeps Valid f) : Keeps Valid (Check.scope f) := by
  unfold Check.scope; tag_effect

theorem Safe.discard (h : Keeps Valid f) : Keeps Valid (discard f) :=
  seq h fun _ => ret

theorem Safe.text (d : Nat) (e : _root_.Surface.Expr) : Keeps Valid (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; tag_effect; done)
          | (simp only [Check.boundText.text]; tag_effect)

tag_leaf boundText a b

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) :
    Keeps Valid (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> tag_effect

tag_leaf finite a
tag_leaf methodKey a b c
tag_leaf heads a

theorem Safe.uncoveredAt (n : Nat) ts rows : Keeps Valid (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> tag_effect

tag_leaf uncovered a b
tag_leaf missing a b
tag_leaf exhaustive a b c
tag_leaf usedCtor a
tag_leaf usedCtorPath a

theorem Safe.needsContextAt (n : Nat) e : Keeps Valid (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> tag_effect

tag_leaf needsContext a
tag_leaf positional a
tag_leaf derivedField a b
tag_leaf structPattern a b c d e f
tag_leaf expectedV a b c
tag_leaf pairCheckedV a b c

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
