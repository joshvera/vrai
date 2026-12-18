import Pipeline.Surface.Tr.Whole.Records.BodyBoundTactic

/-! The nonrecursive checker queries leave stored endpoints unchanged.
No condition on their resolution or coercion tables is needed. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {ρ : SlotRole} {key : String} {n : FocusFor ρ} {α : Type} [Support α]
local notation "Tracks" => Keeps (Frame key n)

theorem Leaf.defOf a : Tracks (Check.defOf a) := by unfold Check.defOf; bound_leaf

theorem Leaf.showTy (t : Check.Ty) : Tracks (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> bound_leaf

theorem Leaf.bind {name ty plain} : Tracks (Check.bind name ty plain) := by
  unfold Check.bind; bound_leaf

theorem Leaf.enter : Tracks Check.enter := by
  unfold Check.enter; bound_leaf

theorem Leaf.leave : Tracks Check.leave := by
  unfold Check.leave; bound_leaf

theorem Leaf.unit : Tracks (Check.unit) := by unfold Check.unit; bound_leaf

theorem Leaf.notePat a b : Tracks (Check.notePat a b) := by unfold Check.notePat; bound_leaf

theorem Leaf.q a : Tracks (Check.q a) := by unfold Check.q; bound_leaf

theorem Leaf.scopedPath a : Tracks (Check.scopedPath a) := by unfold Check.scopedPath; bound_leaf

theorem Leaf.qualify a : Tracks (Check.qualify a) := by unfold Check.qualify; bound_leaf

theorem Leaf.showQ a : Tracks (Check.showQ a) := by unfold Check.showQ; bound_leaf

theorem Leaf.scalarType? a : Tracks (Check.scalarType? a) := by unfold Check.scalarType?; bound_leaf

theorem Leaf.bvWant a b c : Tracks (Check.bvWant a b c) := by unfold Check.bvWant; bound_leaf

theorem Leaf.structFields a : Tracks (Check.structFields a) := by unfold Check.structFields; bound_leaf

theorem Leaf.variantCtors a : Tracks (Check.variantCtors a) := by unfold Check.variantCtors; bound_leaf

theorem Leaf.defName? a : Tracks (Check.defName? a) := by unfold Check.defName?; bound_leaf

theorem Leaf.expectTy a b c : Tracks (Check.expectTy a b c) := by unfold Check.expectTy; bound_leaf

theorem Leaf.lookup a : Tracks (Check.lookup a) := by unfold Check.lookup; bound_leaf

theorem Leaf.addRef a : Tracks (Check.addRef a) := by unfold Check.addRef; bound_leaf

theorem Leaf.addStep a : Tracks (Check.addStep a) := by unfold Check.addStep; bound_leaf

theorem Leaf.text (d : Nat) (e : Expr) : Tracks (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; bound_leaf; done)
          | (simp only [Check.boundText.text]; bound_leaf)

theorem Leaf.boundText a b : Tracks (Check.boundText a b) := by unfold Check.boundText; bound_leaf

theorem Leaf.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Tracks (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> bound_leaf

theorem Leaf.finite a : Tracks (Check.finite a) := by unfold Check.finite; bound_leaf

theorem Leaf.methodKey a b c : Tracks (Check.methodKey a b c) := by unfold Check.methodKey; bound_leaf

theorem Leaf.heads a : Tracks (Check.heads a) := by unfold Check.heads; bound_leaf

theorem Leaf.uncoveredAt (n : Nat) ts rows : Tracks (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> bound_leaf

theorem Leaf.uncovered xs ys : Tracks (Check.uncovered xs ys) := by unfold Check.uncovered; bound_leaf

theorem Leaf.missing a b : Tracks (Check.missing a b) := by unfold Check.missing; bound_leaf

theorem Leaf.exhaustive a b c : Tracks (Check.exhaustive a b c) := by unfold Check.exhaustive; bound_leaf

theorem Leaf.usedCtor a : Tracks (Check.usedCtor a) := by unfold Check.usedCtor; bound_leaf

theorem Leaf.usedCtorPath a : Tracks (Check.usedCtorPath a) := by unfold Check.usedCtorPath; bound_leaf

theorem Leaf.needsContextAt (n : Nat) e : Tracks (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> bound_leaf

theorem Leaf.needsContext a : Tracks (Check.needsContext a) := by unfold Check.needsContext; bound_leaf

theorem Leaf.positional a : Tracks (Check.positional a) := by unfold Check.positional; bound_leaf

theorem Leaf.derivedField a b : Tracks (Check.derivedField a b) := by
  unfold Check.derivedField
  bound_leaf

theorem Leaf.structPattern a b c d e f : Tracks (Check.structPattern a b c d e f) := by unfold Check.structPattern; bound_leaf

theorem Leaf.resultTy a b : Tracks (Check.resultTy a b) := by unfold Check.resultTy; bound_leaf

theorem Leaf.expectedV a b c : Tracks (Check.expectedV a b c) := by
  unfold Check.expectedV; bound_leaf

theorem Leaf.pairCheckedV a b c : Tracks (Check.pairCheckedV a b c) := by unfold Check.pairCheckedV; bound_leaf

theorem Leaf.noteRes a b : Tracks (Check.noteRes a b) := by unfold Check.noteRes; bound_leaf

theorem Leaf.resultParts a : Tracks (Check.resultParts a) := by unfold Check.resultParts; bound_leaf

theorem Safe.scope {α} [Support α] {f : M α}
    (run : Safe key n f) : Safe key n (Check.scope f) := by
  unfold Check.scope
  bound_flow

theorem Safe.withBody {α} [Support α] {x} {f : M α}
    (run : Safe key n f) : Safe key n (Check.withBody x f) := by
  unfold Check.withBody
  bound_flow

theorem Safe.withSubst {α} [Support α] {x} {f : M α}
    (run : Safe key n f) : Safe key n (Check.withSubst x f) := by
  unfold Check.withSubst
  bound_flow

theorem Safe.withSelfTy {α} [Support α] {x} {f : M α}
    (run : Safe key n f) : Safe key n (Check.withSelfTy x f) := by
  unfold Check.withSelfTy
  bound_flow

theorem Safe.collect {f : M Unit}
    (run : Safe key n f) : Safe key n (Check.collect f) := by
  unfold Check.collect
  bound_flow

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
