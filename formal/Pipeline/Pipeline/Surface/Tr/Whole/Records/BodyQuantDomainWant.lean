import Pipeline.Surface.Tr.Whole.Records.BodyQuantWant
import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinderPath

/-! F0019, #440. A literal domain may own the protected occurrence.
Only its siblings need separation from the observed destination. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.RecordingFrame BodyLayout BodyLayout.NamedDispatch
open BodyHistory.Slots (Focus Good)

variable {k : Focus} {d : Nat} {e : SExpr} {w : Option Check.Ty}

private theorem literalLoop {xs : List SExpr}
    (items : ∀ x ∈ xs, ∀ i t, Walks (wantPolicy k.key) k (Check.exprAt i x t)) :
    Walks (wantPolicy k.key) k (Check.sameTypeAt d xs w) := by
  cases d with
  | zero => rw [Check.sameTypeAt.eq_def]; exact Walks.failure _
  | succ d =>
    apply Walks.fromEmpty
    intro start
    have probe : ∀ x, BodyExpr.Lexical.Keeps (RecordingFrame.Prefix (wantPolicy k.key) k start)
        (Check.needsContext x) := fun _ => Walks.extend Walks.needsContext
    have item : ∀ (i : Nat) t, BodyExpr.Lexical.Keeps (RecordingFrame.Prefix (wantPolicy k.key) k start)
        (Check.exprAt d xs[i]! t) := by
      intro i t
      apply Walks.extend
      by_cases lt : i < xs.length
      · rw [getElem!_pos xs i lt]
        exact items _ (List.getElem_mem _) d t
      · rw [getElem!_neg xs i lt]
        intro s v z run
        obtain ⟨j,_,_,_,trace⟩ := BodyExpr.traceExpr run
        exact False.elim (BodyLayout.NonValue.hole.bodyImpossible trace.body)
    rw [Check.sameTypeAt.eq_def]
    dsimp only
    recording_pattern

private theorem literalCheck {p : Span → Prop} (tree : LiteralTree p e)
    (body : ∀ i, Walks (wantPolicy k.key) k (Check.exprBodyAt (i+1) e w)) :
    Walks (wantPolicy k.key) k (Check.exprAt d e w) := by
  intro b v z run active
  obtain ⟨j,_,_,eq,trace⟩ := BodyExpr.traceExpr run
  subst d
  cases j with
  | zero => have bad := trace.body; rw [Check.exprBodyAt] at bad; contradiction
  | succ j =>
    refine (body j).exprAtBy ?_ run active
    intro _ _ _ _ _ _ visit _ _ _ _ _
    obtain ⟨_,_,_,call⟩ := visit.continuation
    exact .checked call (fun ⦃_ _ _⦄ checked => tree.tables checked)

/-- Literal checks retain the active mode and registry needed by later
binders. Their own spans need no separation, even for a reused pivot. -/
theorem LiteralTree.walks {p : Span → Prop} (tree : LiteralTree p e) :
    Walks (wantPolicy k.key) k (Check.exprAt d e w) := by
  induction tree generalizing d w with
  | atom leaf h =>
    apply literalCheck (.atom leaf h)
    intro j
    cases leaf <;> apply Walks.fromEmpty <;> intro s <;> rw [Check.exprBodyAt.eq_def] <;>
      dsimp only [Expr.k,Expr.sp] <;> recording_pattern
  | set h xs each =>
    apply literalCheck (.set h xs)
    intro j
    rw [Check.exprBodyAt.eq_def]
    dsimp only [Expr.k]
    split
    · split <;> first | exact Walks.pure _ | exact Walks.failure _
    · apply Walks.bind (literalLoop (fun x h _ _ => each x h))
      rintro ⟨_,_⟩; exact Walks.pure _
  | map h left right keys values =>
    apply literalCheck (.map h left right)
    intro j
    rw [Check.exprBodyAt.eq_def]
    dsimp only [Expr.k]
    apply Walks.bind
    · apply Walks.loop
      rintro ⟨x,y⟩ mem _
      apply Walks.bind (keys _ mem)
      intro _
      apply Walks.bind (values _ mem)
      intro _; exact Walks.pure _
    intro _
    repeat' first | exact Walks.pure _ | exact Walks.failure _ | split

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
