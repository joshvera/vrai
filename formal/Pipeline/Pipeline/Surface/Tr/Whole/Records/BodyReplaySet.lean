import Pipeline.Surface.Tr.Whole.Records.BodyReplayChain
import Pipeline.Surface.Tr.Whole.Records.BodyCollectionSlots

/-! F0019, #440. Locate a collection item in each checker order,
even when inference moved a later element ahead of it. Map keys and
values occupy distinct positions in the same traversal. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open Operand

variable {b a u z : St} {xs ys ls rs : List Expr} {x : Expr}
  {kind : ExprKind} {s : Span}

theorem Slice.item (form : Elements kind xs) (valid : Index.State (Index.extent b) b)
    (perm : xs.Perm (ls ++ x :: rs)) (pre : Order b ls a) (post : Order u rs z) :
    Slice b z (.mk kind s) a u x := by
  have mode := PathVisit.inactiveOwner (b := b) (z := a) fun {_} off h =>
    pre.safe (fun _ _ => Or.inr (fun on => (off on).elim)) h
  refine ⟨pre.progress,post.progress.during,mode,pre.indices valid,?_⟩
  intro y cost
  obtain ⟨whole,proper,cut⟩ := form.isolate (s := s) (y := y) perm cost
  refine ⟨whole,proper,?_⟩
  intro m room
  obtain ⟨here,away⟩ := cut m room
  exact ⟨here,fun eq => ⟨pre.safe (away eq).1,post.safe (away eq).2⟩⟩

theorem Piece.item (form : Elements kind xs) (valid : Index.State (Index.extent b) b)
    (perm : xs.Perm ys) (order : Order b ys z) (hit : x ∈ xs) :
    Piece b z (.mk kind s) x := by
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp hit)
  obtain ⟨_,_,_,_,_,pre,run,dest,post⟩ := order.select
  exact .full (Slice.item form valid perm pre post) run dest

theorem searchFrame (path : Same.Search b a) : Arguments.Frame b a := by
  induction path with
  | nil => exact .refl _
  | @cons _ _ _ e _ read _ ih =>
    exact (Arguments.frame (Pass.Safe.needsContext e) (fun {_} => Slots.Safe.needsContext e) read).trans ih

theorem Piece.same {d want result} (form : Elements kind xs)
    (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) want)
    (run : (Check.sameTypeAt d xs want).run b = .ok (result,z)) (hit : x ∈ xs) :
    Piece b z (.mk kind s) x := by
  obtain ⟨_,_,pre,perm,order⟩ := Same.ordered valid dest run
  exact (Piece.item form (pre.indices valid) perm order hit).after (searchFrame pre)

theorem CheckedPiece.setItem (hit : x ∈ xs) : CheckedPiece (.mk (.set xs) s) x := by
  intro d b v w z valid good body
  obtain ⟨_,_,dest,run⟩ := Same.setRun hit good body
  exact Piece.same .set valid dest run hit

theorem CheckedPiece.item (form : Elements kind xs) (hit : x ∈ xs) :
    CheckedPiece (.mk kind s) x := by
  cases form with
  | set => exact CheckedPiece.setItem hit
  | seq =>
    intro d b v w z valid good body
    obtain ⟨_,_,dest,run⟩ := Same.seqRun hit good body
    exact Piece.same .seq valid dest run hit
  | tuple =>
    intro d b v w z valid good body
    exact Piece.item .tuple valid (.refl _) (Tuple.order valid good body) hit
  | map =>
    intro d b v w z valid good body
    exact Piece.item .map valid (.refl _) (Map.order valid good body) hit

variable {c : BodyLimits.ScanCx} {lit : CollectionLiteral} {i n k j : Nat}
  {child leaf : Child} {err : BodyLimits.Problem}

/-- Ordinary collection scans and the bitvector membership shortcut
both lead to an actual visit of the same source item on each pass. -/
theorem Replayed.item (twice : Replayed c (.mk lit.kind s))
    (entry : lit.Entry c n child) (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    ∃ e f, Replayed c e ∧ ChildPath k (.job c f (.value e)) j leaf := by
  obtain ⟨_,_,_,form,hit,rest⟩ := entry.position path gap
  exact ⟨_,_,twice.child (CheckedPiece.item form hit),rest⟩

theorem Replayed.collectionPath {g m} (twice : Replayed c (.mk lit.kind s))
    (hc : Check.checkModel g m true = .ok c.st)
    (path : ChildPath i (.job c n (.value (.mk lit.kind s))) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ∃ k f y, k < i ∧ Replayed c y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  cases path with
  | here => exact False.elim ((twice.atFrontier hc gap bad).noLiteral gap)
  | down edge rest =>
    obtain ⟨rfl,entry⟩ := CollectionLiteral.next edge
    obtain ⟨_,_,child,tail⟩ := twice.item entry rest gap
    exact ⟨_,_,_,Nat.lt_succ_self _,child,tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
