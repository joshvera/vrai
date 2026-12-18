import Pipeline.Surface.Tr.Whole.Records.BodyReplayChain
import Pipeline.Surface.Tr.Whole.Records.BodyCollectionSlots

/-! F0019, #440. A bitvector membership scan can jump straight into
a set item. Locate it in each actual checker order, even if inference
moved a later element ahead of it. -/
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
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k,List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hit),
    Bool.false_eq_true,↓reduceIte] at body
  obtain ⟨⟨_,_⟩,_,run,done⟩ := bindRun body
  cases done
  refine Piece.same .set valid ?_ run hit
  cases w with
  | none => exact Index.Good.none
  | some t =>
    cases t <;> first
      | exact Index.Good.none
      | exact Index.Good.some (Index.Good.setTy (Index.Good.unsome good))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
