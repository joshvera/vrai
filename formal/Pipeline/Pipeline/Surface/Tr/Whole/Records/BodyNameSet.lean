import Pipeline.Surface.Tr.Whole.Records.BodyNameDescent

/-! F0019, #440. Track the name slot through the collection traversal
selected by the checker, including a reordered head and map entries. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open StatementSlot
open Operand (Single Pair)
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z h t : St} {e x y l r : Expr} {sp s : Span} {kind : ExprKind}
  {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

open Operand
variable {xs ys ls rs : List Expr}

theorem orderNames {k : FocusAt true} (order : Order b xs z)
    (ok : Good k xs) : State k b → State k z := by
  induction order with
  | nil => exact id
  | cons run dest _ ih =>
    exact ih (fun _ mem => ok _ (.tail _ mem)) ∘ (Sibling.full run dest).safe (ok _ (.head _))

theorem NameSlice.item (form : Elements kind xs) (valid : Index.State (Index.extent b) b)
    (perm : xs.Perm (ls ++ x :: rs)) (pre : Order b ls a) (post : Order u rs z) :
    NameSlice b z (.mk kind s) a u x := by
  refine ⟨Slice.item form valid perm pre post,?_⟩
  intro pos site
  have order : xs.Perm (x :: (ls ++ rs)) := perm.trans List.perm_middle
  have cut := fun m => Operand.focusByRole (f := fun t => walk m (.expr t)) order
    (fun _ => ByRole.growsVisit) (site.cost m)
  constructor
  · intro n
    cases n with
    | zero => intro _ _ h; contradiction
    | succ m => rw [form.walks]; exact ByRole.Cost.seq ByRole.growsAdd (cut m).1
  intro k n eq room start
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [form.walks] at room
    obtain ⟨here,away⟩ := (cut m).2 (room.split ByRole.growsAdd (cut m).1).2
    rw [← eq] at away
    have before : Good k ls := fun t hit => Slots.child.expr (d := m)
      fun _ => away t (List.mem_append_left _ hit)
    have after : Good k rs := fun t hit => Slots.child.expr (d := m)
      fun _ => away t (List.mem_append_right _ hit)
    exact orderNames post after (site.keep eq here (orderNames pre before start))

theorem NamePiece.item (form : Elements kind xs) (valid : Index.State (Index.extent b) b)
    (perm : xs.Perm ys) (order : Order b ys z) (hit : x ∈ xs) :
    NamePiece b z (.mk kind s) x := by
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp hit)
  obtain ⟨_,_,_,_,_,pre,run,dest,post⟩ := order.select
  exact .full (NameSlice.item form valid perm pre post) run dest

theorem NamePiece.same {want result} (form : Elements kind xs)
    (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) want)
    (run : (Check.sameTypeAt d xs want).run b = .ok (result,z)) (hit : x ∈ xs) :
    NamePiece b z (.mk kind s) x := by
  obtain ⟨_,_,pre,perm,order⟩ := Same.ordered valid dest run
  apply (NamePiece.item form (pre.indices valid) perm order hit).after
  clear run perm order valid dest
  induction pre with
  | nil => exact ⟨.refl _,fun h => h⟩
  | @cons _ _ _ e _ read _ ih =>
    exact (quiet (Pass.Safe.needsContext e) (fun {_ _} => Slots.Safe.needsContext e) read).trans ih

theorem ChildVisit.item (form : Elements kind xs) (hit : x ∈ xs) :
    ChildVisit (.mk kind s) x := by
  intro d b v w z valid good body
  cases form with
  | set =>
    obtain ⟨_,_,dest,run⟩ := Same.setRun hit good body
    exact NamePiece.same .set valid dest run hit
  | seq =>
    obtain ⟨_,_,dest,run⟩ := Same.seqRun hit good body
    exact NamePiece.same .seq valid dest run hit
  | tuple => exact NamePiece.item .tuple valid (.refl _) (Tuple.order valid good body) hit
  | map => exact NamePiece.item .map valid (.refl _) (Map.order valid good body) hit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
