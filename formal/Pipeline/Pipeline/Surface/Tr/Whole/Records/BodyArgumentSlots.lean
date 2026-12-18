import Pipeline.Surface.Tr.Whole.Records.BodyArgumentOrder

/-! F0019, #440. Locate an actual in the source walk and protect its
recording through the checker visits before and after it. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (Collect)
open Operand
local notation "walk" => BodyLimits.Occurrence.visit

namespace Arguments
variable {c : ScanCx} {b a z : St} {args : List Arg} {name : Option Ident}
  {e x : Expr} {s : Span} {kind : ExprKind} {f : Ident}

theorem walks {m : Nat} :
    (args.forM fun (.mk _ e) => walk m (.expr e)) =
      ((values args).forM fun e => walk m (.expr e)) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    obtain ⟨_,e⟩ := a
    exact congrArg (fun rest => walk m (.expr e) >>= fun _ => rest) ih

theorem recorded {head : Nat → Collect}
    (reg : Region c b z (.mk kind s) false)
    (form : ∀ m, walk (m+1) (.expr (.mk kind s)) = (do
      BodyLimits.Occurrence.add .expression s
      head m
      (values args).forM fun e => walk m (.expr e)))
    (grow : ∀ {sp} m, Grows sp (head m))
    (earlier : Pass.Progress true b a)
    (keep : ∀ {k m}, child k (head m) → State k b → State k a)
    (trace : Trace args a z) (hit : Arg.mk name e ∈ args) : ValueRecording c e := by
  obtain ⟨_,_,start,valid,order,finish⟩ := trace
  have member : e ∈ values args := List.mem_map.mpr ⟨_,hit,rfl⟩
  obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp member
  rw [eq] at order
  obtain ⟨_,_,_,_,_,pre,run,dest,post⟩ := order.select
  refine Region.checked ?_ run dest
  refine ⟨reg.registry,reg.ready,pre.indices valid,
    (earlier.trans (start.progress.trans pre.progress)).cur.trans reg.home,
    (post.progress.trans finish.progress).during.trans reg.tables,?_⟩
  intro y t site _
  have perm : (values args).Perm (e :: (ls ++ rs)) := eq.symm ▸ List.perm_middle
  have cut := fun m => focusItem (f := fun x => walk m (.expr x)) perm
    (fun _ => growsVisit) (site.cost m)
  apply reg.keep
  · constructor
    · intro m
      cases m with
      | zero => intro _ _ bad; contradiction
      | succ m => rw [form]; exact Cost.seq growsAdd (Cost.seq (grow m) (cut m).1)
    intro mode m k h active room
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [form] at room
      have rest := (room.split growsAdd (Cost.seq (grow m) (cut m).1)).2
      obtain ⟨front,items⟩ := rest.split (grow m) (cut m).1
      obtain ⟨here,away⟩ := (cut m).2 items
      have first := start.safe (keep (m := m) (fun _ => front.none (grow m)) h)
      have before := pre.safe (fun x i => child.expr (d := m)
        fun _ => away x (List.mem_append_left _ i)) first
      have prefixDone := earlier.trans (start.progress.trans pre.progress)
      obtain ⟨held,snap⟩ := site.protect before (prefixDone.record.trans active) here
      exact ⟨finish.safe (post.safe (fun x i => child.expr (d := m)
        fun _ => away x (List.mem_append_right _ i)) held),snap⟩
  · intro _ m room same
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [form] at room
      obtain ⟨before,_,hit,apart⟩ :=
        (room.split growsAdd (Cost.seq (grow m) (cut m).1)).1.none growsAdd
      cases hit
      change s = y.sp at same
      rw [same] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart

theorem methodArgument (ok : ValueRecording c (.mk (.method x f args) s))
    (hit : Arg.mk name e ∈ args) : ValueRecording c e := by
  obtain ⟨d,_,_,_,_,body,_,reg⟩ := Region.body ok
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [_root_.Surface.Expr.k] at body
  cases d with
  | zero => rw [Check.methodExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,_,run,trace⟩ := method body reg.valid
    have recv := interval run Index.Good.none
    refine recorded (head := fun m => do
        walk m (.expr x)
        BodyLimits.Occurrence.add .resolution f.span)
      reg ?_ (fun _ => Grows.seq growsVisit growsAdd) recv.progress ?_ trace hit
    · intro m
      rw [BodyLimits.Occurrence.visit]
      dsimp only
      rw [bind_assoc,← walks]
      rfl
    · intro k m away
      exact recv.safe (away.split growsVisit growsAdd).1.expr

end Arguments

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
