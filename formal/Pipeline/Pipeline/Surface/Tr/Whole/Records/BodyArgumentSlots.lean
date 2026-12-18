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

/-- Isolate an argument interval even when the checker probes it as
an action. Only its siblings and the callee precede or follow it. -/
theorem region {full : Bool} {head : Nat → Collect} {ls rs : List Expr} {u : St}
    (reg : Region c b z (.mk kind s) full)
    (form : ∀ m, walk (m+1) (.expr (.mk kind s)) = (do
      BodyLimits.Occurrence.add .expression s
      head m
      (values args).forM fun e => walk m (.expr e)))
    (grow : ∀ {sp} m, Grows sp (head m))
    (eq : values args = ls ++ e :: rs)
    (valid : Index.State (Index.extent a) a)
    (pre : Pass.Progress true b a) (post : Pass.Progress true u z)
    (before : ∀ {k : Focus} {m}, child k (head m) → Good k ls → State k b → State k a)
    (after : ∀ {k : Focus}, Good k rs → State k u → State k z) :
    Region c a u e true := by
  refine ⟨reg.registry,reg.ready,valid,pre.cur.trans reg.home,post.during.trans reg.tables,?_⟩
  intro y t site _
  have perm : (values args).Perm (e :: (ls ++ rs)) := eq.symm ▸ List.perm_middle
  have cut := fun m => focusItem (f := fun x => walk m (.expr x)) perm
    (fun _ => growsVisit) (site.cost m)
  apply reg.keep
  · refine ⟨site.later.trans post.during,?_,?_⟩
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
      have prior := before (k := k) (m := m) (fun _ => front.none (grow m)) (fun x i =>
        child.expr (d := m) fun _ => away x (List.mem_append_left _ i)) h
      obtain ⟨held,snap⟩ := site.protect prior (pre.record.trans active) here
      exact ⟨after (fun x i => child.expr (d := m)
        fun _ => away x (List.mem_append_right _ i)) held,snap⟩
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

theorem recorded {full : Bool} {head : Nat → Collect}
    (reg : Region c b z (.mk kind s) full)
    (form : ∀ m, walk (m+1) (.expr (.mk kind s)) = (do
      BodyLimits.Occurrence.add .expression s
      head m
      (values args).forM fun e => walk m (.expr e)))
    (grow : ∀ {sp} m, Grows sp (head m))
    (earlier : Pass.Progress true b a)
    (keep : ∀ {k : Focus} {m}, child k (head m) → State k b → State k a)
    (trace : Trace args a z) (hit : Arg.mk name e ∈ args) : ValueRecording c e := by
  obtain ⟨_,_,start,valid,order,finish⟩ := trace
  have member : e ∈ values args := List.mem_map.mpr ⟨_,hit,rfl⟩
  obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp member
  rw [eq] at order
  obtain ⟨_,_,_,_,_,pre,run,dest,post⟩ := order.select
  refine Region.checked ?_ run dest
  refine region reg form (fun {_} => grow) eq (pre.indices valid)
    (earlier.trans (start.progress.trans pre.progress)) (post.progress.trans finish.progress) ?_ ?_
  · intro k m clean left h
    exact pre.safe left (start.safe (keep clean h))
  · intro k right h
    exact finish.safe (post.safe right h)

theorem fromMethod {full : Bool} {d v}
    (reg : Region c b z (.mk (.method x f args) s) full)
    (run : (Check.exprAt d x none).run b = .ok (v,a))
    (trace : Trace args a z) (hit : Arg.mk name e ∈ args) : ValueRecording c e := by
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

theorem methodArgument (ok : ValueRecording c (.mk (.method x f args) s))
    (hit : Arg.mk name e ∈ args) : ValueRecording c e := by
  obtain ⟨d,_,_,_,_,body,_,reg⟩ := Region.body ok
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [_root_.Surface.Expr.k] at body
  cases d with
  | zero => rw [Check.methodExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,_,run,trace⟩ := method body reg.valid
    exact fromMethod reg run trace hit

variable {p : _root_.Surface.Path} {sp : Span}

theorem namedArgument (ok : ValueRecording c (.mk (.call (.mk (.path p) sp) args) s))
    (enabled : Check.pathText p ≠ "enabled") (steps : Check.pathText p ≠ "steps_to")
    (hit : Arg.mk name e ∈ args) : ValueRecording c e := by
  obtain ⟨d,_,_,_,_,body,good,reg⟩ := Region.body ok
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [_root_.Surface.Expr.k] at body
  cases d with
  | zero => rw [Check.callExprAt] at body; contradiction
  | succ d =>
    have trace := named (d := d) (args := args) (sp := sp) (s := s) enabled steps good
      (Index.Extent.refl _) reg.valid body
    refine recorded (head := fun m => walk m (.expr (.mk (.path p) sp))) reg ?_
      (fun _ => growsVisit) (.refl _) (fun _ h => h) trace hit
    intro m
    rw [BodyLimits.Occurrence.visit]
    dsimp only
    rw [← walks]
    rfl

theorem edgeOf {i k n child}
    (enabled : Check.pathText p ≠ "enabled") (steps : Check.pathText p ≠ "steps_to")
    (edge : ChildEdge i (.job c n (.value (.mk (.call (.mk (.path p) sp) args) s))) k child) :
    i = k+1 ∧ Requirements.NamedChild c p args child := by
  generalize eq : ExprKind.call (.mk (.path p) sp) args = kind at edge
  cases edge with
  | compound _ need _ =>
    cases eq
    exact ⟨rfl,Requirements.callChildren
       (n := valueBudget c n s) (s := s) (sp := sp) enabled steps need⟩
  | branch other | operand other | path other => cases other <;> contradiction
  | entry =>
    rename_i lit _
    cases lit with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction
  | member | record => contradiction

end Arguments

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
