import Pipeline.Surface.Tr.Whole.Records.BodyNameRecord

/-! F0019, #440. Track the receiver and each actual through the
dispatch write. The same name is protected before and after the
selected argument, including a generic head's type arguments. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (Collect add)
open Operand Arguments
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z : St} {e x : Expr} {sp s loc : Span} {kind : ExprKind}
  {args : List Arg} {name : Option Ident} {f : Ident} {p : _root_.Surface.Path}
  {ts : List TypeExpr} {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

/-- The argument list is visited in source order. Isolate one child
once, so the type and resolution proofs use identical endpoints. -/
theorem NamePiece.argument {head : Nat → Collect}
    (form : ∀ m, walk (m+1) (.expr (.mk kind s)) = (do
      add .expression s
      head m
      (values args).forM fun e => walk m (.expr e)))
    (grow : ∀ {pos r} m, ByRole.Grows pos (head m) r)
    (earlier : Pass.Progress true b a)
    (keep : ∀ {names} {k : FocusAt names} {m}, child k (head m) → State k b → State k a)
    (apart : ∀ {k : FocusAt true} {m}, child k (head m) → k.named loc)
    (trace : TraceAt loc args a z) (hit : Arg.mk name e ∈ args) :
    NamePiece b z (.mk kind s) e := by
  obtain ⟨_,_,start,valid,order,finish⟩ := trace
  have member : e ∈ values args := List.mem_map.mpr ⟨_,hit,rfl⟩
  obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp member
  rw [eq] at order
  obtain ⟨_,_,_,_,_,pre,run,dest,post⟩ := order.select
  have types := Arguments.window form (fun m => grow (r := .expression) m) eq (pre.indices valid)
    (earlier.trans (start.progress.trans pre.progress)) (post.progress.trans finish.progress)
    (fun clean left h => pre.safe left (start.types.safe (keep clean h)))
    (fun right h => finish.types.safe (post.safe right h))
  refine NamePiece.full ⟨types.slice,?_⟩ run dest
  intro pos site
  have perm : (values args).Perm (e :: (ls ++ rs)) := eq.symm ▸ List.perm_middle
  have cut := fun m => focusByRole (f := fun x => walk m (.expr x)) perm
    (fun _ => ByRole.growsVisit) (site.cost m)
  constructor
  · intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      rw [form]
      exact ByRole.Cost.seq ByRole.growsAdd (ByRole.Cost.seq (grow m) (cut m).1)
  intro k n same room state
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [form] at room
    have rest := (room.split ByRole.growsAdd (ByRole.Cost.seq (grow m) (cut m).1)).2
    obtain ⟨front,items⟩ := rest.split (grow m) (cut m).1
    obtain ⟨here,away⟩ := (cut m).2 items
    have clean : child k (head m) := by
      intro _; rw [same]; exact front.none (grow m)
    have free := apart clean
    rw [← same] at away
    have left : Good k ls := fun y i => Slots.child.expr (d := m)
      fun _ => away y (List.mem_append_left _ i)
    have right : Good k rs := fun y i => Slots.child.expr (d := m)
      fun _ => away y (List.mem_append_right _ i)
    have beginArg := orderNames pre left (start.safe free (keep clean state))
    exact finish.safe free (orderNames post right (site.keep same here beginArg))

/-- A method can consume the receiver itself, or jump directly to
a range endpoint. Keep the receiver's complete visit in either case. -/
theorem NamePiece.receiver (valid : Index.State (Index.extent b) b)
    (run : (Check.exprAt d x none).run b = .ok (v,a)) (trace : TraceAt f.span args a z) :
    NamePiece b z (.mk (.method x f args) s) x := by
  obtain ⟨_,_,first,_,order,last⟩ := trace
  have later := first.progress.trans (order.progress.trans last.progress)
  have types := MethodVisit.receiverWindow (x := x) (f := f) (s := s) (args := args) valid
    later.during (by
      intro k good state
      refine last.types.safe (order.safe ?_ (first.types.safe state))
      intro y mem
      obtain ⟨⟨id,e⟩,hit,rfl⟩ := List.mem_map.mp mem
      exact good _ hit)
  refine NamePiece.full ⟨types.slice,?_⟩ run Index.Good.none
  intro pos site
  have form (m) : walk (m+1) (.expr (.mk (.method x f args) s)) = (do
      add .expression s
      walk m (.expr x)
      add .resolution f.span
      (values args).forM fun e => walk m (.expr e)) := by
    rw [BodyLimits.Occurrence.visit]
    dsimp only
    rw [← Arguments.walks]
    rfl
  have grow (m) : ByRole.Grows pos ((values args).forM fun e => walk m (.expr e)) .resolution :=
    ByRole.growsList (fun _ => ByRole.growsVisit)
  constructor
  · intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      rw [form]
      exact ByRole.Cost.seq ByRole.growsAdd
        (ByRole.Cost.seq (site.cost m) (ByRole.Cost.seq ByRole.growsAdd (grow m)))
  intro k n same room state
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [form] at room
    have rest := ByRole.Cost.seq (ByRole.growsAdd (t := f.span) (r := .resolution)) (grow m)
    obtain ⟨here,away⟩ := (room.split ByRole.growsAdd
      (ByRole.Cost.seq (site.cost m) rest)).2.split (site.cost m) rest
    have clean : child k (do
        add .resolution f.span
        (values args).forM fun e => walk m (.expr e)) := by
      intro _; rw [same]; exact away.none rest
    obtain ⟨path,items⟩ := clean.split ByRole.growsAdd (ByRole.growsList fun _ => ByRole.growsVisit)
    have ok : Good k (values args) :=
      fun y mem => (items.each (fun _ => ByRole.growsVisit) y mem).expr
    exact last.safe path.name (orderNames order ok (first.safe path.name (site.keep same here state)))

theorem ChildVisit.receiver : ChildVisit (.mk (.method x f args) s) x := by
  intro d b v w z valid _ body
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.methodExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,_,run,trace⟩ := Arguments.methodAt body valid
    exact NamePiece.receiver valid run trace

theorem ChildVisit.methodArgument (hit : Arg.mk name e ∈ args) :
    ChildVisit (.mk (.method x f args) s) e := by
  intro d b v w z valid _ body
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.methodExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,_,run,trace⟩ := Arguments.methodAt body valid
    refine NamePiece.argument (head := fun m => do
        walk m (.expr x)
        add .resolution f.span) ?_
      (fun _ => ByRole.Grows.seq ByRole.growsVisit ByRole.growsAdd)
      (Operand.interval run Index.Good.none).progress ?_ ?_ trace hit
    · intro m
      rw [BodyLimits.Occurrence.visit]
      dsimp only
      rw [bind_assoc,← Arguments.walks]
      rfl
    · intro names k m clean state
      have ok := (clean.split ByRole.growsVisit ByRole.growsAdd).1.expr
      exact ((Slots.step d).exprAt _ _ ok state run).1
    exact fun clean => (clean.split ByRole.growsVisit ByRole.growsAdd).2.name

theorem ChildVisit.namedArgument (enabled : Check.pathText p ≠ "enabled")
    (steps : Check.pathText p ≠ "steps_to") (hit : Arg.mk name e ∈ args) :
    ChildVisit (.mk (.call (.mk (.path p) sp) args) s) e := by
  intro d b v w z valid good body
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.callExprAt] at body; contradiction
  | succ d =>
    have trace := Arguments.namedAt (d := d) (args := args) (sp := sp) (s := s) enabled steps good
      (Index.Extent.refl _) valid body
    refine NamePiece.argument (head := fun m => walk m (.expr (.mk (.path p) sp))) ?_
      (fun _ => ByRole.growsVisit) (.refl _) (fun _ h => h) (fun h => h.expr.ofExpr) trace hit
    intro m
    rw [BodyLimits.Occurrence.visit]
    dsimp only
    rw [← Arguments.walks]
    rfl

theorem ChildVisit.specializedArgument {mem} (hit : Arg.mk name e ∈ args) :
    ChildVisit (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s) e := by
  intro d b v w z valid _ body
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.callExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,pre,protect,trace⟩ := Arguments.genericAt body valid
    refine NamePiece.argument (head := fun m => walk m (.expr (.mk (.genericPath p ts (some mem)) sp))) ?_
      (fun _ => ByRole.growsVisit) pre (fun h => protect h.expr.ofExpr.2)
      (fun h => h.expr.ofExpr.1) trace hit
    intro m
    rw [BodyLimits.Occurrence.visit]
    dsimp only
    rw [← Arguments.walks]
    rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
