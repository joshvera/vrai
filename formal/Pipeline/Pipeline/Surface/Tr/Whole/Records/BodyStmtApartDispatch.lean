import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartExpr

/-! F0019, #440. Dispatch checks may stamp an instance and revisit a
receiver, but the only function writes outside their children name
the explicit path or member. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open _root_.Surface.Check (St M)
open Sites
variable {r : Slot} {d : Nat} {args : List Arg}

theorem Safe.ensureMonoAt d id : Safe r (Check.ensureMonoAt d id) :=
  quiet (Calls.Setup.ensure _ _)

theorem Safe.defKey?At d ty : Safe r (Check.defKey?At d ty) :=
  quiet (Calls.Setup.receiverKey _ _)

theorem Safe.methodKey ty name v : Safe r (Check.methodKey ty name v) :=
  quiet (Calls.Setup.methodKey _ _ _)

theorem Safe.pureMethodAt d ty name : Safe r (Check.pureMethodAt d ty name) :=
  quiet (Calls.Setup.pureMethod _ _ _)

theorem selfCall {m : Ident} (values : Values r d)
    (ne : resolution m.span ≠ resolution r.sp) (room : Args r.sp args) (v key pos) :
    Safe r (Check.selfCallAt d v m key args pos) := by
  cases d with
  | zero => rw [Check.selfCallAt.eq_def]; exact failure
  | succ d =>
    have write : ∀ k, Safe r (Check.noteRes m.span (.fn k)) := fun _ => note (.inl ne)
    have check : ∀ ps name sp, Safe r (Check.callArgsAt d args ps name sp) :=
      fun _ _ _ => actuals values.prev room
    rw [Check.selfCallAt.eq_def]
    dsimp only
    check_apart

set_option maxHeartbeats 1400000 in
theorem method {x m pos} (values : Values r d)
    (room : Clear r.sp (.expr (.mk (.method x m args) pos))) :
    Safe r (Check.methodExprAt d x m args pos) := by
  cases d with
  | zero => rw [Check.methodExprAt.eq_def]; exact failure
  | succ d =>
    obtain ⟨recv,ne,a⟩ := methodParts room
    have check : ∀ ps name sp, Safe r (Check.callArgsAt d args ps name sp) :=
      fun _ _ _ => actuals values.prev a
    have write : ∀ k, Safe r (Check.noteRes m.span (.fn k)) := fun _ => note (.inl ne)
    have first : ∀ n x xs w, args = .mk n x :: xs → Safe r (Check.exprAt d x w) := by
      intro n x xs w eq
      exact values.prev.here _ _ (a n x (by rw [eq]; exact .head _))
    have invoke := selfCall (m := m) values.prev ne a
    rw [Check.methodExprAt.eq_def]
    apply seq (values.prev.here _ _ recv)
    intro v
    check_apart

set_option maxHeartbeats 1600000 in
private theorem intrinsic {args : List Arg} (values : Values r d)
    (room : Args r.sp args) (p : Path) (w pos)
    (off : resolution p.span ≠ resolution r.sp) (loc : Span) :
    Safe r (Check.callExprAt (d+1) (.mk (.path p) loc) args w pos) := by
  have check : ∀ ps name sp, Safe r (Check.callArgsAt d args ps name sp) :=
    fun _ _ _ => actuals values room
  have write : ∀ res, Safe r (Check.noteRes p.span res) := fun _ => note (.inl off)
  have first : ∀ n x xs w, args = .mk n x :: xs → Safe r (Check.exprAt d x w) := by
    intro n x xs w eq
    exact values.here _ _ (room n x (by rw [eq]; exact .head _))
  have second : ∀ a n x xs w, args = a :: .mk n x :: xs → Safe r (Check.exprAt d x w) := by
    intro a n x xs w eq
    exact values.here _ _ (room n x (by rw [eq]; exact .tail _ (.head _)))
  have act : ∀ n x xs, args = .mk n x :: xs → Safe r (Check.actionCallAt d x) := by
    intro n x xs eq
    exact action values (room n x (by rw [eq]; exact .head _))
  rw [Check.callExprAt.eq_def]
  dsimp only [Expr.k]
  check_apart

theorem call {f w pos} (values : Values r d)
    (room : Clear r.sp (.expr (.mk (.call f args) pos))) :
    Safe r (Check.callExprAt d f args w pos) := by
  cases d with
  | zero => rw [Check.callExprAt.eq_def]; exact failure
  | succ d =>
    obtain ⟨fn,a⟩ := callParts room
    have check : ∀ ps name sp, Safe r (Check.callArgsAt d args ps name sp) :=
      fun _ _ _ => actuals values.prev a
    obtain ⟨kind,loc⟩ := f
    cases kind
    case path p => exact intrinsic values.prev a p _ _ (pathSpan fn) _
    case genericPath p ts mem =>
      obtain ⟨off,children⟩ := genericParts fn
      have inst : ∀ key pos, Safe r (Check.instGenericAt d key ts pos) := by
        intro key pos
        apply generic
        intro x m i le
        obtain ⟨_,h⟩ := children x m
        exact ty (values.prev.down le) h
      have write : ∀ res, Safe r (Check.noteRes p.span res) := fun _ => note (.inl off)
      cases mem <;> rw [Check.callExprAt.eq_def] <;> dsimp only [Expr.k] <;> check_apart
    all_goals rw [Check.callExprAt.eq_def]; exact failure

def Remaining : ExprKind → Prop
  | .mapOf .. | .struct ..
  | .binary .. | .if_ .. | .match_ .. | .guardedMatch .. => True
  | _ => False

theorem dispatch {x : Expr} {w} (values : Values r d)
    (room : Clear r.sp (.expr x)) (done : ¬ Remaining x.k) :
    Safe r (Check.exprBodyAt (d+1) x w) := by
  obtain ⟨kind,pos⟩ := x
  cases kind
  case call => rw [Check.exprBodyAt.eq_def]; exact call values room
  case method => rw [Check.exprBodyAt.eq_def]; exact method values room
  all_goals first | exact False.elim (done trivial) | exact simple values room (fun h => False.elim h)

def BodyWrite (r : Slot) : Prop :=
  ∃ x d w a raw b, Clear r.sp (.expr x) ∧ Values r d ∧ Bodies r (d+1) ∧ Remaining x.k ∧
    (Check.exprBodyAt (d+1) x w).run a = .ok (raw,b) ∧ ¬ r.hit a ∧ r.hit b

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
