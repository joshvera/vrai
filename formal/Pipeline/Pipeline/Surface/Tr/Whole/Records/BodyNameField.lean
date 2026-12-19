import Pipeline.Surface.Tr.Whole.Records.BodyNameProbe

/-! F0019, #440. The receiver visit precedes derived-field resolution.
Separate its name budget from the identifier on the right of the dot. -/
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


theorem NameSlice.field (valid : Index.State (Index.extent b) b)
    (later : Pass.During u z)
    (safe : ∀ {names} {k : FocusAt names}, k.named f.span → State k u → State k z) :
    NameSlice b z (.mk (.field x f) s) b u x := by
  refine ⟨⟨.refl _,later,rfl,valid,?_⟩,?_⟩
  · intro y cost
    refine ⟨?_,?_,?_⟩
    · intro m
      cases m with
      | zero => intro _ _ bad; contradiction
      | succ m =>
        rw [BodyLimits.Occurrence.visit]
        exact Cost.seq growsAdd (Cost.seq (cost m) growsAdd)
    · intro m room eq
      cases m with
      | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
      | succ m =>
        rw [BodyLimits.Occurrence.visit] at room
        obtain ⟨before,_,hit,apart⟩ :=
          (room.split growsAdd (Cost.seq (cost m) growsAdd)).1.none growsAdd
        cases hit
        change s = y.sp at eq
        rw [eq] at apart
        change (pin y.sp :: before).count (pin y.sp) = _ at apart
        simp at apart
    intro m room
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit] at room
      have both := (room.split growsAdd (Cost.seq (cost m) growsAdd)).2
      exact ⟨⟨_,(both.split (cost m) growsAdd).1⟩,fun _ => ⟨id,safe (by trivial)⟩⟩
  intro pos site
  constructor
  · intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit]
      exact ByRole.Cost.seq ByRole.growsAdd (ByRole.Cost.seq (site.cost m) ByRole.growsAdd)
  intro k n same room state
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [BodyLimits.Occurrence.visit] at room
    obtain ⟨here,away⟩ := (room.split ByRole.growsAdd
      (ByRole.Cost.seq (site.cost m) ByRole.growsAdd)).2.split (site.cost m) ByRole.growsAdd
    have clean : child k (add .resolution f.span) := by
      intro _
      rw [same]
      exact away.none ByRole.growsAdd
    exact safe clean.name (site.keep same here state)

theorem ChildVisit.field : ChildVisit (.mk (.field x f) s) x := by
  intro d b v w z valid _ body
  obtain ⟨_,_,first,later,safe⟩ := FieldVisit.checkAt body
  exact NamePiece.full (NameSlice.field valid later safe) first Index.Good.none

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
