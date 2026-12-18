import Pipeline.Surface.Tr.Whole.Records.BodyBoundDirect

/-! F0019, #440. A reference consumes the unique resolution occurrence.
Separate sibling syntax even when the enclosing expression is shared. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

namespace Lower

open BodyLimits.Occurrence

variable {x e : Expr} {err : BodyLimits.Problem}
  {sp : Span} {d : Nat}

local notation "scan" => BodyLimits.Occurrence.visit
private abbrev target (err : BodyLimits.Problem) :=
  (ordinaryName err.unit err.span).home err.unit

def Clear (err : BodyLimits.Problem) (e : Expr) : Prop :=
  ∀ d, ByRole.Room err.span (scan d (.expr e)) 1 .resolution →
    Interior ((ordinaryName err.unit err.span).home err.unit) e

theorem untouched (room : ByRole.Room err.span (scan d (.expr e)) 0 .resolution) :
    Interior (target err) e :=
  interior (child.expr (d := d) fun _ => room.none ByRole.growsVisit)

theorem siblings {α : Type} {xs : List α} {a : α} {get : α → Expr}
    (room : ByRole.Room err.span (xs.forM fun x => scan d (.expr (get x))) 1 .resolution)
    (mem : a ∈ xs) (ref : Reference err.span (get a)) (ih : Clear err (get a)) :
    ∀ y ∈ xs, Interior (target err) (get y) := by
  intro y seen
  by_cases same : a = y
  · subst y
    exact ih d (room.each (fun _ => ByRole.growsVisit) a mem)
  have paid := charged (ref.used err.unit) d
  exact untouched (ConstantRows.separateAt (f := fun x => scan d (.expr (get x)))
    (fun _ => ByRole.growsVisit) room mem
    (fun zero => Nat.not_succ_le_zero 0 (zero.bound paid)) seen same)

theorem blockCost {ss loc} (ref : Reference sp e) (d : Nat) :
    ByRole.Cost sp (scan d (.block (.mk ss e loc))) 1 .resolution := by
  cases d with
  | zero => intro a b run; contradiction
  | succ n =>
    rw [blockSites]
    exact ByRole.Cost.seq (ByRole.growsList fun _ => ByRole.growsStmt) (charged (ref.used 0) _)

theorem tailClear {ss loc} (ih : Clear err e)
    (room : ByRole.Room err.span (scan d (.block (.mk ss e loc))) 1 .resolution) :
    Interior (target err) e := by
  cases d with
  | zero => obtain ⟨_,_,run,_⟩ := room; contradiction
  | succ n =>
    rw [blockSites] at room
    exact ih n (room.split (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit).2

theorem assemble (ok : Operand (target err) e.k)
    (kids : ∀ a, Child e a → Interior (target err) a) : Interior (target err) e := by
  intro a part
  cases part with
  | here => exact ok
  | next step rest => exact kids _ step a rest

theorem Child.clean (step : Child e x) (ref : Reference err.span x) (ih : Clear err x) :
    Clear err e := by
  intro n room
  cases n with
  | zero => obtain ⟨_,_,run,_⟩ := room; contradiction
  | succ d =>
    obtain ⟨kind,pos⟩ := e
    cases step with
    | seq eq mem =>
      cases eq
      rw [BodyLimits.Occurrence.visit] at room
      have items := (room.split ByRole.growsAdd (ByRole.growsList fun _ => ByRole.growsVisit)).2
      have all := siblings (get := id) items mem ref ih
      refine assemble ?_ ?_
      · trivial
      intro y child
      cases child <;> simp_all [Expr.k]
    | arg eq mem =>
      cases eq
      rw [BodyLimits.Occurrence.visit] at room
      have items := (room.split ByRole.growsAdd (ByRole.Grows.seq ByRole.growsVisit
        (ByRole.growsList (fun a => by cases a; exact ByRole.growsVisit)))).2
      have args := (items.split ByRole.growsVisit
        (ByRole.growsList (fun a => by cases a; exact ByRole.growsVisit))).2
      have eq : (fun x : Arg => match x with | .mk _ a => scan d (.expr a)) =
          fun x => scan d (.expr x.value) := by funext a; cases a; rfl
      rename_i f xs a
      have rows : ByRole.Room err.span (xs.forM fun x => scan d (.expr x.value)) 1 .resolution := by
        rw [← eq]
        exact args
      have all := siblings (get := Arg.value) rows mem ref ih
      refine assemble ?_ ?_
      · trivial
      intro y child
      cases child <;> simp_all [Expr.k]
    | quant eq =>
      cases eq
      rw [BodyLimits.Occurrence.visit] at room
      have items := (room.split ByRole.growsAdd (ByRole.Grows.seq
        (ByRole.growsList fun _ => ByRole.growsVisit) ByRole.growsVisit)).2
      have pair := items.split (ByRole.growsList fun _ => ByRole.growsVisit) (blockCost ref d)
      apply assemble
      · intro b mem
        exact child.binder (d := d) fun _ =>
          (pair.1.each (fun _ => ByRole.growsVisit) b mem).none ByRole.growsVisit
      have tail := tailClear ih pair.2
      intro y child
      cases child <;> simp_all [Expr.k]
    | block eq | within eq =>
      cases eq
      rw [BodyLimits.Occurrence.visit] at room
      have tail := tailClear ih (room.split ByRole.growsAdd ByRole.growsVisit).2
      refine assemble ?_ ?_
      · trivial
      intro y child
      cases child <;> simp_all [Expr.k]
    | unary eq =>
      cases eq
      rw [BodyLimits.Occurrence.visit] at room
      have main := ih d (room.split ByRole.growsAdd ByRole.growsVisit).2
      refine assemble ?_ ?_
      · trivial
      intro y child
      cases child <;> simp_all [Expr.k]
    | left eq =>
      cases eq
      rw [BodyLimits.Occurrence.visit] at room
      have parts := (room.split ByRole.growsAdd
        (ByRole.Grows.seq ByRole.growsVisit ByRole.growsVisit)).2
      have pair := parts.split (charged (ref.used err.unit) d) ByRole.growsVisit
      have left := ih d pair.1
      have right := untouched (err := err) pair.2
      refine assemble ?_ ?_
      · trivial
      intro y child
      cases child <;> simp_all [Expr.k]
    | right eq =>
      cases eq
      rw [BodyLimits.Occurrence.visit] at room
      have parts := (room.split ByRole.growsAdd
        (ByRole.Grows.seq ByRole.growsVisit ByRole.growsVisit)).2
      have pair := parts.split ByRole.growsVisit (charged (ref.used err.unit) d)
      have left := untouched (err := err) pair.1
      have right := ih d pair.2
      refine assemble ?_ ?_
      · trivial
      intro y child
      cases child <;> simp_all [Expr.k]

theorem Reference.clean (ref : Reference err.span e) : Clear err e := by
  obtain ⟨a,part,hit⟩ := ref
  induction part with
  | here => exact fun _ room => hit.arguments room
  | next step rest ih => exact step.clean ⟨_,rest,hit⟩ (ih hit)

theorem Spent.noReference (paid : Spent err e)
    (room : ByRole.Room err.span (scan d (.expr e)) 1 .resolution) :
    ¬ Reference err.span e := by
  rintro ref
  obtain ⟨x,part,bad⟩ := paid
  exact bad (ref.clean d room x part)

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
