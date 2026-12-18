import Pipeline.Surface.Tr.Whole.Records.BodyArmSlots

/-! F0019, #440. Both direct and derived field access visit the
receiver before any field resolution is recorded. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
namespace FieldVisit
variable {b z : St} {c : ScanCx} {x : Expr} {f : Ident} {s : Span}
    {d : Nat} {w : Option Check.Ty} {v : V}

private theorem splitRun {pos : Span} {p : M V} {g : V → M V}
    (ok : (p >>= g).run b = .ok (v,z))
    (early : ∀ a, Pass.Safe (g a)) (later : ∀ {names} {k : FocusAt names} a, k.named pos → Slots.Safe k (g a)) :
    ∃ a u, p.run b = .ok (a,u) ∧ Pass.During u z ∧
      ∀ {names} {k : FocusAt names}, k.named pos → State k u → State k z := by
  obtain ⟨_,_,first,rest⟩ := bindRun ok
  exact ⟨_,_,first,((early _).progress (b := true) rest).during,fun clear h => (later _ clear h rest).1⟩

theorem checkAt (ok : (Check.exprBodyAt (d+1) (.mk (.field x f) s) w).run b = .ok (v,z)) :
    ∃ a u, (Check.exprAt d x none).run b = .ok (a,u) ∧ Pass.During u z ∧
      ∀ {names} {k : FocusAt names}, k.named f.span → State k u → State k z := by
  rw [Check.exprBodyAt.eq_def] at ok
  dsimp only [_root_.Surface.Expr.k] at ok
  refine splitRun (pos := f.span) ok ?_ ?_
  · intro a; checker_effect
  intro names k a clear
  checker_slots

theorem check (ok : (Check.exprBodyAt (d+1) (.mk (.field x f) s) w).run b = .ok (v,z)) :
    ∃ a u, (Check.exprAt d x none).run b = .ok (a,u) ∧ Pass.During u z ∧
      ∀ {k : Focus}, State k u → State k z := by
  obtain ⟨_,_,first,later,safe⟩ := checkAt ok
  exact ⟨_,_,first,later,fun h => safe (by trivial) h⟩

local notation "walk" => BodyLimits.Occurrence.visit

theorem receiver (ok : ValueRecording c (.mk (.field x f) s)) : ValueRecording c x := by
  obtain ⟨_,_,_,_,_,run,_,reg⟩ := Operand.Region.body ok
  obtain ⟨_,_,first,later,safe⟩ := check run
  refine Operand.Region.checked ?_ first Index.Good.none
  refine ⟨reg.registry,reg.ready,reg.valid,reg.home,later.trans reg.tables,?_⟩
  intro y u site _
  apply reg.keep
  · refine ⟨site.later.trans later,?_,?_⟩
    · intro m
      cases m with
      | zero => intro _ _ bad; contradiction
      | succ m =>
        rw [BodyLimits.Occurrence.visit]
        exact Cost.seq growsAdd (Cost.seq (site.cost m) growsAdd)
    intro mode m k h active room
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit] at room
      have both := (room.split growsAdd (Cost.seq (site.cost m) growsAdd)).2
      obtain ⟨hit,snap⟩ := site.protect h active (both.split (site.cost m) growsAdd).1
      exact ⟨safe hit,snap⟩
  · intro _ m room eq
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit] at room
      obtain ⟨before,_,hit,apart⟩ :=
        (room.split growsAdd (Cost.seq (site.cost m) growsAdd)).1.none growsAdd
      cases hit
      change s = y.sp at eq
      rw [eq] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart

theorem edgeOf {i k n child}
    (edge : ChildEdge i (.job c n (.value (.mk (.field x f) s))) k child) :
    i = k+1 ∧ Requirements.FieldChild c x f child := by
  generalize eq : ExprKind.field x f = kind at edge
  cases edge with
  | compound _ need _ =>
    cases eq
    exact ⟨rfl,Requirements.fieldChildren (n := valueBudget c n s) need⟩
  | branch other | operand other | path other => cases other <;> contradiction
  | entry =>
    rename_i lit _
    cases lit with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction
  | member | record => contradiction

end FieldVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
