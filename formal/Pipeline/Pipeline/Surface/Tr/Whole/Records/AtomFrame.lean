import Pipeline.Surface.Tr.Whole.Records.Atoms

namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface
open Preservation.Extension (Readings)

namespace Atoms
abbrev Entry := _root_.Surface.ModelEntry

private theorem unchanged {α} (f : Entry → Option α) (es : List Entry)
    (skip : ∀ n xs sp, f (.atoms n xs sp) = none) :
    es.filterMap f = (requests es).filterMap f := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold requests at *
    cases e <;> simp only [List.filter_cons,↓reduceIte,Bool.false_eq_true,
      List.filterMap_cons,skip,ih] <;> rfl

theorem lookup (es : List Entry) (k : String) :
    settingIn es k = settingIn (requests es) k := by
  unfold settingIn requests
  rw [← List.filter_reverse]
  generalize es.reverse = xs
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases e <;> simp only [List.filter_cons,Bool.false_eq_true,↓reduceIte,List.findSome?_cons,ih] <;> rfl

private def spec : Entry → Option Span
  | .spec _ sp => some sp
  | _ => none

private theorem skip (step : Entry → List Entry × Nat → E (ForInStep (List Entry × Nat)))
    (other : ∀ e xs u, spec e = none →
      step e (xs,u) = .ok (.yield (e :: xs,u)))
    (es acc : List Entry) (no : es.filterMap spec = []) :
    forIn es (acc,0) step = .ok (es.reverse ++ acc,0) := by
  induction es generalizing acc with
  | nil => rfl
  | cons e es ih =>
    cases h : spec e with
    | some sp => simp [h] at no
    | none =>
      rw [List.forIn_cons,other e acc _ h,List.reverse_cons,List.append_assoc]
      exact ih _ (by simpa [h] using no)

private theorem expanded (st : Check.St) (no : st.model.entries.filterMap spec = []) :
    entriesIn st = .ok (st.model.entries,0) := by
  unfold entriesIn
  dsimp only
  generalize stepEq : (fun (_ : Entry) (_ : List Entry × Nat) => _) = step
  have aux := skip step (by
    intro e xs u ne
    rw [← stepEq]
    cases e <;> first | rfl | simp [spec] at ne) _ [] no
  simp only [aux,List.append_nil,Bind.bind,Except.bind,pure,Except.pure,List.reverse_reverse]

variable {ds : List Binding} {g : Graph} {m : String} {p : Input}

private theorem expansion (h : FromAtoms ds g m p) :
    entriesIn p.st = .ok (p.st.model.entries,0) := by
  apply expanded
  rw [unchanged spec _ (by intros; rfl),h.rest]
  unfold Input.entries Input.actions Input.requests
  cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl

theorem readings (h : FromAtoms ds g m p) : Readings p.st (settingIn p.entries) p.unit := by
  refine ⟨⟨_,by rw [h.unit]; exact expansion h,fun k => by rw [lookup,h.rest]⟩,?_⟩
  intro _
  have mem : p.init.entry "init" ∈ requests p.st.model.entries := by rw [h.rest]; exact .head _
  unfold stateless
  apply (show ∀ x : Bool, x = true → (!x) = false from fun x hx => by rw [hx]; rfl)
  exact List.any_eq_true.mpr ⟨_,(List.mem_filter.mp mem).1,rfl⟩

theorem ignored (h : FromAtoms ds g m p) : ignoredOf p.st true [] = [] := by
  rw [ignoredOf,entriesOf,expansion h]
  simp only [Except.toOption,Option.map_some,Option.getD_some]
  rw [unchanged _ p.st.model.entries (by intros; rfl),h.rest]
  unfold Input.entries Input.requests Input.actions
  cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl

end Atoms

theorem atomsComplete {ds : List Atoms.Binding} {g m p} {grammar : Grammar}
    (rules : Sound grammar) (v : Valid (FromAtoms ds) g m p) (h : Covered grammar p) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t ∧ AtomDomains p.st ds := by
  have f := v.frameEvidence
  obtain ⟨t,front,tr,ok,layout,typed,kept⟩ :=
    completeOfReadings rules v h (Atoms.readings f) (Atoms.ignored f)
  exact ⟨t,front,tr,ok,layout,typed,kept,f.tables,fun _ mem => f.tables.meaning v.plain mem⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records
