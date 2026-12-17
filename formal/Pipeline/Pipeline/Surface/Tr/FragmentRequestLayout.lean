import Pipeline.Surface.Tr.FragmentRequestModel

/-! # Experimental F0019 / #248, necessary layout facts for exact retention -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check
open Capture (requested refsFor)

variable {src : Source} {ps : Paths} {id : Nat} {es : Entries} {last : St}

private theorem bind_ok {α β : Type} {x : E α} {f : α → E β} {v : β} :
    (x >>= f) = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem Result.model_layout (r : Result src ps id es last) {t : TModel}
    (model : trModel last = .ok t) : stateOf last = .ok (.def_ id, t.S) := by
  simp only [trModel,trModelWith, r.stateful, Bool.false_eq_true, ↓reduceIte, bind_ok, pure, Except.pure,
    Except.ok.injEq] at model
  obtain ⟨⟨c,S⟩, layout, rest⟩ := model
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := rest
  have eq := layout
  rw [stateOf, r.state] at eq
  simp only [pure, Except.pure] at eq
  split at eq <;> try contradiction
  cases eq
  exact layout

theorem Result.full_layout (r : Result src ps id es last) {t : TFull}
    (full : trFull last = .ok t) (names : t.invNames = [src.invariant.decl.name.text]) :
    stateOf last = .ok (.def_ id, t.model.S) ∧ typeOkOf last (.def_ id) t.model.S 0 = .ok none := by
  simp only [trFull,trFullFrom, r.stateful, Bool.false_eq_true, ↓reduceIte, bind_ok, pure, Except.pure,
    Except.ok.injEq] at full
  obtain ⟨model, tr, behavior, beh, pair, layout, extra, range, inv, labels, rest⟩ := full
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := rest
  obtain rfl := Except.ok.inj (beh.symm.trans r.behavior)
  obtain rfl := Except.ok.inj (layout.symm.trans (r.model_layout tr))
  obtain rfl := Except.ok.inj (labels.symm.trans r.safe.names)
  refine ⟨r.model_layout tr, ?_⟩
  cases extra with
  | none => exact range
  | some x =>
    have bad : 2 = 1 := congrArg List.length names
    contradiction

end Pipeline.Surface.Tr.Fragment.Inventory
