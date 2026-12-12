import Pipeline.WitnessInput

namespace Pipeline.Witness

open TypedTLA

def clean (M : Model) (tr : List Val) : Bool :=
  M.assumes.all (fun φ => isTrue (M.ev (fun _ => none) φ)) &&
  !(M.evA (fun _ => none) M.init).2 &&
  tr.tail.all (fun s => !(M.evA (Model.env s) M.next).2)

def replayNamedInvC (M : Model) (tr : List Val) (i : Nat) : Bool :=
  clean M tr && isTraceCB M tr &&
    match tr.head?, M.invs[i]? with
    | some s, some φ =>
      match M.ev (Model.env s) φ with
      | .ok (.bool false) => true
      | _ => false
    | _, _ => false

theorem replayNamedInvC_sound {M : Model} {tr : List Val} {i : Nat}
    (h : replayNamedInvC M tr i = true) :
    clean M tr = true ∧ IsTraceC M tr ∧
    (∃ s φ, tr.head? = some s ∧ M.invs[i]? = some φ ∧
      M.ev (Model.env s) φ = .ok (.bool false)) ∧ ¬ SafeC M := by
  simp only [replayNamedInvC, Bool.and_eq_true] at h
  obtain ⟨⟨hc, ht⟩, hf⟩ := h
  refine ⟨hc, isTraceCB_sound ht, ?_⟩
  split at hf
  · next s φ hs hp =>
    split at hf
    · next he =>
      refine ⟨⟨s, φ, hs, hp, he⟩, replayC_refutes (tr := tr) ?_⟩
      have bad : M.invs.all (fun e => isTrue (M.ev (Model.env s) e)) = false := by
        apply Bool.eq_false_iff.2
        intro hall
        have hh := List.all_eq_true.1 hall φ (List.mem_of_getElem? hp)
        rw [he] at hh
        cases hh
      simp [replayC, ht, hs, localCB, bad]
    · cases hf
  · cases hf

def requested := "State::no_lost_update"

def replay (r : Report) : Bool :=
  match load with
  | .error _ => false
  | .ok b => r.name == requested && b.key == r.name &&
      b.model.M.invs[0]? == some b.pred && replayNamedInvC b.model.M (traceOf b r) 0

/-- Attribution starts at the decoded report. 'load' fixes the graph, instance,
sole resolved declaration and its independently translated predicate. -/
theorem replay_sound {r : Report} (h : replay r = true) :
    ∃ b, load = .ok b ∧ r.name = requested ∧ b.key = r.name ∧
      b.model.M.invs[0]? = some b.pred ∧
      clean b.model.M (traceOf b r) = true ∧ IsTraceC b.model.M (traceOf b r) ∧
      (∃ s, (traceOf b r).head? = some s ∧
        b.model.M.ev (Model.env s) b.pred = .ok (.bool false)) ∧ ¬ SafeC b.model.M := by
  unfold replay at h
  split at h
  · cases h
  · next b hb =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hn, hk⟩, hp⟩, hr⟩ := h
    obtain ⟨hc, ht, ⟨s, φ, hs, hi, he⟩, hu⟩ := replayNamedInvC_sound hr
    rw [hp] at hi
    cases hi
    exact ⟨b, hb, hn, hk, hp, hc, ht, ⟨s, hs, he⟩, hu⟩

end Pipeline.Witness
