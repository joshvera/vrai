import Pipeline.Surface.Tr.FragmentRequestBindings

/-! # Experimental F0019 / #248, expansion in source order at any spec position -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check
abbrev Entries := List _root_.Surface.ModelEntry

variable {sp : SpecItem} {mo : ModelItem} {st : St} {xs ys : Entries}
  {p : _root_.Surface.Path}

structure Expansion (mo : ModelItem) (sp : SpecItem) (xs ys : Entries) : Prop where
  splitAt : ∃ p loc, mo.entries = xs ++ .spec p loc :: ys ∧ one p = some sp.name.text
  localKeys : ((xs ++ ys).map modelKey).Perm ["set constraints", "set invariants"] ∨
    ((xs ++ ys).map modelKey).Perm ["set constraints", "set invariants", "set deadlock"]
  actions : (sp.entries.map modelKey).Perm ["set init", "set next"]

theorem expansion (use : uses p mo.entries) (name : one p = some sp.name.text)
    (keys : modelKeys mo.entries) (actions : (sp.entries.map modelKey).Perm ["set init", "set next"]) :
    ∃ xs ys, Expansion mo sp xs ys := by
  unfold uses at use
  obtain ⟨e, mem, hit⟩ := List.mem_filterMap.mp (use.symm ▸ List.mem_singleton_self p :
    p ∈ mo.entries.filterMap fun | .spec q _ => some q | _ => none)
  cases e <;> try contradiction
  cases hit
  obtain ⟨xs, ys, eq⟩ := List.append_of_mem mem
  refine ⟨xs, ys, ⟨_, _, eq, name⟩, ?_, actions⟩
  unfold modelKeys at keys
  rw [eq, List.map_append, List.map_cons, modelKey] at keys
  rw [List.map_append]
  rcases keys with a | b
  · exact .inl (List.Perm.cons_inv ((List.perm_middle ..).symm.trans a))
  · exact .inr (List.Perm.cons_inv ((List.perm_middle ..).symm.trans b))

theorem Expansion.local_only (h : Expansion mo sp xs ys) {k : String}
    (mem : k ∈ (xs ++ ys).map modelKey) :
    k = "set constraints" ∨ k = "set invariants" ∨ k = "set deadlock" := by
  rcases h.localKeys with a | b
  · have m := a.mem_iff.mp mem
    simp at m
    exact m.imp_right Or.inl
  · simpa using b.mem_iff.mp mem

theorem find_spec (name : one p = some sp.name.text) (root : st.units[0]!.pre = "")
    (hit : st.specs.get? sp.name.text = some (sp, 0)) :
    (Check.findSpec p).run { st with cur := 0 } = .ok ((sp, 0), { st with cur := 0 }) := by
  unfold one at name
  split at name <;> try contradiction
  rename_i x seg
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at name
  obtain ⟨_, _, text⟩ := name
  simp [Check.findSpec, qualify, scopedPath, scopedPath.go, StateT.run_bind,
    root, seg, text]
  rw [show st.specs[sp.name.text]? = some (sp, 0) by simpa using hit]
  rfl

theorem Expansion.entries (h : Expansion mo sp xs ys) (model : st.model.entries = mo.entries)
    (root : st.units[0]!.pre = "") (hit : st.specs.get? sp.name.text = some (sp, 0)) :
    entriesIn st = .ok (xs ++ sp.entries ++ ys, 0) := by
  obtain ⟨p, loc, eq, name⟩ := h.splitAt
  unfold entriesIn
  rw [model, eq]
  dsimp only
  generalize stepEq : (fun (e : _root_.Surface.ModelEntry) (acc : Entries × Nat) => _) = step
  have skip (as bs acc : Entries) (absent : "spec" ∉ as.map modelKey) :
      forIn (as ++ bs) (acc, 0) step = forIn bs (as.reverse ++ acc, 0) step := by
    induction as generalizing acc with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at absent
      have ordinary : step a (acc, 0) = .ok (.yield (a :: acc, 0)) := by
        rw [← stepEq]
        cases a <;> first | rfl | exact False.elim (absent.1 rfl)
      rw [List.cons_append, List.forIn_cons, ordinary, List.reverse_cons, List.append_assoc]
      exact ih _ absent.2
  have noSpec : "spec" ∉ (xs ++ ys).map modelKey := by
    intro found
    have bad := h.local_only found
    simp at bad
  simp only [List.map_append, List.mem_append, not_or] at noSpec
  have specStep : step (.spec p loc) (xs.reverse ++ [],0) =
      .ok (.yield (sp.entries.reverse ++ (xs.reverse ++ []),0)) := by
    rw [← stepEq]
    dsimp only
    rw [find_spec name root hit]
    rfl
  rw [skip _ _ _ noSpec.1, List.forIn_cons, specStep]
  have tail := skip ys [] (sp.entries.reverse ++ (xs.reverse ++ [])) noSpec.2
  simp only [List.append_nil, List.forIn_nil] at tail
  simp only [Bind.bind, Except.bind, List.append_nil, tail, pure, Except.pure,
    List.reverse_append, List.reverse_reverse]

end Pipeline.Surface.Tr.Fragment.Inventory
