import Pipeline.Surface.Tr.FragmentRequestEntries

/-! # Experimental F0019 / #248, exact settings after expanding the spec -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check

variable {sp : SpecItem} {mo : ModelItem} {st : St} {xs ys es : Entries} {key : String}

theorem absent (missing : "set " ++ key ∉ es.map modelKey) : settingIn es key = none := by
  cases hit : settingIn es key with
  | none => rfl
  | some e =>
    obtain ⟨l, a, r, eq, found, _⟩ := List.findSome?_eq_some_iff.mp hit
    have mem : a ∈ es := List.mem_reverse.mp (by simp [eq])
    apply False.elim
    apply missing
    refine List.mem_map.mpr ⟨_, mem, ?_⟩
    split at found <;> try contradiction
    simp at found
    rw [modelKey, found.1]
    rfl

theorem lookup_append (xs ys : Entries) (key : String) :
    settingIn (xs ++ ys) key =
      (settingIn ys key).or (settingIn xs key) := by
  simp only [settingIn, List.reverse_append, List.findSome?_append]

theorem Expansion.action (h : Expansion mo sp xs ys) (k : key = "init" ∨ key = "next") :
    settingIn (xs ++ sp.entries ++ ys) key = settingIn sp.entries key := by
  have no : "set " ++ key ∉ (xs ++ ys).map modelKey := by
    intro mem
    have bad := h.local_only mem
    rcases k with rfl | rfl <;> simp at bad
  simp only [List.map_append, List.mem_append, not_or] at no
  rw [lookup_append, lookup_append, absent no.1, absent no.2]
  cases settingIn sp.entries key <;> rfl

theorem Expansion.local_setting (h : Expansion mo sp xs ys)
    (k : key ≠ "init" ∧ key ≠ "next") :
    settingIn (xs ++ sp.entries ++ ys) key = settingIn mo.entries key := by
  obtain ⟨p, loc, eq, _⟩ := h.splitAt
  have no : "set " ++ key ∉ sp.entries.map modelKey := by
    rw [h.actions.mem_iff]
    simp
    exact ⟨fun e => k.1 ((String.append_right_inj "set ").mp e),
      fun e => k.2 ((String.append_right_inj "set ").mp e)⟩
  rw [eq, lookup_append, lookup_append, lookup_append, absent no]
  rw [show _root_.Surface.ModelEntry.spec p loc :: ys =
      [.spec p loc] ++ ys from rfl, lookup_append]
  cases settingIn ys key <;> rfl

def supported (k : String) : Prop :=
  k = "init" ∨ k = "next" ∨ k = "constraints" ∨ k = "invariants" ∨ k = "deadlock"

theorem Expansion.only (h : Expansion mo sp xs ys) {k : String}
    (mem : k ∈ (xs ++ sp.entries ++ ys).map modelKey) :
    k = "set init" ∨ k = "set next" ∨ k = "set constraints" ∨
    k = "set invariants" ∨ k = "set deadlock" := by
  simp only [List.map_append, List.mem_append] at mem
  rcases mem with (a | a) | a
  · exact .inr (.inr (h.local_only (by simp [a])))
  · have acts := h.actions.mem_iff.mp a
    simp at acts
    exact acts.imp_right Or.inl
  · exact .inr (.inr (h.local_only (by simp [a])))

private theorem allowed {k : String} (ok :
    "set " ++ k = "set init" ∨ "set " ++ k = "set next" ∨ "set " ++ k = "set constraints" ∨
    "set " ++ k = "set invariants" ∨ "set " ++ k = "set deadlock") : supported k := by
  rcases ok with a|a|a|a|a
  · exact .inl ((String.append_right_inj "set ").mp a)
  · exact .inr (.inl ((String.append_right_inj "set ").mp a))
  · exact .inr (.inr (.inl ((String.append_right_inj "set ").mp a)))
  · exact .inr (.inr (.inr (.inl ((String.append_right_inj "set ").mp a))))
  · exact .inr (.inr (.inr (.inr ((String.append_right_inj "set ").mp a))))

theorem Expansion.no_other (h : Expansion mo sp xs ys) (miss : ¬ supported key) :
    settingIn (xs ++ sp.entries ++ ys) key = none := by
  apply absent
  intro mem
  apply miss
  exact allowed (h.only mem)

theorem Expansion.ignored (h : Expansion mo sp xs ys)
    (entries : entriesIn st = .ok (xs ++ sp.entries ++ ys,0)) :
    ignoredOf st true [] = [] := by
  unfold ignoredOf
  rw [show entriesOf st = xs ++ sp.entries ++ ys by rw [entriesOf, entries]; rfl]
  change _ = ([] : List String).eraseDups
  apply congrArg List.eraseDups
  apply List.filterMap_eq_nil_iff.mpr
  intro e mem
  have ok := h.only (List.mem_map_of_mem (f := modelKey) mem)
  cases e <;> try rfl
  · rename_i q _ _
    have keys := allowed (k := q.text) ok
    dsimp only
    rcases keys with a|a|a|a|a <;> rw [a] <;> rfl
  · simp [modelKey] at ok

end Pipeline.Surface.Tr.Fragment.Inventory
