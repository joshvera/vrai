import Pipeline.Surface.Tr.FragmentRequestCalls

/-! # Experimental F0019 / #248, the common part of the two settings scans -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check

abbrev Settings := List (String × SExpr)

def settings (es : Entries) : Settings :=
  es.filterMap fun
    | .set k v _ => some (k.text, v)
    | _ => none

variable {es xs ys : Entries} {mo : ModelItem} {sp : SpecItem}

theorem set_entry {e : _root_.Surface.ModelEntry} {key : String}
    (eq : modelKey e = "set " ++ key) :
    ∃ k v loc, e = .set k v loc ∧ k.text = key := by
  cases e with
  | set k v loc => exact ⟨k,v,loc,rfl,(String.append_right_inj "set ").mp eq⟩
  | _ =>
    have bad := congrArg (fun x => x.toList.take 2) eq
    simp only [modelKey, String.toList_append] at bad
    have impossible := congrArg (fun cs => cs == ['s', 'e']) bad
    exact False.elim (Bool.false_ne_true impossible)

/-- With unique keys, the checker's first hit and the translator's
last hit agree on every key, including an absent setting. -/
theorem settings_lookup (unique : (es.map modelKey).Nodup) (key : String) :
    (settings es).lookup key = settingIn es key := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rw [show e :: es = [e] ++ es from rfl, lookup_append]
    cases e <;> simp only [settings] <;>
      try exact (ih rest).trans (by cases settingIn es key <;> rfl)
    rename_i k v loc
    change ((k.text,v) :: settings es).lookup key = _
    by_cases same : k.text = key
    · subst key
      rw [absent (es := es) (key := k.text) fresh]
      simp [List.lookup, settingIn]
    · simp only [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm same)]
      refine (ih rest).trans ?_
      have missing : settingIn [.set k v loc] key = none := by simp [settingIn, same]
      rw [missing]
      cases settingIn es key <;> rfl


def AllSets (allowed : List String) (es : Entries) : Prop :=
  ∀ e ∈ es, ∃ k v loc, e = .set k v loc ∧ k.text ∈ allowed

theorem Expansion.spec_sets (h : Expansion mo sp xs ys) : AllSets ["init","next"] sp.entries := by
  intro e mem
  have ok := h.actions.mem_iff.mp (List.mem_map_of_mem mem)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ok
  rcases ok with a | a
  · obtain ⟨k,v,loc,rfl,r⟩ := set_entry (key := "init") a
    exact ⟨_,_,_,rfl, by simp [r]⟩
  · obtain ⟨k,v,loc,rfl,r⟩ := set_entry (key := "next") a
    exact ⟨_,_,_,rfl, by simp [r]⟩

def locals : List String := ["constraints","invariants","deadlock"]

theorem Expansion.model_sets (h : Expansion mo sp xs ys) : AllSets locals (xs ++ ys) := by
  intro e mem
  rcases h.local_only (List.mem_map_of_mem mem) with a | a | a
  · obtain ⟨k,v,loc,rfl,r⟩ := set_entry (key := "constraints") a
    exact ⟨_,_,_,rfl, by simp [locals,r]⟩
  · obtain ⟨k,v,loc,rfl,r⟩ := set_entry (key := "invariants") a
    exact ⟨_,_,_,rfl, by simp [locals,r]⟩
  · obtain ⟨k,v,loc,rfl,r⟩ := set_entry (key := "deadlock") a
    exact ⟨_,_,_,rfl, by simp [locals,r]⟩

theorem Expansion.unique (h : Expansion mo sp xs ys) :
    ((xs ++ ys).map modelKey).Nodup := by
  rcases h.localKeys with a | b
  · exact a.nodup_iff.mpr (by decide)
  · exact b.nodup_iff.mpr (by decide)

/-- Traverse any segment of distinct settings. The tail may start with a
spec inclusion. The accumulator may already contain the earlier settings. -/
theorem scan_sets {α : Type} {allowed : List String} (st : St)
    (step : _root_.Surface.ModelEntry → α → Check.M (ForInStep α)) (pack : Settings → α)
    (visit : ∀ k v loc acc, k.text ∈ allowed → acc.lookup k.text = none →
      (step (.set k v loc) (pack acc)).run st =
        .ok (.yield (pack (acc ++ [(k.text,v)])), st))
    (sets : AllSets allowed es) (unique : (es.map modelKey).Nodup)
    (acc : Settings) (fresh : ∀ x, "set " ++ x ∈ es.map modelKey → acc.lookup x = none)
    (tail : Entries) :
    (forIn (es ++ tail) (pack acc) step).run st =
      (forIn tail (pack (acc ++ settings es)) step).run st := by
  induction es generalizing acc with
  | nil => simp [settings]
  | cons e es ih =>
    obtain ⟨k,v,loc,rfl,key⟩ := sets e (.head _)
    obtain ⟨missing, rest⟩ := List.nodup_cons.mp unique
    have free : acc.lookup k.text = none := fresh k.text (.head _)
    have later : AllSets allowed es := fun e mem => sets e (.tail _ mem)
    have more : ∀ x, "set " ++ x ∈ es.map modelKey → (acc ++ [(k.text,v)]).lookup x = none := by
      intro x hx
      have ne : x ≠ k.text := by
        rintro rfl
        exact missing hx
      simp [List.lookup_append, fresh x (.tail _ hx), List.lookup, beq_eq_false_iff_ne.mpr ne]
    rw [List.cons_append, List.forIn_cons, StateT.run_bind, visit k v loc acc key free]
    have pass := ih later rest _ more
    rw [List.append_assoc] at pass
    exact pass

end Pipeline.Surface.Tr.Fragment.Inventory
