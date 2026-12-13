import Pipeline.Surface.Tr.Fragment
import Pipeline.Surface.Tr.Accept

/-! # Experimental F0019 / #248, exact request keys before translation -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface
open _root_.Surface.Check (modelKey)

private theorem exact_keys {ks actual : List String} (distinct : ks.Nodup)
    (present : ks ⊆ actual) (size : actual.length = ks.length) : actual.Perm ks := by
  induction ks generalizing actual with
  | nil => simp at size; simp [size]
  | cons k ks ih =>
    obtain ⟨hk, rest⟩ := List.cons_subset.mp present
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp distinct
    have move := List.perm_cons_erase hk
    apply move.trans
    apply List.Perm.cons
    apply ih unique
    · intro x hx
      have mem := move.mem_iff.mp (rest hx)
      exact (List.mem_cons.mp mem).resolve_left (by rintro rfl; contradiction)
    · rw [List.length_erase_of_mem hk, size]; simp

private theorem reference_key {fs es key predicate p}
    (h : reference fs es key predicate = some p) :
    ("set " ++ key) ∈ es.map modelKey := by
  unfold reference at h
  split at h <;> try contradiction
  rename_i v hv
  have mem := List.mem_filterMap.mp (hv.symm ▸ List.mem_singleton_self v :
    v ∈ es.filterMap (fun
      | .set k v _ => if k.text == key then some v else none
      | _ => none))
  obtain ⟨e, he, eq⟩ := mem
  apply List.mem_map.mpr
  refine ⟨e, he, ?_⟩
  cases e <;> simp [modelKey] at eq ⊢
  rw [eq.1]; rfl

def modelKeys (es : List _root_.Surface.ModelEntry) : Prop :=
  (es.map modelKey).Perm ["spec", "set constraints", "set invariants"] ∨
  (es.map modelKey).Perm ["spec", "set constraints", "set invariants", "set deadlock"]

private theorem bind_success {α β : Type} {o : Option α} {k : α → Option β} {b : β} :
    (o >>= k) = some b ↔ ∃ a, o = some a ∧ k a = some b := Option.bind_eq_some_iff

private theorem guard_success {α : Type} {p : Prop} [Decidable p] {k : Unit → Option α} {a : α} :
    (guard p >>= k) = some a ↔ p ∧ k () = some a := by
  by_cases h : p <;> simp [guard, h, failure]

private theorem guard_some {p : Prop} [Decidable p] {u : Unit} :
    (guard p : Option Unit) = some u ↔ p := by
  cases u
  by_cases h : p <;> simp [guard, h, failure]

private theorem keys {fs sp m q} (h : requests fs sp m = some q) :
    m.base = none ∧ modelKeys m.entries ∧
    (sp.entries.map modelKey).Perm ["set init", "set next"] := by
  unfold requests at h
  simp only [guard_success, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨_, base⟩, h⟩ := h
  split at h <;> try contradiction
  rename_i p hp
  simp only [bind_success, guard_some, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨_, _, _, hi, _, hn, _, hc, _, hv, _, ⟨⟨hlen, hd⟩, size⟩, _⟩ := h
  have spec : "spec" ∈ m.entries.map modelKey := by
    have hm := List.mem_filterMap.mp (hp.symm ▸ List.mem_singleton_self p :
      p ∈ m.entries.filterMap (fun | .spec q _ => some q | _ => none))
    obtain ⟨e, he, eq⟩ := hm
    refine List.mem_map.mpr ⟨e, he, ?_⟩
    cases e <;> first | rfl | contradiction
  have c := reference_key hc
  have i := reference_key hv
  refine ⟨base, ?_, exact_keys (by decide) ?_ (by simpa using hlen)⟩
  · cases dl : deadlocks m.entries with
    | nil =>
      left
      apply exact_keys (by decide)
      · exact List.cons_subset.mpr ⟨spec, List.cons_subset.mpr ⟨c,
          List.cons_subset.mpr ⟨i, List.nil_subset _⟩⟩⟩
      · simp [dl] at size; simp [size]
    | cons a rest =>
      have d : "set deadlock" ∈ m.entries.map modelKey := by
        have hm : a ∈ deadlocks m.entries := by simp [dl]
        obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp hm
        refine List.mem_map.mpr ⟨e, he, ?_⟩
        split at eq <;> try contradiction
        simp at eq
        simp [modelKey, eq.1]
        rfl
      right
      apply exact_keys (by decide)
      · exact List.cons_subset.mpr ⟨spec, List.cons_subset.mpr ⟨c, List.cons_subset.mpr ⟨i,
          List.cons_subset.mpr ⟨d, List.nil_subset _⟩⟩⟩⟩
      · simp [dl] at hd size
        simp [size, hd]
  · exact List.cons_subset.mpr ⟨reference_key hi, List.cons_subset.mpr ⟨reference_key hn,
      List.nil_subset _⟩⟩

/-- The model and spec contain exactly the allowed requests in any order.
In particular there is no additional property or fairness slot. -/
theorem request_keys {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) :
    ∃ mo sp, Effects.models f.ast = [mo] ∧
      (f.ast.items.filterMap fun | .spec s => some s | _ => none) = [sp] ∧
      mo.name.text = m ∧ mo.base = none ∧ modelKeys mo.entries ∧
      (sp.entries.map modelKey).Perm ["set init", "set next"] := by
  have h := v.1
  unfold read at h
  rw [hf] at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i sp hs
  split at h <;> try contradiction
  rename_i mo hm
  simp only [bind_success, guard_some, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨_, ⟨name, _⟩, _, _, _, _, _, r, _⟩ := h
  exact ⟨mo, sp, hm, hs, name, keys r⟩

/-- Reading a selected setting with the translator's last-wins lookup
returns exactly the source path. Only predicates admit singleton lists. -/
def Selects (es : List _root_.Surface.ModelEntry) (key : String) (b : Binding)
    (predicate : Bool) : Prop :=
  ∃ e p sp, settingIn es key = some e ∧
    (if predicate then listOf e else [e]) = [.mk (.path p) sp] ∧
    p.segments.map (·.text) = b.path

private def value (key : String) : _root_.Surface.ModelEntry → Option SExpr
  | .set k v _ => if k.text == key then some v else none
  | _ => none

private theorem lookup_value {es key e} (h : List.filterMap (value key) es = [e]) :
    settingIn es key = some e := by
  have first (xs : List _root_.Surface.ModelEntry) :
      xs.findSome? (value key) = (xs.filterMap (value key)).head? := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.findSome?_cons, List.filterMap_cons]
      cases value key x <;> first | rfl | exact ih
  change es.reverse.findSome? (value key) = _
  rw [first, List.filterMap_reverse, h]
  rfl

private theorem selection {fs es key pred b sz}
    (h : reference fs es key pred = some (b, sz)) : Selects es key b pred := by
  unfold reference at h
  split at h <;> try contradiction
  rename_i v hv
  have got := lookup_value (es := es) (key := key) (e := v) hv
  split at h <;> try contradiction
  · simp only [pure, Option.bind_eq_bind, Option.bind_some] at h
    split at h <;> try contradiction
    rename_i f hf
    cases h
    have name := List.find?_some hf
    exact ⟨_, _, _, got, by cases pred <;> rfl, (beq_iff_eq.mp name).symm⟩
  · cases pred <;> simp [guard, failure] at h
    split at h <;> try contradiction
    rename_i f hf
    cases h
    have name := List.find?_some hf
    exact ⟨_, _, _, got, rfl, (beq_iff_eq.mp name).symm⟩

private theorem selections {fs sp mo q} (h : requests fs sp mo = some q) :
    Selects sp.entries "init" q.1.init false ∧ Selects sp.entries "next" q.1.next false ∧
    Selects mo.entries "constraints" q.1.constraint true ∧
    Selects mo.entries "invariants" q.1.invariant true := by
  unfold requests at h
  simp only [guard_success] at h
  obtain ⟨_, h⟩ := h
  split at h <;> try contradiction
  simp only [bind_success, pure, Option.some.injEq] at h
  obtain ⟨_, _, ⟨i, _⟩, hi, ⟨n, _⟩, hn, ⟨c, _⟩, hc, ⟨v, _⟩, hv, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨selection hi, selection hn, selection hc, selection hv⟩

private theorem unique_entry {es : List _root_.Surface.ModelEntry}
    (h : (es.map modelKey).Nodup) {a b} (ha : a ∈ es) (hb : b ∈ es)
    (eq : modelKey a = modelKey b) : a = b := by
  induction es with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_, hb1, eq.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_, ha1, eq⟩))
    · exact ih h.2 ha1 hb1

/-- The default is on. Any explicit deadlock setting read by the
translator is the literal true. -/
def DeadlockOn (es : List _root_.Surface.ModelEntry) : Prop :=
  ∀ e, settingIn es "deadlock" = some e → ∃ sp, e = .mk (.bool true) sp

private theorem deadlock_on {fs sp mo q} (h : requests fs sp mo = some q) :
    DeadlockOn mo.entries := by
  have ks := (keys h).2.1
  intro e got
  obtain ⟨l, a, r, eq, hit, _⟩ := List.findSome?_eq_some_iff.mp got
  have mem : a ∈ mo.entries := List.mem_reverse.mp (by simp [eq])
  split at hit <;> try contradiction
  simp at hit
  rename_i k v loc
  have key : modelKey (.set k v loc) = "set deadlock" := by simp [modelKey, hit.1]; rfl
  have has := List.mem_map.mpr ⟨_, mem, key⟩
  rcases ks with ks | ks
  · have := ks.mem_iff.mp has
    contradiction
  have nd := ks.nodup_iff.mpr (by decide)
  have four := ks.length_eq
  simp at four
  unfold requests at h
  simp only [guard_success] at h
  obtain ⟨_, h⟩ := h
  split at h <;> try contradiction
  simp only [bind_success, guard_some, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, len⟩, _⟩ := h
  have pos : (deadlocks mo.entries).length > 0 := by omega
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨b, hb, good⟩ := List.mem_filterMap.mp hd
  have same : b = .set k v loc := by
    apply unique_entry nd hb mem
    split at good <;> try contradiction
    simp at good
    rw [key]
    simp [modelKey, good.1]
    rfl
  subst b
  split at good <;> try contradiction
  rename_i eqv
  cases eqv
  exact ⟨_, hit.2.symm⟩

/-- All four requested paths survive lookup in their original scopes,
including when the same predicate supplies both settings. -/
theorem request_paths {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) :
    ∃ mo sp, Effects.models f.ast = [mo] ∧
      (f.ast.items.filterMap fun | .spec s => some s | _ => none) = [sp] ∧
      DeadlockOn mo.entries ∧
      Selects sp.entries "init" src.init false ∧ Selects sp.entries "next" src.next false ∧
      Selects mo.entries "constraints" src.constraint true ∧
      Selects mo.entries "invariants" src.invariant true := by
  have h := v.1
  unfold read at h
  rw [hf] at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i sp hs
  split at h <;> try contradiction
  rename_i mo hm
  simp only [bind_success, pure, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, q, r, _, _, rfl⟩ := h
  exact ⟨mo, sp, hm, hs, deadlock_on r, selections r⟩

private theorem collect_keys {es : List _root_.Surface.ModelEntry}
    (nd : (es.map modelKey).Nodup)
    (step : _root_.Surface.ModelEntry → List String → Except Check.Diag (ForInStep (List String)))
    (add : ∀ e acc, modelKey e ∉ acc → step e acc = .ok (.yield (modelKey e :: acc)))
    (acc : List String) (fresh : ∀ e ∈ es, modelKey e ∉ acc) :
    forIn es acc step = .ok ((es.map modelKey).reverse ++ acc) := by
  induction es generalizing acc with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    obtain ⟨he, hs⟩ := List.forall_mem_cons.mp fresh
    rw [List.forIn_cons, add e acc he]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    apply ih nd.2
    intro a ha
    simp only [List.mem_cons, not_or]
    exact ⟨fun eq => nd.1 (List.mem_map.mpr ⟨a, ha, eq⟩), hs a ha⟩

private abbrev Slots := List (String × Nat)
private abbrev Entries := Array _root_.Surface.ModelEntry × Slots

private theorem store_entries {es : List _root_.Surface.ModelEntry}
    (nd : (es.map modelKey).Nodup)
    (step : _root_.Surface.ModelEntry → Entries → Except Check.Diag (ForInStep Entries))
    (add : ∀ e a ks, ks.lookup (modelKey e) = none →
      step e (a, ks) = .ok (.yield (a.push e, ks ++ [(modelKey e, a.size)])))
    (a : Array _root_.Surface.ModelEntry) (ks : Slots)
    (fresh : ∀ e ∈ es, ks.lookup (modelKey e) = none) :
    forIn es (a, ks) step =
      .ok (a ++ es.toArray, ks ++ (es.map modelKey).zipIdx a.size) := by
  induction es generalizing a ks with
  | nil => simp [List.forIn_nil]; rfl
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    obtain ⟨he, hs⟩ := List.forall_mem_cons.mp fresh
    rw [List.forIn_cons, add e a ks he]
    have rest : ∀ x ∈ es, (ks ++ [(modelKey e, a.size)]).lookup (modelKey x) = none := by
      intro x hx
      have ne : modelKey x ≠ modelKey e := fun eq => nd.1 (List.mem_map.mpr ⟨x, hx, eq⟩)
      simp [List.lookup_append, hs x hx, List.lookup, beq_eq_false_iff_ne.mpr ne]
    simpa [List.zipIdx_cons, Array.push_append, bind, Except.bind] using
      ih nd.2 (a.push e) _ rest

private theorem resolve_one {f : _root_.Surface.File} {mo : ModelItem}
    (onlyModel : Effects.models f = [mo]) (base : mo.base = none)
    (nd : (mo.entries.map modelKey).Nodup) :
    Check.resolveModel f mo.name.text = .ok ⟨mo.name, mo.span, mo.entries⟩ := by
  unfold Effects.models at onlyModel
  unfold Check.resolveModel
  erw [onlyModel]
  simp only [List.find?_cons_of_pos, beq_self_eq_true]
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  have steps : ([:checkDepth] : Std.Legacy.Range).size = 99999 + 1 := by decide
  rw [steps, List.range'_succ]
  simp only [List.forIn_cons, List.forIn_nil,
    List.contains_nil, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
    Except.pure, base, List.reverse_singleton]
  rw [collect_keys nd]
  · simp only [List.lookup_nil, ite_self]
    rw [store_entries nd]
    · simp
    · intro e a ks fresh
      rw [fresh]
    · simp
  · intro e a fresh
    simp [fresh]
  · simp

/-- The checker's model lookup selects this single declaration and preserves
every entry in source order. No inherited slot can override a request. -/
theorem resolve_model {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) :
    ∃ mo, Effects.models f.ast = [mo] ∧ mo.name.text = m ∧ modelKeys mo.entries ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ := by
  obtain ⟨mo, _, hm, _, name, base, ks, _⟩ := request_keys v hf
  refine ⟨mo, hm, name, ks, ?_⟩
  rw [← name]
  apply resolve_one hm base
  rcases ks with p | p <;> exact p.nodup_iff.mpr (by decide)

end Pipeline.Surface.Tr.Fragment
