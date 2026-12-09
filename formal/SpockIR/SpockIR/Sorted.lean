import SpockIR.Order

/-!
# Sorted lists of values

A set is a list sorted by `Val.cmp` without duplicates, a map a list of entries sorted by key
(`SpockIR.Value`). This file states that form (`SortedK`), proves that a sorted list is fixed by
its members (`SortedK.ext`), and characterises the operations of `SpockIR.Value` on sorted
lists by their members: `insertSorted`, `normSet`, `put`, `lookup`, `erase`, `memSorted`.

`Val.cmp` orders values of one type. On values of different types it can call two different
values equal (`Order`), so every statement here assumes the compared values compatible
(`PCK`). `sortBy` is an insertion sort that keeps duplicates: the renaming of a set
(`SpockIR.Rename`) sorts with it.
-/

namespace SpockIR

namespace Val

section keyed

variable {α : Type} (key : α → Val)

/-- Strictly increasing keys. -/
def SortedK (l : List α) : Prop := l.Pairwise fun a b => cmp (key a) (key b) = .lt

/-- Pairwise compatible keys. -/
def PCK (l : List α) : Prop := ∀ a ∈ l, ∀ b ∈ l, compat (key a) (key b) = true

variable {key}

theorem PCK.perm {l l' : List α} (h : PCK key l) (p : l'.Perm l) : PCK key l' :=
  fun a ha b hb => h a (p.mem_iff.1 ha) b (p.mem_iff.1 hb)

theorem PCK.of_cons {x : α} {l : List α} (h : PCK key (x :: l)) : PCK key l :=
  fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

theorem PCK.sub {l l' : List α} (h : PCK key l) (s : ∀ a ∈ l', a ∈ l) : PCK key l' :=
  fun a ha b hb => h a (s a ha) b (s b hb)

/-- A sorted list is fixed by its members. -/
theorem SortedK.ext : ∀ {l₁ l₂ : List α}, SortedK key l₁ → SortedK key l₂ →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by have := (h y).2 (List.mem_cons_self ..); simp at this
  | x :: _, [], _, _, h => by have := (h x).1 (List.mem_cons_self ..); simp at this
  | x :: l₁, y :: l₂, h₁, h₂, h => by
    have h₁' := List.pairwise_cons.1 h₁
    have h₂' := List.pairwise_cons.1 h₂
    have hxy : x = y := by
      rcases List.mem_cons.1 ((h x).1 (List.mem_cons_self ..)) with e | hx
      · exact e
      · rcases List.mem_cons.1 ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        · have a := h₂'.1 x hx
          have b := h₁'.1 y hy
          rw [cmp_swap (key y) (key x), a] at b
          cases b
    subst hxy
    congr 1
    refine SortedK.ext h₁'.2 h₂'.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with e | hz'
      · subst e; exact absurd (h₁'.1 z hz) cmp_lt_irrefl
      · exact hz'
    · rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with e | hz'
      · subst e; exact absurd (h₂'.1 z hz) cmp_lt_irrefl
      · exact hz'

theorem SortedK.ne {l : List α} (h : SortedK key l) :
    l.Pairwise fun a b => cmp (key a) (key b) ≠ .eq :=
  List.Pairwise.imp (fun h' e => by rw [h'] at e; cases e) h

variable (key)

/-- Insert before the first element that is not smaller. Duplicates are kept. -/
def insBy (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if cmp (key x) (key y) = .gt then y :: insBy x ys else x :: y :: ys

/-- Insertion sort by key. -/
def sortBy : List α → List α
  | [] => []
  | x :: xs => insBy key x (sortBy xs)

variable {key}

theorem perm_insBy (x : α) : ∀ l : List α, (insBy key x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    unfold insBy
    split
    · exact ((perm_insBy x ys).cons y).trans (.swap x y ys)
    · exact .refl _

theorem perm_sortBy : ∀ l : List α, (sortBy key l).Perm l
  | [] => .refl _
  | x :: xs => (perm_insBy x _).trans ((perm_sortBy xs).cons x)

theorem mem_sortBy {l : List α} {x : α} : x ∈ sortBy key l ↔ x ∈ l := (perm_sortBy l).mem_iff

theorem length_sortBy (l : List α) : (sortBy key l).length = l.length := (perm_sortBy l).length_eq

theorem sorted_insBy {x : α} : ∀ {l : List α}, SortedK key l →
    (∀ y ∈ l, compat (key x) (key y) = true ∧ cmp (key x) (key y) ≠ .eq) → PCK key l →
    SortedK key (insBy key x l)
  | [], _, _, _ => List.pairwise_singleton _ _
  | y :: ys, hs, hx, hpc => by
    have hs' := List.pairwise_cons.1 hs
    unfold insBy
    split
    · rename_i hgt
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, sorted_insBy hs'.2
        (fun z hz => hx z (List.mem_cons_of_mem _ hz)) hpc.of_cons⟩
      rcases List.mem_cons.1 ((perm_insBy x ys).mem_iff.1 hz) with e | hz
      · subst e; exact cmp_gt_iff.1 hgt
      · exact hs'.1 z hz
    · rename_i hgt
      have hlt : cmp (key x) (key y) = .lt := by
        have := (hx y (List.mem_cons_self ..)).2
        cases h : cmp (key x) (key y) <;> simp_all
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, hs⟩
      rcases List.mem_cons.1 hz with e | hz
      · subst e; exact hlt
      · exact lt_trans _ _ _ (hx y (List.mem_cons_self ..)).1
          (hpc y (List.mem_cons_self ..) z (List.mem_cons_of_mem _ hz))
          (hx z (List.mem_cons_of_mem _ hz)).1 hlt (hs'.1 z hz)

theorem sorted_sortBy : ∀ {l : List α}, PCK key l →
    (l.Pairwise fun a b => cmp (key a) (key b) ≠ .eq) → SortedK key (sortBy key l)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hpc, hne => by
    have hne' := List.pairwise_cons.1 hne
    exact sorted_insBy (sorted_sortBy hpc.of_cons hne'.2)
      (fun y hy => ⟨hpc x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ (mem_sortBy.1 hy)),
        hne'.1 y (mem_sortBy.1 hy)⟩)
      (hpc.of_cons.perm (perm_sortBy xs))

/-- Sorting a permutation of a sorted list gives the list. -/
theorem sortBy_eq_of_perm {l ys : List α} (p : l.Perm ys) (hs : SortedK key ys)
    (hpc : PCK key ys) : sortBy key l = ys :=
  SortedK.ext
    (sorted_sortBy (hpc.perm p) (hs.ne.perm p.symm fun h e => h (cmp_eq_comm.1 e)))
    hs fun _ => ((perm_sortBy l).trans p).mem_iff

theorem sortBy_of_sorted {ys : List α} (hs : SortedK key ys) (hpc : PCK key ys) :
    sortBy key ys = ys := sortBy_eq_of_perm (.refl _) hs hpc

end keyed

/-- A set's form: strictly increasing. -/
abbrev Sorted (l : List Val) : Prop := SortedK id l

/-- Pairwise compatible. -/
abbrev PC (l : List Val) : Prop := PCK id l

/-! ### `insertSorted` and `normSet` -/

theorem mem_insertSorted_imp {x z : Val} : ∀ {l : List Val}, z ∈ insertSorted x l → z = x ∨ z ∈ l
  | [], h => by simp only [insertSorted, List.mem_singleton] at h; exact Or.inl h
  | y :: ys, h => by
    unfold insertSorted at h
    split at h
    · rcases List.mem_cons.1 h with e | h
      · exact Or.inl e
      · exact Or.inr h
    · exact Or.inr h
    · rcases List.mem_cons.1 h with e | h
      · exact Or.inr (e ▸ List.mem_cons_self ..)
      · exact (mem_insertSorted_imp h).imp_right (List.mem_cons_of_mem _)

theorem mem_insertSorted_old {x z : Val} : ∀ {l : List Val}, z ∈ l → z ∈ insertSorted x l
  | y :: ys, h => by
    unfold insertSorted
    split
    · exact List.mem_cons_of_mem _ h
    · exact h
    · rcases List.mem_cons.1 h with e | h
      · exact e ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_insertSorted_old h)

theorem mem_insertSorted_self {x : Val} : ∀ {l : List Val},
    (∀ y ∈ l, compat x y = true) → x ∈ insertSorted x l
  | [], _ => by simp [insertSorted]
  | y :: ys, hc => by
    unfold insertSorted
    split
    · exact List.mem_cons_self ..
    · rename_i h
      rw [eq_of_cmp_eq x y (hc y (List.mem_cons_self ..)) h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_insertSorted_self fun z hz => hc z (List.mem_cons_of_mem _ hz))

theorem sorted_insertSorted {x : Val} : ∀ {l : List Val}, Sorted l → PC (x :: l) →
    Sorted (insertSorted x l)
  | [], _, _ => List.pairwise_singleton _ _
  | y :: ys, hs, hpc => by
    have hs' := List.pairwise_cons.1 hs
    have hx : ∀ z ∈ y :: ys, compat x z = true := fun z hz =>
      hpc x (List.mem_cons_self ..) z (List.mem_cons_of_mem _ hz)
    unfold insertSorted
    split
    · rename_i hlt
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, hs⟩
      rcases List.mem_cons.1 hz with e | hz
      · subst e; exact hlt
      · exact lt_trans _ _ _ (hx y (List.mem_cons_self ..))
          (hpc.of_cons y (List.mem_cons_self ..) z (List.mem_cons_of_mem _ hz))
          (hx z (List.mem_cons_of_mem _ hz)) hlt (hs'.1 z hz)
    · exact hs
    · rename_i hgt
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, sorted_insertSorted hs'.2
        (hpc.sub fun a ha => by
          rcases List.mem_cons.1 ha with e | ha
          · exact e ▸ List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))⟩
      rcases mem_insertSorted_imp hz with e | hz
      · subst e; exact cmp_gt_iff.1 hgt
      · exact hs'.1 z hz

theorem foldl_insertSorted_spec : ∀ (l acc : List Val), PC (acc ++ l) → Sorted acc →
    Sorted (l.foldl (fun acc x => insertSorted x acc) acc) ∧
      ∀ z, z ∈ l.foldl (fun acc x => insertSorted x acc) acc ↔ z ∈ acc ∨ z ∈ l
  | [], acc, _, hs => ⟨hs, fun z => by simp⟩
  | x :: l, acc, hpc, hs => by
    have hx : ∀ y ∈ acc, compat x y = true := fun y hy =>
      hpc x (by simp) y (by simp [hy])
    have hm : ∀ z, z ∈ insertSorted x acc ↔ z = x ∨ z ∈ acc := fun z =>
      ⟨mem_insertSorted_imp, fun h => h.elim (fun e => e.symm ▸ mem_insertSorted_self hx)
        mem_insertSorted_old⟩
    have := foldl_insertSorted_spec l (insertSorted x acc)
      (fun a ha b hb => hpc a (by
          rcases List.mem_append.1 ha with h | h
          · rcases (hm a).1 h with e | h <;> simp [*]
          · simp [h]) b (by
          rcases List.mem_append.1 hb with h | h
          · rcases (hm b).1 h with e | h <;> simp [*]
          · simp [h]))
      (sorted_insertSorted hs (hpc.sub fun a ha => by
        rcases List.mem_cons.1 ha with e | h <;> simp [*]))
    refine ⟨this.1, fun z => ?_⟩
    rw [List.foldl_cons, this.2 z, hm z, List.mem_cons]
    constructor
    · rintro ((h | h) | h) <;> simp [*]
    · rintro (h | h | h) <;> simp [*]

theorem sorted_normSet {l : List Val} (h : PC l) : Sorted (normSet l) :=
  (foldl_insertSorted_spec l [] (by simpa using h) List.Pairwise.nil).1

theorem mem_normSet {l : List Val} (h : PC l) {z : Val} : z ∈ normSet l ↔ z ∈ l := by
  have := (foldl_insertSorted_spec l [] (by simpa using h) List.Pairwise.nil).2 z
  simpa [normSet] using this

/-- `normSet` of a list is the sorted list with its members. -/
theorem normSet_eq_of {l ys : List Val} (h : PC l) (hs : Sorted ys) (hm : ∀ z, z ∈ ys ↔ z ∈ l) :
    normSet l = ys :=
  SortedK.ext (sorted_normSet h) hs fun z => (mem_normSet h).trans (hm z).symm

theorem normSet_of_sorted {ys : List Val} (hs : Sorted ys) (h : PC ys) : normSet ys = ys :=
  normSet_eq_of h hs fun _ => Iff.rfl

/-! ### `memSorted` -/

theorem memSorted_iff {x : Val} {xs : List Val} (h : ∀ y ∈ xs, compat x y = true) :
    memSorted x xs = true ↔ x ∈ xs := by
  simp only [memSorted, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨y, hy, e⟩ => eq_of_cmp_eq x y (h y hy) e ▸ hy, fun hx => ⟨x, hx, cmp_refl x⟩⟩

/-! ### Maps: `lookup`, `put`, `erase` -/

/-- A map's form: strictly increasing keys. -/
abbrev SortedM (es : List (Val × Val)) : Prop := SortedK Prod.fst es

theorem lookup_eq_some {k v : Val} : ∀ {es : List (Val × Val)}, SortedM es →
    (∀ e ∈ es, compat k e.1 = true) → (lookup k es = some v ↔ (k, v) ∈ es)
  | [], _, _ => by simp [lookup]
  | (k', v') :: rest, hs, hc => by
    have hs' := List.pairwise_cons.1 hs
    have ih := lookup_eq_some (k := k) (v := v) hs'.2 fun e he => hc e (List.mem_cons_of_mem _ he)
    unfold lookup
    split
    · rename_i h
      have hk : k = k' := eq_of_cmp_eq k k' (hc _ (List.mem_cons_self ..)) (by simpa using h)
      subst hk
      constructor
      · intro e; cases e; exact List.mem_cons_self ..
      · intro hm
        rcases List.mem_cons.1 hm with e | hm
        · cases e; rfl
        · exact absurd (hs'.1 _ hm) cmp_lt_irrefl
    · rename_i h
      rw [ih]
      constructor
      · exact List.mem_cons_of_mem _
      · intro hm
        rcases List.mem_cons.1 hm with e | hm
        · cases e; exact absurd (cmp_refl k) (by simpa using h)
        · exact hm

theorem lookup_eq_none {k : Val} {es : List (Val × Val)} (hs : SortedM es)
    (hc : ∀ e ∈ es, compat k e.1 = true) : lookup k es = none ↔ ∀ v, (k, v) ∉ es := by
  constructor
  · intro h v hm; rw [(lookup_eq_some hs hc).2 hm] at h; cases h
  · intro h
    cases e : lookup k es with
    | none => rfl
    | some v => exact absurd ((lookup_eq_some hs hc).1 e) (h v)

theorem mem_put {k v : Val} {e : Val × Val} : ∀ {es : List (Val × Val)}, SortedM es →
    (∀ e ∈ es, compat k e.1 = true) → (e ∈ put k v es ↔ e = (k, v) ∨ (e ∈ es ∧ e.1 ≠ k))
  | [], _, _ => by simp [put]
  | (k', v') :: rest, hs, hc => by
    have hs' := List.pairwise_cons.1 hs
    have ih := mem_put (k := k) (v := v) (e := e) hs'.2 fun e he => hc e (List.mem_cons_of_mem _ he)
    unfold put
    split
    · rename_i hlt
      have h1 : k' ≠ k := fun e => by subst e; exact cmp_lt_irrefl hlt
      have h2 : ∀ e ∈ rest, e.1 ≠ k := fun e he ek => by
        have := hs'.1 e he
        rw [ek, cmp_swap k k', hlt] at this; cases this
      simp only [List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inr ⟨Or.inl rfl, h1⟩
        · exact Or.inr ⟨Or.inr h, h2 e h⟩
      · rintro (h | ⟨h | h, _⟩) <;> simp [*]
    · rename_i heq
      have hk : k = k' := eq_of_cmp_eq k k' (hc _ (List.mem_cons_self ..)) heq
      subst hk
      have h2 : ∀ e ∈ rest, e.1 ≠ k := fun e he ek => by
        have := hs'.1 e he
        rw [ek] at this; exact cmp_lt_irrefl this
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, h2 e h⟩
      · rintro (h | ⟨h | h, hne⟩)
        · exact Or.inl h
        · subst h; exact absurd rfl hne
        · exact Or.inr h
    · rename_i hgt
      have h1 : k' ≠ k := fun e => by subst e; rw [cmp_refl] at hgt; cases hgt
      simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h | ⟨h, hne⟩)
        · subst h; exact Or.inr ⟨Or.inl rfl, h1⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, hne⟩
      · rintro (h | ⟨h | h, hne⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h, hne⟩)

theorem sorted_put {k v : Val} : ∀ {es : List (Val × Val)}, SortedM es →
    PCK Prod.fst ((k, v) :: es) → SortedM (put k v es)
  | [], _, _ => List.pairwise_singleton _ _
  | (k', v') :: rest, hs, hpc => by
    have hs' := List.pairwise_cons.1 hs
    have hx : ∀ z ∈ (k', v') :: rest, compat k z.1 = true := fun z hz =>
      hpc (k, v) (List.mem_cons_self ..) z (List.mem_cons_of_mem _ hz)
    unfold put
    split
    · rename_i hlt
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, hs⟩
      rcases List.mem_cons.1 hz with e | hz
      · subst e; exact hlt
      · exact lt_trans _ _ _ (hx _ (List.mem_cons_self ..))
          (hpc.of_cons _ (List.mem_cons_self ..) z (List.mem_cons_of_mem _ hz))
          (hx z (List.mem_cons_of_mem _ hz)) hlt (hs'.1 z hz)
    · rename_i heq
      have hk : k = k' := eq_of_cmp_eq k k' (hx _ (List.mem_cons_self ..)) heq
      subst hk
      exact List.pairwise_cons.2 ⟨fun z hz => hs'.1 z hz, hs'.2⟩
    · rename_i hgt
      have hpc' : PCK Prod.fst ((k, v) :: rest) := hpc.sub fun a ha => by
        rcases List.mem_cons.1 ha with e | ha
        · exact e ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, sorted_put hs'.2 hpc'⟩
      rcases (mem_put hs'.2 fun e he => hx e (List.mem_cons_of_mem _ he)).1 hz with e | ⟨hz, _⟩
      · subst e; exact cmp_gt_iff.1 hgt
      · exact hs'.1 z hz

theorem mem_erase {k : Val} {e : Val × Val} {es : List (Val × Val)}
    (hc : ∀ e ∈ es, compat k e.1 = true) : e ∈ erase k es ↔ e ∈ es ∧ e.1 ≠ k := by
  simp only [erase, List.mem_filter, bne_iff_ne, ne_eq, and_congr_right_iff]
  intro he
  rw [cmp_eq_iff (hc e he)]
  exact ⟨fun h e' => h e'.symm, fun h e' => h e'.symm⟩

theorem sorted_erase {k : Val} {es : List (Val × Val)} (hs : SortedM es) : SortedM (erase k es) :=
  List.Pairwise.filter _ hs

end Val

end SpockIR
