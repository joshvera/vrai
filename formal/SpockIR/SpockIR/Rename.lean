import SpockIR.Sorted

/-!
# Renaming atoms in values

`Val.rename g` renames every atom by `g` and sorts sets and maps again, since the order
compares atoms by index. It is structural, so the kernel evaluates it and the theorems below
are by induction on values; the `partial def` of `Cert/SpockSym.lean` is opaque to the kernel.
The sort is an insertion sort that keeps duplicates (`sortBy`), so that renaming is a
permutation of the elements (`perm_renSet`, `perm_renMap`) without a hypothesis.

A `Renaming` is a pair of functions on atom indices, inverse to each other, per type;
`Renaming.Within P` says that it moves atoms of the types in `P` only.

`WF v` is the invariant of the values the evaluator under a symmetry makes: canonical
(`canon`: sets and maps sorted) and homogeneous (`compat v v`). On such values

* `wf_rename`: renaming keeps `WF`;
* `rename_inv`, `rename_inj`: `g.inv` undoes `g`, and renaming is injective;
* `cmp_rename_eq`: renaming keeps equality by `cmp` of compatible values (it does not keep
  `.lt`: that is why sets are sorted again);
* `compat_rename`, `mentions_rename`: compatibility, and whether a value holds an atom of a
  type in `P`, are invariant;
* `rename_of_not_mentions`: a renaming within `P` fixes a value without atoms of `P`.
-/

namespace SpockIR

/-- A renaming of atoms: a permutation of the atom indices of each type. -/
structure Renaming where
  f : TypeId → Nat → Nat
  fi : TypeId → Nat → Nat
  left : ∀ t i, fi t (f t i) = i
  right : ∀ t i, f t (fi t i) = i

/-- The inverse renaming. -/
def Renaming.inv (g : Renaming) : Renaming := ⟨g.fi, g.f, g.right, g.left⟩

@[simp] theorem Renaming.inv_inv (g : Renaming) : g.inv.inv = g := rfl

/-- Renamings with the same images are equal. -/
theorem ren_ext {g h : Renaming} (hf : ∀ t i, g.f t i = h.f t i) : g = h := by
  have hfi : ∀ t i, g.fi t i = h.fi t i := fun t i => by
    have := g.left t (h.fi t i)
    rw [hf, h.right] at this
    exact this
  obtain ⟨f, fi, l, r⟩ := g
  obtain ⟨f', fi', l', r'⟩ := h
  have e1 : f = f' := funext fun t => funext (hf t)
  have e2 : fi = fi' := funext fun t => funext (hfi t)
  subst e1 e2
  rfl

/-- The renaming moves atoms of the types in `P` only. -/
def Renaming.Within (g : Renaming) (P : TypeId → Bool) : Prop :=
  ∀ t, P t = false → ∀ i, g.f t i = i

theorem Renaming.Within.inv {g : Renaming} {P : TypeId → Bool} (h : g.Within P) :
    g.inv.Within P := fun t ht i => by
  have := g.left t i
  rw [h t ht i] at this
  exact this

namespace Val

mutual
/-- Rename every atom, then sort sets and maps again: the order compares atoms by index. -/
def rename (g : Renaming) : Val → Val
  | .bool b => .bool b
  | .int n => .int n
  | .atom t i => .atom t (g.f t i)
  | .struct t fs => .struct t (renameL g fs)
  | .ctor t i fs => .ctor t i (renameL g fs)
  | .tuple fs => .tuple (renameL g fs)
  | .set xs => .set (sortBy id (renameL g xs))
  | .seq xs => .seq (renameL g xs)
  | .map es => .map (sortBy Prod.fst (renameP g es))

def renameL (g : Renaming) : List Val → List Val
  | [] => []
  | x :: xs => rename g x :: renameL g xs

def renameP (g : Renaming) : List (Val × Val) → List (Val × Val)
  | [] => []
  | (k, v) :: es => (rename g k, rename g v) :: renameP g es
end

/-- Rename both parts of an entry. -/
def renE (g : Renaming) (e : Val × Val) : Val × Val := (e.1.rename g, e.2.rename g)

theorem renameL_eq (g : Renaming) : ∀ xs : List Val, renameL g xs = xs.map (rename g)
  | [] => rfl
  | x :: xs => by simp [renameL, renameL_eq g xs]

theorem renameP_eq (g : Renaming) : ∀ es : List (Val × Val), renameP g es = es.map (renE g)
  | [] => rfl
  | (k, v) :: es => by simp [renameP, renameP_eq g es, renE]

/-- A renamed set: the renamed elements, sorted. -/
def renSet (g : Renaming) (xs : List Val) : List Val := sortBy id (xs.map (rename g))

/-- Renamed entries, sorted by key. -/
def renMap (g : Renaming) (es : List (Val × Val)) : List (Val × Val) :=
  sortBy Prod.fst (es.map (renE g))

@[simp] theorem rename_bool (g : Renaming) (b : Bool) : (Val.bool b).rename g = .bool b := by
  simp [rename]
@[simp] theorem rename_int (g : Renaming) (n : Int) : (Val.int n).rename g = .int n := by
  simp [rename]
@[simp] theorem rename_atom (g : Renaming) (t : TypeId) (i : Nat) :
    (Val.atom t i).rename g = .atom t (g.f t i) := by simp [rename]
@[simp] theorem rename_struct (g : Renaming) (t : TypeId) (fs : List Val) :
    (Val.struct t fs).rename g = .struct t (fs.map (rename g)) := by simp [rename, renameL_eq]
@[simp] theorem rename_ctor (g : Renaming) (t : TypeId) (i : Nat) (fs : List Val) :
    (Val.ctor t i fs).rename g = .ctor t i (fs.map (rename g)) := by simp [rename, renameL_eq]
@[simp] theorem rename_tuple (g : Renaming) (fs : List Val) :
    (Val.tuple fs).rename g = .tuple (fs.map (rename g)) := by simp [rename, renameL_eq]
@[simp] theorem rename_seq (g : Renaming) (fs : List Val) :
    (Val.seq fs).rename g = .seq (fs.map (rename g)) := by simp [rename, renameL_eq]
@[simp] theorem rename_set (g : Renaming) (xs : List Val) :
    (Val.set xs).rename g = .set (renSet g xs) := by simp [rename, renameL_eq, renSet]
@[simp] theorem rename_map (g : Renaming) (es : List (Val × Val)) :
    (Val.map es).rename g = .map (renMap g es) := by simp [rename, renameP_eq, renMap]

@[simp] theorem rename_default (g : Renaming) : (default : Val).rename g = default := rfl

theorem perm_renSet (g : Renaming) (xs : List Val) : (renSet g xs).Perm (xs.map (rename g)) :=
  perm_sortBy _

theorem perm_renMap (g : Renaming) (es : List (Val × Val)) :
    (renMap g es).Perm (es.map (renE g)) := perm_sortBy _

theorem mem_renSet {g : Renaming} {xs : List Val} {z : Val} :
    z ∈ renSet g xs ↔ ∃ x ∈ xs, x.rename g = z := by
  rw [(perm_renSet g xs).mem_iff, List.mem_map]

theorem mem_renMap {g : Renaming} {es : List (Val × Val)} {z : Val × Val} :
    z ∈ renMap g es ↔ ∃ e ∈ es, renE g e = z := by
  rw [(perm_renMap g es).mem_iff, List.mem_map]

@[simp] theorem length_renSet (g : Renaming) (xs : List Val) : (renSet g xs).length = xs.length := by
  simp [renSet, length_sortBy]

@[simp] theorem length_renMap (g : Renaming) (es : List (Val × Val)) :
    (renMap g es).length = es.length := by simp [renMap, length_sortBy]

/-! ### Canonical and well-formed values -/

/-- Strictly increasing, as a test. -/
def sortedB : List Val → Bool
  | [] => true
  | x :: xs => xs.all (fun y => cmp x y == .lt) && sortedB xs

theorem sortedB_iff : ∀ {xs : List Val}, sortedB xs = true ↔ Sorted xs
  | [] => by simp [sortedB, SortedK]
  | x :: xs => by
    simp only [sortedB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, sortedB_iff (xs := xs)]
    exact (List.pairwise_cons (R := fun a b => cmp (id a) (id b) = .lt)).symm

mutual
/-- Every set in the value is sorted without duplicates, every map sorted by key. -/
def canon : Val → Bool
  | .bool _ | .int _ | .atom _ _ => true
  | .struct _ fs | .ctor _ _ fs | .tuple fs | .seq fs => canonL fs
  | .set xs => canonL xs && sortedB xs
  | .map es => canonP es && sortedB (es.map Prod.fst)

def canonL : List Val → Bool
  | [] => true
  | x :: xs => canon x && canonL xs

def canonP : List (Val × Val) → Bool
  | [] => true
  | (k, v) :: es => canon k && canon v && canonP es
end

theorem canonL_iff : ∀ {xs : List Val}, canonL xs = true ↔ ∀ x ∈ xs, canon x = true
  | [] => by simp [canonL]
  | x :: xs => by simp [canonL, canonL_iff (xs := xs)]

theorem canonP_iff : ∀ {es : List (Val × Val)},
    canonP es = true ↔ ∀ e ∈ es, canon e.1 = true ∧ canon e.2 = true
  | [] => by simp [canonP]
  | (k, v) :: es => by simp [canonP, canonP_iff (es := es), and_assoc]

mutual
/-- Does the value hold an atom of a type in `P`? -/
def mentions (P : TypeId → Bool) : Val → Bool
  | .bool _ | .int _ => false
  | .atom t _ => P t
  | .struct _ fs | .ctor _ _ fs | .tuple fs | .set fs | .seq fs => mentionsL P fs
  | .map es => mentionsP P es

def mentionsL (P : TypeId → Bool) : List Val → Bool
  | [] => false
  | x :: xs => mentions P x || mentionsL P xs

def mentionsP (P : TypeId → Bool) : List (Val × Val) → Bool
  | [] => false
  | (k, v) :: es => mentions P k || mentions P v || mentionsP P es
end

theorem mentionsL_eq (P : TypeId → Bool) : ∀ xs : List Val, mentionsL P xs = xs.any (mentions P)
  | [] => rfl
  | x :: xs => by simp [mentionsL, mentionsL_eq P xs]

theorem mentionsP_eq (P : TypeId → Bool) : ∀ es : List (Val × Val),
    mentionsP P es = es.any fun e => mentions P e.1 || mentions P e.2
  | [] => rfl
  | (k, v) :: es => by simp [mentionsP, mentionsP_eq P es]

/-- Well-formed: canonical, and homogeneous (compatible with itself). The values a well-typed
program computes are well-formed. -/
def WF (v : Val) : Prop := canon v = true ∧ compat v v = true

theorem compatZ_self : ∀ {xs : List Val}, compatZ xs xs = true ↔ ∀ x ∈ xs, compat x x = true
  | [] => by simp [compatZ]
  | x :: xs => by simp [compatZ, compatZ_self (xs := xs)]

theorem wf_bool (b : Bool) : WF (.bool b) := ⟨by simp [canon], by simp [compat]⟩
theorem wf_int (n : Int) : WF (.int n) := ⟨by simp [canon], by simp [compat]⟩
theorem wf_atom (t : TypeId) (i : Nat) : WF (.atom t i) := ⟨by simp [canon], by simp [compat]⟩
theorem wf_default : WF (default : Val) := wf_bool _

theorem wf_fields {xs : List Val} :
    (canonL xs = true ∧ compatZ xs xs = true) ↔ ∀ x ∈ xs, WF x := by
  rw [canonL_iff, compatZ_self]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩

theorem wf_struct {t : TypeId} {xs : List Val} : WF (.struct t xs) ↔ ∀ x ∈ xs, WF x := by
  rw [← wf_fields]; simp [WF, canon, compat]

theorem wf_ctor {t : TypeId} {i : Nat} {xs : List Val} : WF (.ctor t i xs) ↔ ∀ x ∈ xs, WF x := by
  rw [← wf_fields]; simp [WF, canon, compat]

theorem wf_tuple {xs : List Val} : WF (.tuple xs) ↔ ∀ x ∈ xs, WF x := by
  rw [← wf_fields]; simp [WF, canon, compat]

theorem wf_elems {xs : List Val} :
    (canonL xs = true ∧ compatA xs xs = true) ↔ (∀ x ∈ xs, WF x) ∧ PC xs := by
  rw [canonL_iff, compatA_iff]
  exact ⟨fun h => ⟨fun x hx => ⟨h.1 x hx, h.2 x hx x hx⟩, h.2⟩,
    fun h => ⟨fun x hx => (h.1 x hx).1, h.2⟩⟩

theorem wf_seq {xs : List Val} : WF (.seq xs) ↔ (∀ x ∈ xs, WF x) ∧ PC xs := by
  rw [← wf_elems]; simp [WF, canon, compat]

theorem wf_set {xs : List Val} : WF (.set xs) ↔ (∀ x ∈ xs, WF x) ∧ PC xs ∧ Sorted xs := by
  rw [← and_assoc, ← wf_elems, ← sortedB_iff]
  simp only [WF, canon, compat, Bool.and_eq_true]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

theorem wf_map {es : List (Val × Val)} : WF (.map es) ↔
    (∀ e ∈ es, WF e.1 ∧ WF e.2) ∧ PCK Prod.fst es ∧ PCK Prod.snd es ∧ SortedM es := by
  simp only [WF, canon, compat, Bool.and_eq_true, canonP_iff, compatP_iff, sortedB_iff,
    SortedK, List.pairwise_map, id]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun e he => ⟨⟨(h1 e he).1, (h3 e he e he).1⟩, (h1 e he).2, (h3 e he e he).2⟩,
      fun a ha b hb => (h3 a ha b hb).1, fun a ha b hb => (h3 a ha b hb).2, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨fun e he => ⟨(h1 e he).1.1, (h1 e he).2.1⟩, h4⟩,
      fun a ha b hb => ⟨h2 a ha b hb, h3 a ha b hb⟩⟩

/-! ### Renaming keeps compatibility -/

theorem map_eq_self {α : Type} {f : α → α} : ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, h x (List.mem_cons_self ..),
      map_eq_self fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem any_congr_mem {α : Type} {p q : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | x :: l, h => by
    rw [List.any_cons, List.any_cons, h x (List.mem_cons_self ..),
      any_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem compatZ_map {f : Val → Val} : ∀ {xs ys : List Val},
    (∀ x ∈ xs, ∀ y, compat (f x) (f y) = compat x y) →
    compatZ (xs.map f) (ys.map f) = compatZ xs ys
  | [], [], _ => rfl
  | [], _ :: _, _ => by simp [compatZ]
  | _ :: _, [], _ => by simp [compatZ]
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, compatZ, h x (List.mem_cons_self ..) y,
      compatZ_map (ys := ys) fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem compatA_congr {f : Val → Val} {xs ys l₁ l₂ : List Val} (p₁ : l₁.Perm (xs.map f))
    (p₂ : l₂.Perm (ys.map f)) (h : ∀ x ∈ xs, ∀ y, compat (f x) (f y) = compat x y) :
    compatA l₁ l₂ = compatA xs ys := by
  rw [Bool.eq_iff_iff, compatA_iff, compatA_iff]
  constructor
  · intro H x hx y hy
    rw [← h x hx y]
    exact H _ (p₁.mem_iff.2 (List.mem_map_of_mem hx)) _ (p₂.mem_iff.2 (List.mem_map_of_mem hy))
  · intro H a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (p₁.mem_iff.1 ha)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (p₂.mem_iff.1 hb)
    rw [h x hx y]; exact H x hx y hy

theorem compatP_congr {g : Renaming} {xs ys l₁ l₂ : List (Val × Val)}
    (p₁ : l₁.Perm (xs.map (renE g))) (p₂ : l₂.Perm (ys.map (renE g)))
    (h : ∀ e ∈ xs, (∀ y, compat (e.1.rename g) (y.rename g) = compat e.1 y) ∧
      ∀ y, compat (e.2.rename g) (y.rename g) = compat e.2 y) :
    compatP l₁ l₂ = compatP xs ys := by
  rw [Bool.eq_iff_iff, compatP_iff, compatP_iff]
  constructor
  · intro H x hx y hy
    have := H _ (p₁.mem_iff.2 (List.mem_map_of_mem hx)) _ (p₂.mem_iff.2 (List.mem_map_of_mem hy))
    simp only [renE] at this
    rw [(h x hx).1, (h x hx).2] at this
    exact this
  · intro H a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (p₁.mem_iff.1 ha)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (p₂.mem_iff.1 hb)
    simp only [renE]
    rw [(h x hx).1, (h x hx).2]; exact H x hx y hy

mutual
/-- Renaming keeps `compat`, on all values. -/
theorem compat_rename (g : Renaming) : ∀ a b : Val, compat (a.rename g) (b.rename g) = compat a b
  | .bool _, b => by cases b <;> simp [compat]
  | .int _, b => by cases b <;> simp [compat]
  | .atom _ _, b => by cases b <;> simp [compat]
  | .struct t xs, b => by
    cases b with
    | struct t' ys => simp only [rename_struct, compat, compatZ_map (compat_renameL g xs)]
    | _ => simp [compat]
  | .ctor t i xs, b => by
    cases b with
    | ctor t' j ys => simp only [rename_ctor, compat, compatZ_map (compat_renameL g xs)]
    | _ => simp [compat]
  | .tuple xs, b => by
    cases b with
    | tuple ys => simp only [rename_tuple, compat, compatZ_map (compat_renameL g xs)]
    | _ => simp [compat]
  | .set xs, b => by
    cases b with
    | set ys =>
      simp only [rename_set, compat]
      exact compatA_congr (perm_renSet g xs) (perm_renSet g ys) (compat_renameL g xs)
    | _ => simp [compat]
  | .seq xs, b => by
    cases b with
    | seq ys =>
      simp only [rename_seq, compat]
      exact compatA_congr (.refl _) (.refl _) (compat_renameL g xs)
    | _ => simp [compat]
  | .map xs, b => by
    cases b with
    | map ys =>
      simp only [rename_map, compat]
      exact compatP_congr (perm_renMap g xs) (perm_renMap g ys) (compat_renameP g xs)
    | _ => simp [compat]

theorem compat_renameL (g : Renaming) : ∀ xs : List Val, ∀ x ∈ xs, ∀ y,
    compat (x.rename g) (y.rename g) = compat x y
  | [], _, h, _ => by simp at h
  | x :: xs, z, hz, y => by
    rcases List.mem_cons.1 hz with e | hz
    · rw [e]; exact compat_rename g x y
    · exact compat_renameL g xs z hz y

theorem compat_renameP (g : Renaming) : ∀ es : List (Val × Val), ∀ e ∈ es,
    (∀ y, compat (e.1.rename g) (y.rename g) = compat e.1 y) ∧
      ∀ y, compat (e.2.rename g) (y.rename g) = compat e.2 y
  | [], _, h => by simp at h
  | (k, v) :: es, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · rw [e]; exact ⟨compat_rename g k, compat_rename g v⟩
    · exact compat_renameP g es z hz
end

/-! ### Renaming back -/

mutual
/-- The inverse renaming undoes a renaming, on well-formed values. -/
theorem rename_inv (g : Renaming) : ∀ v : Val, WF v → (v.rename g).rename g.inv = v
  | .bool _, _ => by simp
  | .int _, _ => by simp
  | .atom t i, _ => by simp [Renaming.inv, g.left]
  | .struct t xs, h => by
    simp only [rename_struct, List.map_map]
    rw [map_eq_self (rename_invL g xs (wf_struct.1 h))]
  | .ctor t i xs, h => by
    simp only [rename_ctor, List.map_map]
    rw [map_eq_self (rename_invL g xs (wf_ctor.1 h))]
  | .tuple xs, h => by
    simp only [rename_tuple, List.map_map]
    rw [map_eq_self (rename_invL g xs (wf_tuple.1 h))]
  | .seq xs, h => by
    simp only [rename_seq, List.map_map]
    rw [map_eq_self (rename_invL g xs (wf_seq.1 h).1)]
  | .set xs, h => by
    obtain ⟨hw, hpc, hs⟩ := wf_set.1 h
    simp only [rename_set]
    congr 1
    refine sortBy_eq_of_perm ?_ hs hpc
    have := (perm_renSet g xs).map (rename g.inv)
    rw [List.map_map, map_eq_self (rename_invL g xs hw)] at this
    exact this
  | .map es, h => by
    obtain ⟨hw, hpc, _, hs⟩ := wf_map.1 h
    simp only [rename_map]
    congr 1
    refine sortBy_eq_of_perm ?_ hs hpc
    have := (perm_renMap g es).map (renE g.inv)
    rw [List.map_map, map_eq_self (rename_invP g es hw)] at this
    exact this

theorem rename_invL (g : Renaming) : ∀ xs : List Val, (∀ x ∈ xs, WF x) →
    ∀ x ∈ xs, (rename g.inv ∘ rename g) x = x
  | [], _, _, h => by simp at h
  | x :: xs, hw, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · rw [e]; exact rename_inv g x (hw x (List.mem_cons_self ..))
    · exact rename_invL g xs (fun y hy => hw y (List.mem_cons_of_mem _ hy)) z hz

theorem rename_invP (g : Renaming) : ∀ es : List (Val × Val), (∀ e ∈ es, WF e.1 ∧ WF e.2) →
    ∀ e ∈ es, (renE g.inv ∘ renE g) e = e
  | [], _, _, h => by simp at h
  | (k, v) :: es, hw, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · have := hw (k, v) (List.mem_cons_self ..)
      rw [e]
      simp only [Function.comp, renE, rename_inv g k this.1, rename_inv g v this.2]
    · exact rename_invP g es (fun y hy => hw y (List.mem_cons_of_mem _ hy)) z hz
end

theorem rename_inj (g : Renaming) {a b : Val} (ha : WF a) (hb : WF b)
    (h : a.rename g = b.rename g) : a = b := by
  rw [← rename_inv g a ha, h, rename_inv g b hb]

/-- Renaming keeps equality in the order, on compatible well-formed values. -/
theorem cmp_rename_eq (g : Renaming) {a b : Val} (ha : WF a) (hb : WF b)
    (h : compat a b = true) : cmp (a.rename g) (b.rename g) = .eq ↔ cmp a b = .eq := by
  rw [cmp_eq_iff (by rw [compat_rename]; exact h), cmp_eq_iff h]
  exact ⟨rename_inj g ha hb, congrArg _⟩

/-! ### Renaming keeps well-formedness -/

theorem pc_map_rename (g : Renaming) {xs : List Val} (h : PC xs) : PC (xs.map (rename g)) := by
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
  simp only [id, compat_rename]; exact h x hx y hy

theorem ne_map_rename (g : Renaming) {xs : List Val} (hw : ∀ x ∈ xs, WF x) (hpc : PC xs)
    (hs : Sorted xs) :
    (xs.map (rename g)).Pairwise fun a b => cmp (id a) (id b) ≠ .eq := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hlt e => ?_) hs
  simp only [id] at e hlt
  rw [cmp_rename_eq g (hw a ha) (hw b hb) (hpc a ha b hb)] at e
  rw [e] at hlt; cases hlt

theorem sorted_renSet (g : Renaming) {xs : List Val} (hw : ∀ x ∈ xs, WF x) (hpc : PC xs)
    (hs : Sorted xs) : Sorted (renSet g xs) :=
  sorted_sortBy (pc_map_rename g hpc) (ne_map_rename g hw hpc hs)

theorem pc_renSet (g : Renaming) {xs : List Val} (hpc : PC xs) : PC (renSet g xs) :=
  (pc_map_rename g hpc).perm (perm_renSet g xs)

theorem pck_map_renE (g : Renaming) {es : List (Val × Val)} (h : PCK Prod.fst es) :
    PCK Prod.fst (es.map (renE g)) := by
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
  simp only [renE, compat_rename]; exact h x hx y hy

theorem pck_snd_map_renE (g : Renaming) {es : List (Val × Val)} (h : PCK Prod.snd es) :
    PCK Prod.snd (es.map (renE g)) := by
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
  simp only [renE, compat_rename]; exact h x hx y hy

theorem sorted_renMap (g : Renaming) {es : List (Val × Val)} (hw : ∀ e ∈ es, WF e.1)
    (hpc : PCK Prod.fst es) (hs : SortedM es) : SortedM (renMap g es) := by
  refine sorted_sortBy (pck_map_renE g hpc) ?_
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hlt e => ?_) hs
  simp only [renE] at e
  rw [cmp_rename_eq g (hw a ha) (hw b hb) (hpc a ha b hb)] at e
  rw [e] at hlt; cases hlt

mutual
/-- A renamed well-formed value is well-formed. -/
theorem wf_rename (g : Renaming) : ∀ v : Val, WF v → WF (v.rename g)
  | .bool _, _ => by simpa using wf_bool _
  | .int _, _ => by simpa using wf_int _
  | .atom _ _, _ => by simpa using wf_atom _ _
  | .struct t xs, h => by
    rw [rename_struct]
    refine wf_struct.2 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact wf_renameL g xs (wf_struct.1 h) x hx
  | .ctor t i xs, h => by
    rw [rename_ctor]
    refine wf_ctor.2 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact wf_renameL g xs (wf_ctor.1 h) x hx
  | .tuple xs, h => by
    rw [rename_tuple]
    refine wf_tuple.2 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact wf_renameL g xs (wf_tuple.1 h) x hx
  | .seq xs, h => by
    obtain ⟨hw, hpc⟩ := wf_seq.1 h
    rw [rename_seq]
    refine wf_seq.2 ⟨fun y hy => ?_, pc_map_rename g hpc⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact wf_renameL g xs hw x hx
  | .set xs, h => by
    obtain ⟨hw, hpc, hs⟩ := wf_set.1 h
    rw [rename_set]
    refine wf_set.2 ⟨fun y hy => ?_, pc_renSet g hpc, sorted_renSet g hw hpc hs⟩
    obtain ⟨x, hx, rfl⟩ := mem_renSet.1 hy
    exact wf_renameL g xs hw x hx
  | .map es, h => by
    obtain ⟨hw, hpc, hpv, hs⟩ := wf_map.1 h
    rw [rename_map]
    refine wf_map.2 ⟨fun y hy => ?_, (pck_map_renE g hpc).perm (perm_renMap g es),
      (pck_snd_map_renE g hpv).perm (perm_renMap g es),
      sorted_renMap g (fun e he => (hw e he).1) hpc hs⟩
    obtain ⟨x, hx, rfl⟩ := mem_renMap.1 hy
    exact wf_renameP g es hw x hx

theorem wf_renameL (g : Renaming) : ∀ xs : List Val, (∀ x ∈ xs, WF x) →
    ∀ x ∈ xs, WF (x.rename g)
  | [], _, _, h => by simp at h
  | x :: xs, hw, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · rw [e]; exact wf_rename g x (hw x (List.mem_cons_self ..))
    · exact wf_renameL g xs (fun y hy => hw y (List.mem_cons_of_mem _ hy)) z hz

theorem wf_renameP (g : Renaming) : ∀ es : List (Val × Val), (∀ e ∈ es, WF e.1 ∧ WF e.2) →
    ∀ e ∈ es, WF (renE g e).1 ∧ WF (renE g e).2
  | [], _, _, h => by simp at h
  | (k, v) :: es, hw, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · have := hw (k, v) (List.mem_cons_self ..)
      rw [e]; exact ⟨wf_rename g k this.1, wf_rename g v this.2⟩
    · exact wf_renameP g es (fun y hy => hw y (List.mem_cons_of_mem _ hy)) z hz
end

/-! ### Values without permuted atoms -/

mutual
theorem mentions_rename (g : Renaming) (P : TypeId → Bool) :
    ∀ v : Val, mentions P (v.rename g) = mentions P v
  | .bool _ => by simp [mentions]
  | .int _ => by simp [mentions]
  | .atom _ _ => by simp [mentions]
  | .struct t xs => by
    simp only [rename_struct, mentions, mentionsL_eq, List.any_map]
    exact any_congr_mem (mentions_renameL g P xs)
  | .ctor t i xs => by
    simp only [rename_ctor, mentions, mentionsL_eq, List.any_map]
    exact any_congr_mem (mentions_renameL g P xs)
  | .tuple xs => by
    simp only [rename_tuple, mentions, mentionsL_eq, List.any_map]
    exact any_congr_mem (mentions_renameL g P xs)
  | .seq xs => by
    simp only [rename_seq, mentions, mentionsL_eq, List.any_map]
    exact any_congr_mem (mentions_renameL g P xs)
  | .set xs => by
    simp only [rename_set, mentions, mentionsL_eq]
    rw [(perm_renSet g xs).any_eq, List.any_map]
    exact any_congr_mem (mentions_renameL g P xs)
  | .map es => by
    simp only [rename_map, mentions, mentionsP_eq]
    rw [(perm_renMap g es).any_eq, List.any_map]
    exact any_congr_mem (mentions_renameP g P es)

theorem mentions_renameL (g : Renaming) (P : TypeId → Bool) : ∀ xs : List Val, ∀ x ∈ xs,
    (mentions P ∘ rename g) x = mentions P x
  | [], _, h => by simp at h
  | x :: xs, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · rw [e]; exact mentions_rename g P x
    · exact mentions_renameL g P xs z hz

theorem mentions_renameP (g : Renaming) (P : TypeId → Bool) : ∀ es : List (Val × Val), ∀ e ∈ es,
    ((fun e => mentions P e.1 || mentions P e.2) ∘ renE g) e = (mentions P e.1 || mentions P e.2)
  | [], _, h => by simp at h
  | (k, v) :: es, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · rw [e]; simp only [Function.comp, renE, mentions_rename g P k, mentions_rename g P v]
    · exact mentions_renameP g P es z hz
end

mutual
/-- A renaming fixes a well-formed value without atoms of the types it moves. -/
theorem rename_of_not_mentions {g : Renaming} {P : TypeId → Bool} (hg : g.Within P) :
    ∀ v : Val, mentions P v = false → WF v → v.rename g = v
  | .bool _, _, _ => by simp
  | .int _, _, _ => by simp
  | .atom t i, hm, _ => by simp only [mentions] at hm; simp [hg t hm]
  | .struct t xs, hm, h => by
    simp only [mentions, mentionsL_eq] at hm
    rw [rename_struct, map_eq_self (rename_of_not_mentionsL hg xs hm (wf_struct.1 h))]
  | .ctor t i xs, hm, h => by
    simp only [mentions, mentionsL_eq] at hm
    rw [rename_ctor, map_eq_self (rename_of_not_mentionsL hg xs hm (wf_ctor.1 h))]
  | .tuple xs, hm, h => by
    simp only [mentions, mentionsL_eq] at hm
    rw [rename_tuple, map_eq_self (rename_of_not_mentionsL hg xs hm (wf_tuple.1 h))]
  | .seq xs, hm, h => by
    simp only [mentions, mentionsL_eq] at hm
    rw [rename_seq, map_eq_self (rename_of_not_mentionsL hg xs hm (wf_seq.1 h).1)]
  | .set xs, hm, h => by
    obtain ⟨hw, hpc, hs⟩ := wf_set.1 h
    simp only [mentions, mentionsL_eq] at hm
    rw [rename_set, renSet, map_eq_self (rename_of_not_mentionsL hg xs hm hw),
      sortBy_of_sorted hs hpc]
  | .map es, hm, h => by
    obtain ⟨hw, hpc, _, hs⟩ := wf_map.1 h
    simp only [mentions, mentionsP_eq] at hm
    rw [rename_map, renMap, map_eq_self (rename_of_not_mentionsP hg es hm hw),
      sortBy_of_sorted hs hpc]

theorem rename_of_not_mentionsL {g : Renaming} {P : TypeId → Bool} (hg : g.Within P) :
    ∀ xs : List Val, xs.any (mentions P) = false → (∀ x ∈ xs, WF x) →
      ∀ x ∈ xs, x.rename g = x
  | [], _, _, _, h => by simp at h
  | x :: xs, hm, hw, z, hz => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hm
    rcases List.mem_cons.1 hz with e | hz
    · rw [e]; exact rename_of_not_mentions hg x hm.1 (hw x (List.mem_cons_self ..))
    · exact rename_of_not_mentionsL hg xs hm.2 (fun y hy => hw y (List.mem_cons_of_mem _ hy)) z hz

theorem rename_of_not_mentionsP {g : Renaming} {P : TypeId → Bool} (hg : g.Within P) :
    ∀ es : List (Val × Val), (es.any fun e => mentions P e.1 || mentions P e.2) = false →
      (∀ e ∈ es, WF e.1 ∧ WF e.2) → ∀ e ∈ es, renE g e = e
  | [], _, _, _, h => by simp at h
  | (k, v) :: es, hm, hw, z, hz => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hm
    rcases List.mem_cons.1 hz with e | hz
    · have := hw (k, v) (List.mem_cons_self ..)
      rw [e]
      simp only [renE, rename_of_not_mentions hg k hm.1.1 this.1,
        rename_of_not_mentions hg v hm.1.2 this.2]
    · exact rename_of_not_mentionsP hg es hm.2 (fun y hy => hw y (List.mem_cons_of_mem _ hy)) z hz
end

end Val

end SpockIR
