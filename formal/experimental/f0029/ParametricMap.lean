import InductionRules

namespace F0029.Induction.Parametric
open Machine TypedTLA Pipeline Pipeline.SymEval

abbrev Entries := List (Val × Val)
def key (i : Fin n) := Val.atom i.val
def atoms (n : Nat) := domain (List.range n)

theorem key_inj {i j : Fin n} : key i = key j ↔ i = j := by simp [key,Fin.ext_iff]

theorem domain_mem (v : Val) (xs : List Nat) :
    v ∈ domain xs ↔ ∃ i ∈ xs, v = .atom i := by
  induction xs with
  | nil => simp [domain]
  | cons a xs ih => simp [domain,mem_canonSet,ih]

theorem atoms_mem {n : Nat} {v : Val} : v ∈ atoms n ↔ ∃ i : Fin n, v = key i := by
  simp only [atoms, domain_mem, List.mem_range]
  exact ⟨fun ⟨j,h,e⟩ => ⟨⟨j,h⟩,e⟩, fun ⟨i,e⟩ => ⟨i.val,i.isLt,e⟩⟩

theorem sorted_perm (xs : List Val) : (sortVals xs).Perm xs := by
  have aux (x : Val) (ys : List Val) : (insertSorted x ys).Perm (x::ys) := by
    induction ys with
    | nil => exact .refl _
    | cons y ys ih =>
      rw [insertSorted]
      split
      · exact .refl _
      · exact (ih.cons y).trans (.swap _ _ _)
  induction xs with
  | nil => exact .refl _
  | cons a xs ih => exact (aux a _).trans (ih.cons a)

theorem canonical {xs : List Val} (nd : xs.Nodup) : (canonSet xs).Nodup := by
  have aux (ys : List Val) (h : ys.Nodup) : (dedupSorted ys).Nodup := by
    induction ys with
    | nil => exact List.nodup_nil
    | cons y ys ih =>
      obtain ⟨no,rest⟩ := List.nodup_cons.mp h
      cases ys with
      | nil => exact h
      | cons z zs =>
        rw [dedupSorted,ite_eq_right (show y ≠ z from fun e => no (by simp [e]))]
        exact List.nodup_cons.mpr ⟨fun h => no (mem_dedupSorted.mp h),ih rest⟩
  exact aux _ ((sorted_perm xs).nodup_iff.mpr nd)

theorem atoms_unique (n : Nat) : (atoms n).Nodup := by
  suffices ∀ xs : List Nat, xs.Nodup → (domain xs).Nodup from this _ List.nodup_range
  intro xs nd
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    obtain ⟨no,h⟩ := List.nodup_cons.mp nd
    apply canonical
    exact List.nodup_cons.mpr ⟨by simp [domain_mem,no], ih h⟩

theorem entries_perm (m : Entries) : (sortEntries m).Perm m := by
  have aux (x : Val × Val) (ys : Entries) : (insertSortedEntry x ys).Perm (x::ys) := by
    induction ys with
    | nil => exact .refl _
    | cons y ys ih =>
      rw [insertSortedEntry]
      split
      · exact .refl _
      · exact (ih.cons y).trans (.swap _ _ _)
  induction m with
  | nil => exact .refl _
  | cons a xs ih => exact (aux a _).trans (ih.cons a)

/-- Relate actual interpreter maps to a total function, including
uniqueness and exclusion of every key outside the selected domain. -/
structure Table (m : Entries) (f : Fin n → Val) : Prop where
  unique : (mapDomain m).Nodup
  exactRows : ∀ k v, (k,v) ∈ m ↔ ∃ i, k = key i ∧ v = f i

def initialMap (n : Nat) (a : Val) :=
  sortEntries ((canonSet (atoms n)).map fun k => (k,a))

theorem initialTable (n : Nat) (a : Val) :
    Table (initialMap n a) (fun _ : Fin n => a) := by
  constructor
  · apply ((entries_perm _).map Prod.fst).nodup_iff.mpr
    simpa [List.map_map,Function.comp_def] using canonical (atoms_unique n)
  · intro k v
    simp only [initialMap, mem_sortEntries, List.mem_map, mem_canonSet, atoms_mem]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,eq⟩
      cases eq
      exact ⟨i,rfl,rfl⟩
    · rintro ⟨i,rfl,rfl⟩
      exact ⟨_,⟨i,rfl⟩,rfl⟩

variable {n : Nat} {m : Entries} {f : Fin n → Val}

theorem Table.read (t : Table m f) (i : Fin n) : mapLookup m (key i) = some (f i) := by
  have mem : key i ∈ mapDomain m :=
    List.mem_map.mpr ⟨_,(t.exactRows _ _).mpr ⟨i,rfl,rfl⟩,rfl⟩
  obtain ⟨v,h⟩ := mem_mapDomain_iff.mp mem
  obtain ⟨j,e,rfl⟩ := (t.exactRows _ _).mp (mapLookup_some_mem h)
  rw [← key_inj.mp e] at h
  exact h

def write (f : Fin n → Val) (p : Fin n) (a : Val) (i : Fin n) :=
  if i = p then a else f i

theorem Table.store (t : Table m f) (p : Fin n) (a : Val) :
    Table (updateMapEntries m (key p) a) (write f p a) := by
  constructor
  · apply ((entries_perm _).map Prod.fst).nodup_iff.mpr
    apply List.nodup_cons.mpr
    constructor
    · simp
    · exact (List.filter_sublist.map Prod.fst).nodup t.unique
  intro k v
  rw [mem_updateMapEntries]
  constructor
  · rintro (e | ⟨h,ne⟩)
    · cases e
      exact ⟨p,rfl,by simp [write]⟩
    · obtain ⟨i,rfl,rfl⟩ := (t.exactRows k v).mp h
      exact ⟨i,rfl,(ite_eq_right (mt key_inj.mpr ne)).symm⟩
  · rintro ⟨i,rfl,rfl⟩
    by_cases h : i = p
    · subst i; simp [write]
    · exact .inr ⟨(t.exactRows _ _).mpr ⟨i,rfl,ite_eq_right h⟩,mt key_inj.mp h⟩

def tabulate (n : Nat) (a : Val) : Outcomes :=
  retR (match rows (fun _ => .ok a) (canonSet (atoms n)) with
    | some kvs => .ok (.map (sortEntries kvs))
    | none => .err)

theorem tabulate_eq (n : Nat) (a : Val) :
    tabulate n a = ([.map (initialMap n a)],false) := by
  have aux (xs : List Val) : rows (fun _ => .ok a) xs = some (xs.map fun k => (k,a)) := by
    induction xs <;> simp_all [rows]
  unfold tabulate
  rw [aux]
  rfl

def represented (n : Nat) (v : Val) : Prop :=
  ∃ (m : Entries) (f : Fin n → Val), v = .map m ∧ Table m f

end F0029.Induction.Parametric
