import SubstringMachine
import Pipeline.IR.Values

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def keys (n : Nat) := makeRangeSet 0 (2 * (n : Int))

theorem keys_iff {n : Nat} {x : Val} :
    x ∈ keys n ↔ ∃ i : Nat, i ≤ 2*n ∧ x = .int i := by
  simp only [keys,makeRangeSet,ite_eq_right (show ¬2 * (n : Int) < 0 by omega),
    mem_canonSet,List.mem_map,Int.zero_add,List.mem_range]
  exact ⟨fun ⟨i,h,e⟩ => ⟨i,by omega,e.symm⟩,fun ⟨i,h,e⟩ => ⟨i,by omega,e.symm⟩⟩

structure Table (n : Nat) (m : Rows) (f : Nat → Nat) : Prop where
  domain : ∀ x, x ∈ mapDomain m ↔ x ∈ keys n
  values : ∀ x v, (x,v) ∈ m → ∃ i : Nat, i ≤ 2*n ∧ x = .int i ∧
    v = .int (dec (f i)) ∧ f i ≤ 2*n+1

def blank (n : Nat) : Rows :=
  (List.range (2*n+1)).map fun (i : Nat) => (Val.int i, Val.int (-1))

theorem blank_ok (n : Nat) : Table n (blank n) beginAt.f := by
  constructor
  · intro x
    simp only [mapDomain,blank,List.mem_map,List.mem_range,keys_iff]
    constructor
    · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
      exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨_,⟨i,by omega,rfl⟩,rfl⟩
  · intro x v hv
    obtain ⟨i,hi,e⟩ := List.mem_map.mp hv
    cases e
    have := List.mem_range.mp hi
    exact ⟨i,by omega,rfl,rfl,Nat.zero_le _⟩

variable {n : Nat} {m : Rows} {f : Nat → Nat}

theorem Table.read (t : Table n m f) {i : Nat} (hi : i ≤ 2*n) :
    mapLookup m (.int i) = some (.int (dec (f i))) ∧ f i ≤ 2*n+1 := by
  obtain ⟨v,h⟩ := mem_mapDomain_iff.mp ((t.domain _).mpr (keys_iff.mpr ⟨i,hi,rfl⟩))
  obtain ⟨j,_,eq,rfl,b⟩ := t.values _ _ (mapLookup_some_mem h)
  have : i = j := Int.ofNat_inj.mp (Val.int.inj eq)
  subst j
  exact ⟨h,b⟩

def update (m : Rows) (i v : Nat) := updateMapEntries m (.int i) (.int (dec v))

theorem Table.store (t : Table n m f) {i v : Nat} (hi : i ≤ 2*n) (hv : v ≤ 2*n+1) :
    Table n (update m i v) (write f i v) := by
  constructor
  · intro x
    rw [← t.domain]
    simp only [update,mapDomain,List.mem_map,mem_updateMapEntries]
    constructor
    · rintro ⟨p,h,rfl⟩
      rcases h with rfl|⟨h,_⟩
      · exact ⟨_,mapLookup_some_mem (t.read hi).1,rfl⟩
      · exact ⟨_,h,rfl⟩
    · rintro ⟨p,h,rfl⟩
      by_cases e : p.1 = .int i
      · exact ⟨_,.inl rfl,e.symm⟩
      · exact ⟨_,.inr ⟨h,e⟩,rfl⟩
  · intro x a ha
    rcases mem_updateMapEntries.mp ha with h | ⟨h,ne⟩
    · cases h
      exact ⟨i,hi,rfl,by simp [write],by simpa [write]⟩
    · obtain ⟨j,hj,rfl,rfl,b⟩ := t.values _ _ h
      have neq : j ≠ i := fun h => ne (congrArg (fun x : Nat => Val.int x) h)
      exact ⟨j,hj,rfl,by simp [write,neq],by simpa [write,neq]⟩

theorem Table.keys_eq (t : Table n m f) : canonSet (mapDomain m) = keys n := by
  apply IR.canonSet_eq_of _ (fun x => (t.domain x).symm)
  unfold keys makeRangeSet
  rw [ite_eq_right (show ¬2 * (n : Int) < 0 by omega)]
  exact IR.inc_canonSet _

#print axioms blank_ok
#print axioms Table.store
end F0029.Cohort.Substring.Booth
