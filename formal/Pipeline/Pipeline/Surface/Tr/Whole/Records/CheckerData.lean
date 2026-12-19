import Pipeline.Surface.Tr.Whole.Records.CheckerFlow

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
variable {α β κ : Type} [Bound α] [Bound β] {n m : Extent}

namespace Good

variable {x : α} {xs ys : List α} {ys' : List β}
theorem cons (a : Good n x) (tail : Good n xs) : Good n (x :: xs) := by
  intro b h; rcases List.mem_cons.mp h with rfl|i; exact a; exact tail _ i

theorem some (a : Good n x) : Good n (Option.some x) := by intro b h; cases h; exact a

theorem append (l : Good n xs) (r : Good n ys) : Good n (xs ++ ys) := by
  intro b i; exact (List.mem_append.mp i).elim (l _) (r _)

theorem listMap {f : α → β} (v : Good n xs) (h : ∀ x, Good n x → Good n (f x)) :
    Good n (xs.map f) := by
  intro b i; obtain ⟨a,j,rfl⟩ := List.mem_map.mp i; exact h a (v _ j)

theorem lookup [BEq κ] [LawfulBEq κ] [Bound κ] {k : κ} {as : List (κ × α)}
    (v : Good n as) : Good n (as.lookup k) := by
  intro a h
  obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp h
  exact (v (k,a) (by simp [e])).2

theorem zip (v : Good n xs) (w : Good n ys') : Good n (xs.zip ys') := by
  rintro ⟨a,b⟩ i
  have h := List.of_mem_zip i
  exact ⟨v _ h.1,w _ h.2⟩

theorem zipIdx {k} (v : Good n xs) : Good n (xs.zipIdx k) := by
  rintro ⟨a,b⟩ i; have h := (List.mem_zipIdx i).2.2; exact ⟨v _ (h.symm ▸ List.getElem_mem _),trivial⟩

theorem getD {v : Option α} (hv : Good n v) (hx : Good n x) : Good n (v.getD x) := by
  cases v with
  | none => exact hx
  | some a => exact hv a rfl

theorem find {f} (h : Good n xs) : Good n (xs.find? f) :=
  fun _ i => h _ (List.mem_of_find?_eq_some i)

theorem head {xs : List α} (h : Good n xs) : Good n xs.head? := by
  intro a e; cases xs <;> cases e; exact h _ (.head _)

theorem headBang [Inhabited α] (h : Good n xs) (d : Good n (default : α)) : Good n xs.head! := by
  cases xs
  · exact d
  · exact h _ (.head _)

theorem tail (h : Good n xs) : Good n xs.tail := by
  cases xs
  · exact h
  · exact fun a i => h a (.tail _ i)

theorem take {i} (h : Good n xs) : Good n (xs.take i) :=
  fun a mem => h a (List.mem_of_mem_take mem)

theorem index {i : Nat} (h : Good n xs) : Good n xs[i]? :=
  fun _ hit => h _ (List.mem_of_getElem? hit)

theorem arrayIndex {i : Nat} {a : Array α} (h : Good n a) : Good n a[i]? := by
  rw [← Array.getElem?_toList]
  exact index h

theorem bang [Inhabited α] {i : Nat} (h : Good n xs) (d : Good n (default : α)) :
    Good n xs[i]! := by
  rw [getElem!_def]; cases he : xs[i]? with
  | none => exact d
  | some a => exact h _ (List.mem_of_getElem? he)

theorem arrayBang [Inhabited α] {a : Array α} {i : Nat} (h : Good n a)
    (d : Good n (default : α)) : Good n a[i]! := by
  rw [getElem!_def]; cases he : a[i]? with
  | none => exact d
  | some x => exact (arrayIndex h) x he

theorem insert [BEq κ] [Hashable κ] [LawfulBEq κ] {k : κ} {map : Std.HashMap κ α}
    (h : Good n map) (a : Good n x) : Good n (map.insert k x) := by
  intro j; rw [Std.HashMap.get?_insert]; split
  · exact some a
  · exact h _

theorem read [BEq κ] [Hashable κ] {k : κ} {map : Std.HashMap κ α} (h : Good n map) :
    Good n (map.get? k) := h k

end Good

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
