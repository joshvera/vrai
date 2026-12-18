import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryFlow

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)
variable {α β κ : Type} [Support α] [Support β] {n : Focus}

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

theorem lookup [BEq κ] [LawfulBEq κ] [Support κ] {k : κ} {as : List (κ × α)}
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

variable {a : α} {b : β} {xs : List α} {t u : Check.Ty} {i : Nat}
theorem prod (h : Good n (a,b)) : Good n a ∧ Good n b := h
theorem uncons (h : Good n (a :: xs)) : Good n a ∧ Good n xs :=
  ⟨h _ (.head _),fun _ i => h _ (.tail _ i)⟩
theorem unsome (h : Good n (Option.some a)) : Good n a := h a rfl
theorem first {p : α × β} (h : Good n p) : Good n p.1 := h.1
theorem second {p : α × β} (h : Good n p) : Good n p.2 := h.2
theorem makePair (x : Good n a) (y : Good n b) : Good n (a,b) := ⟨x,y⟩
theorem yielding (v : Good n a) : Good n (ForInStep.yield a) := v
theorem done (v : Good n a) : Good n (ForInStep.done a) := v
theorem nil : Good n ([] : List α) := by intro a i; contradiction
theorem none : Good n (Option.none : Option α) := by intro a i; contradiction
theorem rewrite {x y : α} (eq : x = y) (v : Good n x) : Good n y := eq ▸ v
theorem branch {p : Prop} [Decidable p] {x y : α} (a : Good n x) (b : Good n y) :
    Good n (if p then x else y) := by split <;> assumption
end Good

theorem allList {xs : List α} (p : ∀ a : α, Good n a) : Good n xs := fun a _ => p a
theorem allOpt {x : Option α} (p : ∀ a : α, Good n a) : Good n x := fun a _ => p a
theorem allPair {p : α × β} (a : ∀ a : α, Good n a) (b : ∀ b : β, Good n b) : Good n p :=
  ⟨a _,b _⟩
theorem allStep {p : ForInStep α} (a : ∀ a : α, Good n a) : Good n p := by
  cases p <;> apply a

theorem allArray {xs : Array α} (h : ∀ a : α, Good n a) : Good n xs :=
  allList h

theorem allTable [BEq κ] [Hashable κ] {xs : Std.HashMap κ α} (h : ∀ a : α, Good n a) :
    Good n xs := fun _ => allOpt h

theorem Good.reverse {xs : List α} (h : Good n xs) : Good n xs.reverse :=
  fun _ i => h _ (List.mem_reverse.mp i)

theorem Good.filter {xs : List α} {f} (h : Good n xs) : Good n (xs.filter f) :=
  fun _ i => h _ (List.mem_filter.mp i).1

namespace Good
theorem optionMap {x : Option α} {f : α → β} (y : Good n x)
    (h : ∀ a, Good n a → Good n (f a)) : Good n (x.map f) := by
  cases x with
  | none => exact Good.none
  | some a => exact Good.some (h _ (unsome y))

theorem findSome {xs : List α} {f : α → Option β} (v : Good n xs)
    (h : ∀ a, Good n a → Good n (f a)) : Good n (xs.findSome? f) := by
  induction xs with
  | nil => exact Good.none
  | cons a xs ih =>
    rw [List.findSome?_cons]
    have hd := h _ (uncons v).1
    cases e : f a with
    | none => exact ih (uncons v).2
    | some b => rw [e] at hd; exact hd

theorem alternative {x : Option α} {f : Unit → Option α}
    (v : Good n x) (h : ∀ u, Good n (f u)) : Good n (x.orElse f) := by
  cases x with
  | some a => exact v
  | none => exact h ()

theorem getBang [Inhabited α] {x : Option α} (v : Good n x)
    (d : Good n (default : α)) : Good n x.get! := by
  cases x with
  | some a => exact unsome v
  | none => exact d

theorem fold {xs : List α} {f : β → α → β} {b} (x : Good n xs) (y : Good n b)
    (v : ∀ b a, Good n b → Good n a → Good n (f b a)) : Good n (xs.foldl f b) := by
  induction xs generalizing b with
  | nil => exact y
  | cons a xs ih => exact ih (uncons x).2 (v _ _ y (uncons x).1)

theorem toArray {xs : List α} (h : Good n xs) : Good n xs.toArray := by
  change Good n xs.toArray.toList; simpa using h

theorem arrayPush {xs : Array α} {a} (v : Good n xs) (b : Good n a) : Good n (xs.push a) := by
  change Good n (xs.push a).toList
  rw [Array.toList_push]
  exact append v (cons b nil)

theorem toList {xs : Array α} (h : Good n xs) : Good n xs.toList := h

theorem mapArray {xs : Array α} {f : α → β} (h : Good n xs)
    (hf : ∀ a, Good n a → Good n (f a)) : Good n (xs.map f) := by
  change Good n (xs.map f).toList
  rw [Array.toList_map]; exact listMap h hf

theorem setArray {xs : Array α} {i : Nat} {a} (h : Good n xs) (v : Good n a) :
    Good n (xs.set! i a) := by
  change Good n (xs.set! i a).toList
  rw [Array.toList_set!]
  change Good n xs.toList at h
  generalize xs.toList = l at *
  induction l generalizing i with
  | nil => exact nil
  | cons x l ih =>
    cases i
    · exact cons v (uncons h).2
    · exact cons (uncons h).1 (ih (uncons h).2)

theorem filt {xs : List α} {f : α → Option β} (h : Good n xs)
    (hf : ∀ a, Good n a → Good n (f a)) : Good n (xs.filterMap f) := by
  intro b m
  obtain ⟨a,i,e⟩ := List.mem_filterMap.mp m
  exact hf a (h _ i) b e

theorem modifyArray {xs : Array α} {i : Nat} {f : α → α} (h : Good n xs)
    (hf : ∀ a, Good n a → Good n (f a)) : Good n (xs.modify i f) := by
  intro b mem
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList, Array.getElem?_modify] at hj
  split at hj
  · obtain ⟨a,heq,e⟩ := Option.map_eq_some_iff.mp hj
    exact e ▸ hf a (arrayIndex ‹Good n xs› a heq)
  · exact arrayIndex h b hj

end Good

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary

