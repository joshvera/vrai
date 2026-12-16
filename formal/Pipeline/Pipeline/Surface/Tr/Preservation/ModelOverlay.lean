import Surface.Check.Model

/-! Experimental F0019 / #249. The source meaning of a model layer is a
right-biased map. The checker mutates a packed array and a position index. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Extension
open _root_.Surface
open _root_.Surface.Check (modelKey)

abbrev Entry := _root_.Surface.ModelEntry
abbrev View := String → Option Entry

def write (v : View) (e : Entry) : View :=
  fun k => if modelKey e = k then some e else v k

def overlay (v : View) (es : List Entry) : View := es.foldl write v

def compose (ms : List ModelItem) : View :=
  ms.foldl (fun v m => overlay v m.entries) (fun _ => none)

/-- Every extension uses the same rule, including an extension of a child. -/
theorem extend (ms : List ModelItem) (m : ModelItem) :
    compose (ms ++ [m]) = overlay (compose ms) m.entries := by
  simp [compose]

/-- A child wins as a whole. Lists in settings are never concatenated. -/
theorem winner (v : View) (es : List Entry) (key : String) :
    overlay v es key = (es.reverse.find? fun e => modelKey e == key).or (v key) := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    change overlay (write v e) es key = _
    rw [ih,List.reverse_cons,List.find?_append]
    cases es.reverse.find? (fun x => modelKey x == key) with
    | some => rfl
    | none =>
      by_cases eq : modelKey e = key <;> simp [write,eq]

/-- Representation independent of entry positions. Every visible binding
exists, and every stored entry is the winner for its own key. -/
structure Represents (es : List Entry) (v : View) : Prop where
  sound : ∀ e ∈ es, v (modelKey e) = some e
  complete : ∀ k e, v k = some e → e ∈ es ∧ modelKey e = k

abbrev Slots := List (String × Nat)
abbrev Table := Array Entry × Slots

structure Indexed (t : Table) (v : View) : Prop where
  index : ∀ i e, t.1[i]? = some e → t.2.lookup (modelKey e) = some i
  valid : ∀ k i, t.2.lookup k = some i → ∃ e, t.1[i]? = some e ∧ modelKey e = k
  read : ∀ k, v k = (t.2.lookup k).bind (fun i => t.1[i]?)

variable {a : Array Entry} {ks : Slots} {v : View} {t : Table}

theorem Indexed.empty : Indexed (#[],[]) (fun _ => none) := by
  constructor <;> simp

theorem Indexed.represents (h : Indexed t v) : Represents t.1.toList v := by
  constructor
  · intro e mem
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at atI
    rw [h.read, h.index i e atI]
    exact atI
  · intro k e hit
    rw [h.read] at hit
    obtain ⟨i,pos,atI⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨x,atX,key⟩ := h.valid k i pos
    obtain rfl := Option.some.inj (atI.symm.trans atX)
    exact ⟨List.mem_iff_getElem?.mpr ⟨i,by rw [Array.getElem?_toList]; exact atI⟩,key⟩

theorem Indexed.replace (h : Indexed (a,ks) v) (e : Entry) {i : Nat}
    (slot : ks.lookup (modelKey e) = some i) :
    Indexed (a.set! i e,ks) (write v e) := by
  obtain ⟨old,hit,key⟩ := h.valid _ _ slot
  have lt : i < a.size := (Array.getElem?_eq_some_iff.mp hit).choose
  have get (j : Nat) : (a.set! i e)[j]? = if i = j then some e else a[j]? := by
    simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,lt]
  constructor
  · intro j x atJ
    change (a.set! i e)[j]? = some x at atJ
    rw [get] at atJ
    split at atJ
    · subst j; cases atJ; exact slot
    · exact h.index j _ atJ
  · intro k j pos
    obtain ⟨x,atJ,hx⟩ := h.valid _ _ pos
    change ∃ y, (a.set! i e)[j]? = some y ∧ modelKey y = k
    rw [get]
    split
    · subst j
      obtain rfl := Option.some.inj (hit.symm.trans atJ)
      exact ⟨e,rfl,key.symm.trans hx⟩
    · exact ⟨x,atJ,hx⟩
  · intro k
    simp only [write,h.read]
    split
    · subst k; simp only [slot,Option.bind_some,get,↓reduceIte]
    · rename_i ne
      cases pos : ks.lookup k with
      | none => rfl
      | some j =>
        have diff : i ≠ j := by
          intro eq
          subst j
          obtain ⟨x,atJ,hx⟩ := h.valid _ _ pos
          obtain rfl := Option.some.inj (hit.symm.trans atJ)
          exact ne (key.symm.trans hx)
        simp only [Option.bind_some,get,diff,↓reduceIte]

theorem Indexed.add (h : Indexed (a,ks) v) (e : Entry) (fresh : ks.lookup (modelKey e) = none) :
    Indexed (a.push e,ks ++ [(modelKey e,a.size)]) (write v e) := by
  have loc (k : String) : (ks ++ [(modelKey e,a.size)]).lookup k =
      if modelKey e = k then some a.size else ks.lookup k := by
    by_cases eq : modelKey e = k
    · subst k; simp [List.lookup_append,fresh,List.lookup]
    · simp [List.lookup_append,List.lookup,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq)]
  have small {k j} (pos : ks.lookup k = some j) : j < a.size := by
    obtain ⟨x,atJ,_⟩ := h.valid _ _ pos
    exact (Array.getElem?_eq_some_iff.mp atJ).choose
  constructor
  · intro i x hit
    simp only [Array.getElem?_push] at hit
    simp only [loc]
    split at hit
    · subst i; cases hit; simp
    · have pos : ks.lookup (modelKey x) = some i := h.index _ _ hit
      have ne : modelKey e ≠ modelKey x := fun eq => by rw [← eq,fresh] at pos; contradiction
      simp [ne,pos]
  · intro k i pos
    simp only [loc] at pos
    split at pos
    · cases pos; exact ⟨e,by simp,by assumption⟩
    · obtain ⟨x,atI,hx⟩ := h.valid _ _ pos
      exact ⟨x,by simp [Array.getElem?_push,Nat.ne_of_lt (small pos),show a[i]? = some x from atI],hx⟩
  · intro k
    simp only [write,h.read,loc]
    split
    · simp
    · cases pos : ks.lookup k with
      | none => rfl
      | some j => simp [Array.getElem?_push,Nat.ne_of_lt (small pos)]

end Pipeline.Surface.Tr.Fragment.Preservation.Extension
