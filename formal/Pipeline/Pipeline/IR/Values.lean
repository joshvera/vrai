import Pipeline.Model
import SpockIR.Order

/-!
# Typed TLA values as `spock_ir` values

`enc` maps a Typed TLA value to the IR value the lowering computes with: a pair is a 2-tuple,
`inl`/`inr` are constructors 0 and 1 (of type 0), an atom keeps its index and its IR type is
its block (`blockOf`, `Pipeline.atomOf`), so that a symmetry may permute
one block and leave another alone. `Canon` is the
form every value of a lowered run has: no bit vector, every set strictly increasing in
`Val.cmp`, every map strictly increasing by key.

* `cmp_enc`: on canonical values `enc` preserves the order (`TypedTLA.Val.tagRank` is numbered
  for it), so the IR's sorted sets and maps are the images of Typed TLA's.
* `enc_inj`: `enc` is injective on canonical values.

The second half is the list theory the simulation needs on the Typed TLA side: a strictly
increasing list is fixed by `sortVals` and `canonSet`, and is determined by its members.
-/

namespace Pipeline.IR

open TypedTLA

/-- The block of an atom, which is its IR type. `SpockIR.Val.cmp` ignores it, so the order of
atoms is the order of their indices on both sides. -/
def blockOf (a : Atom) : SpockIR.TypeId := a / blockSize

mutual
/-- The IR value of a Typed TLA value. Bit vectors have none (`Canon` excludes them). -/
def enc : Val → SpockIR.Val
  | .bool b => .bool b
  | .int n => .int n
  | .bv _ _ _ => .bool false
  | .atom a => .atom (blockOf a) a
  | .pair a b => .tuple [enc a, enc b]
  | .inl a => .ctor 0 0 [enc a]
  | .inr a => .ctor 0 1 [enc a]
  | .set xs => .set (encL xs)
  | .map es => .map (encP es)
  | .seq xs => .seq (encL xs)
def encL : List Val → List SpockIR.Val
  | [] => []
  | x :: xs => enc x :: encL xs
def encP : List (Val × Val) → List (SpockIR.Val × SpockIR.Val)
  | [] => []
  | (k, v) :: es => (enc k, enc v) :: encP es
end

/-- An entry of a map, encoded. -/
def encE (p : Val × Val) : SpockIR.Val × SpockIR.Val := (enc p.1, enc p.2)

theorem encL_eq_map : ∀ xs : List Val, encL xs = xs.map enc
  | [] => rfl
  | x :: xs => by simp [encL, encL_eq_map xs]

theorem encP_eq_map : ∀ es : List (Val × Val), encP es = es.map encE
  | [] => rfl
  | (k, v) :: es => by simp [encP, encE, encP_eq_map es]

/-- Strictly increasing in `Val.cmp`. -/
abbrev Inc (xs : List Val) : Prop := xs.Pairwise fun a b => Val.cmp a b = .lt

/-- Strictly increasing by key. -/
abbrev IncK (es : List (Val × Val)) : Prop := es.Pairwise fun p q => Val.cmp p.1 q.1 = .lt

mutual
/-- No bit vector; sets sorted and duplicate-free; maps sorted by key, each key once. -/
def Canon : Val → Prop
  | .bool _ | .int _ | .atom _ => True
  | .bv _ _ _ => False
  | .pair a b => Canon a ∧ Canon b
  | .inl a | .inr a => Canon a
  | .set xs => CanonL xs ∧ Inc xs
  | .map es => CanonP es ∧ IncK es
  | .seq xs => CanonL xs
def CanonL : List Val → Prop
  | [] => True
  | x :: xs => Canon x ∧ CanonL xs
def CanonP : List (Val × Val) → Prop
  | [] => True
  | (k, v) :: es => (Canon k ∧ Canon v) ∧ CanonP es
end

theorem canonL_iff : ∀ {xs : List Val}, CanonL xs ↔ ∀ x ∈ xs, Canon x
  | [] => by simp [CanonL]
  | x :: xs => by simp [CanonL, canonL_iff (xs := xs)]

theorem canonP_iff : ∀ {es : List (Val × Val)}, CanonP es ↔ ∀ p ∈ es, Canon p.1 ∧ Canon p.2
  | [] => by simp [CanonP]
  | (k, v) :: es => by simp [CanonP, canonP_iff (es := es)]

theorem length_encL (xs : List Val) : (encL xs).length = xs.length := by
  simp [encL_eq_map]

theorem length_encP (es : List (Val × Val)) : (encP es).length = es.length := by
  simp [encP_eq_map]

mutual
/-- **`enc` preserves the order.** -/
theorem cmp_enc : ∀ a b : Val, Canon a → Canon b →
    SpockIR.Val.cmp (enc a) (enc b) = Val.cmp a b := by
  intro a b ha hb
  cases a <;> cases b <;>
    first
    | exact ha.elim
    | exact hb.elim
    | simp only [enc, SpockIR.Val.cmp, Val.cmp, SpockIR.Val.tagRank, Val.tagRank]
    | skip
  all_goals first
    | rfl
    | skip
  · case pair.pair a₁ b₁ a₂ b₂ =>
    simp only [SpockIR.Val.cmpL, cmp_enc a₁ a₂ ha.1 hb.1, cmp_enc b₁ b₂ ha.2 hb.2]
    cases Val.cmp a₁ a₂ <;> cases Val.cmp b₁ b₂ <;> rfl
  · case inl.inl a b =>
    simp only [SpockIR.Val.cmpL, cmp_enc a b ha hb]; cases Val.cmp a b <;> rfl
  · case inr.inr a b =>
    simp only [SpockIR.Val.cmpL, cmp_enc a b ha hb]; cases Val.cmp a b <;> rfl
  · case set.set xs ys =>
    rw [length_encL, length_encL, cmpL_enc xs ys ha.1 hb.1]
    cases compare xs.length ys.length <;> rfl
  · case map.map xs ys =>
    rw [length_encP, length_encP, cmpP_enc xs ys ha.1 hb.1]
    cases compare xs.length ys.length <;> rfl
  · case seq.seq xs ys =>
    rw [length_encL, length_encL, cmpL_enc xs ys ha hb]
    cases compare xs.length ys.length <;> rfl

theorem cmpL_enc : ∀ xs ys : List Val, CanonL xs → CanonL ys →
    SpockIR.Val.cmpL (encL xs) (encL ys) = Val.cmpList xs ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, y :: ys, hx, hy => by
    simp only [encL, SpockIR.Val.cmpL, Val.cmpList, cmp_enc x y hx.1 hy.1,
      cmpL_enc xs ys hx.2 hy.2]
    cases Val.cmp x y <;> rfl

theorem cmpP_enc : ∀ xs ys : List (Val × Val), CanonP xs → CanonP ys →
    SpockIR.Val.cmpP (encP xs) (encP ys) = Val.cmpPairs xs ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | (k₁, v₁) :: xs, (k₂, v₂) :: ys, hx, hy => by
    simp only [encP, SpockIR.Val.cmpP, Val.cmpPairs, cmp_enc k₁ k₂ hx.1.1 hy.1.1,
      cmp_enc v₁ v₂ hx.1.2 hy.1.2, cmpP_enc xs ys hx.2 hy.2]
    cases Val.cmp k₁ k₂ <;> cases Val.cmp v₁ v₂ <;> rfl
end

/-- **`enc` is injective on canonical values.** -/
theorem enc_inj {a b : Val} (ha : Canon a) (hb : Canon b) (h : enc a = enc b) : a = b := by
  have := cmp_enc a b ha hb
  rw [h, SpockIR.Val.cmp_refl] at this
  exact (Val.cmp_eq_iff a b).1 this.symm

/-- The IR's equality test on encodings is Typed TLA's equality. -/
theorem cmp_enc_eq {a b : Val} (ha : Canon a) (hb : Canon b) :
    (SpockIR.Val.cmp (enc a) (enc b) == .eq) = decide (a = b) := by
  rw [cmp_enc a b ha hb]
  by_cases h : a = b
  · simp [h, (Val.cmp_eq_iff b b).2 rfl]
  · have : Val.cmp a b ≠ .eq := fun e => h ((Val.cmp_eq_iff a b).1 e)
    simp [h, this]

/-! ### Strictly increasing lists -/

theorem lt_irrefl' {x : Val} : Val.cmp x x ≠ .lt := Val.lt_irrefl x

theorem Inc.ne {xs : List Val} (h : Inc xs) : xs.Pairwise (· ≠ ·) :=
  h.imp fun {a b} hab (e : a = b) => lt_irrefl' (e ▸ hab)

/-- A strictly increasing list is determined by its members. -/
theorem Inc.ext : ∀ {xs ys : List Val}, Inc xs → Inc ys → (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by simpa using h y
  | x :: _, [], _, _, h => by simpa using h x
  | x :: xs, y :: ys, hx, hy, h => by
    have hx := List.pairwise_cons.1 hx
    have hy := List.pairwise_cons.1 hy
    have hxy : x = y := by
      have h1 := (h x).1 List.mem_cons_self
      have h2 := (h y).2 List.mem_cons_self
      rcases List.mem_cons.1 h1 with e | h1
      · exact e
      · rcases List.mem_cons.1 h2 with e | h2
        · exact e.symm
        · exact absurd (Val.cmp_lt_trans (hx.1 y h2) (hy.1 x h1)) lt_irrefl'
    subst hxy
    congr 1
    refine Inc.ext hx.2 hy.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with e | h'
      · exact absurd (e ▸ hx.1 z hz) lt_irrefl'
      · exact h'
    · rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with e | h'
      · exact absurd (e ▸ hy.1 z hz) lt_irrefl'
      · exact h'

theorem insertSorted_of_lt {x : Val} : ∀ {xs : List Val}, (∀ y ∈ xs, Val.cmp x y = .lt) →
    insertSorted x xs = x :: xs
  | [], _ => rfl
  | y :: ys, h => by
    have : Val.lt x y := h y List.mem_cons_self
    simp [insertSorted, this]

/-- `sortVals` fixes a strictly increasing list. -/
theorem sortVals_inc : ∀ {xs : List Val}, Inc xs → sortVals xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    have h := List.pairwise_cons.1 h
    rw [sortVals, sortVals_inc h.2, insertSorted_of_lt h.1]

theorem inc_dedupSorted : ∀ {xs : List Val}, IsSorted xs → Inc (dedupSorted xs)
  | [], _ => List.Pairwise.nil
  | [x], _ => by simp [dedupSorted]
  | x :: y :: rest, h => by
    have ih := inc_dedupSorted (xs := y :: rest) h.2
    simp only [dedupSorted]
    split
    · exact ih
    · next hne =>
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih⟩
      have hxy : Val.cmp x y = .lt := by
        rcases Val.lt_trichotomy x y with h' | h' | h'
        · exact h'
        · exact absurd h' hne
        · exact absurd h' (h.1 y List.mem_cons_self)
      rcases List.mem_cons.1 (mem_dedupSorted.1 hz) with e | hz'
      · exact e ▸ hxy
      · rcases Val.lt_trichotomy y z with h' | h' | h'
        · exact Val.cmp_lt_trans hxy h'
        · exact h' ▸ hxy
        · exact absurd h' (h.2.1 z hz')

theorem inc_canonSet (xs : List Val) : Inc (canonSet xs) := inc_dedupSorted (sortVals_sorted xs)

/-- `canonSet` is the strictly increasing list with the same members. -/
theorem canonSet_eq_of {xs ys : List Val} (hs : Inc ys) (hm : ∀ z, z ∈ ys ↔ z ∈ xs) :
    canonSet xs = ys :=
  Inc.ext (inc_canonSet xs) hs fun z => mem_canonSet.trans (hm z).symm

theorem canonSet_inc {xs : List Val} (h : Inc xs) : canonSet xs = xs :=
  canonSet_eq_of h fun _ => Iff.rfl

/-! ### Reading an encoding back -/

theorem enc_bool {v : Val} {b : Bool} (hv : Canon v) (h : enc v = .bool b) : v = .bool b := by
  cases v <;> simp only [enc, reduceCtorEq, SpockIR.Val.bool.injEq] at h
  · rw [h]
  · exact hv.elim

theorem enc_int {v : Val} {k : Int} (h : enc v = .int k) : v = .int k := by
  cases v <;> simp only [enc, reduceCtorEq, SpockIR.Val.int.injEq] at h
  rw [h]

theorem enc_set {v : Val} {ws : List SpockIR.Val} (h : enc v = .set ws) :
    ∃ xs, v = .set xs ∧ ws = encL xs := by
  cases v <;> simp only [enc, reduceCtorEq, SpockIR.Val.set.injEq] at h
  exact ⟨_, rfl, h.symm⟩

theorem enc_seq {v : Val} {ws : List SpockIR.Val} (h : enc v = .seq ws) :
    ∃ xs, v = .seq xs ∧ ws = encL xs := by
  cases v <;> simp only [enc, reduceCtorEq, SpockIR.Val.seq.injEq] at h
  exact ⟨_, rfl, h.symm⟩

theorem enc_map {v : Val} {ws : List (SpockIR.Val × SpockIR.Val)} (h : enc v = .map ws) :
    ∃ es, v = .map es ∧ ws = encP es := by
  cases v <;> simp only [enc, reduceCtorEq, SpockIR.Val.map.injEq] at h
  exact ⟨_, rfl, h.symm⟩

theorem enc_tuple {v : Val} {ws : List SpockIR.Val} (h : enc v = .tuple ws) :
    ∃ a b, v = .pair a b ∧ ws = [enc a, enc b] := by
  cases v <;> simp only [enc, reduceCtorEq, SpockIR.Val.tuple.injEq] at h
  exact ⟨_, _, rfl, h.symm⟩

theorem enc_ctor {v : Val} {t : SpockIR.TypeId} {i : Nat} {ws : List SpockIR.Val}
    (h : enc v = .ctor t i ws) :
    ∃ a, ws = [enc a] ∧ ((i = 0 ∧ v = .inl a) ∨ (i = 1 ∧ v = .inr a)) := by
  cases v <;> simp only [enc, reduceCtorEq, SpockIR.Val.ctor.injEq] at h
  · exact ⟨_, h.2.2.symm, Or.inl ⟨h.2.1.symm, rfl⟩⟩
  · exact ⟨_, h.2.2.symm, Or.inr ⟨h.2.1.symm, rfl⟩⟩

end Pipeline.IR
