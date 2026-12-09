import SpockIR.Value
import Std

/-!
# Spock's order on values of one type

`Val.cmp` compares atoms by index and ignores the type ids of atoms, structs and constructors:
on values of different types it is not an order that renaming respects, and `cmp a b = .eq`
does not mean `a = b`. This file states when it does.

* `compat a b`: `a` and `b` have the same shape and the same type ids, their elements pairwise
  (a set's, a sequence's and a map's elements all against all). It is symmetric
  (`compat_comm`), not transitive (an empty set is compatible with every set).
* `eq_of_cmp_eq`, `cmp_eq_iff`: on compatible values `cmp a b = .eq` is `a = b`.
* `cmp_refl`, `cmp_swap`, `lt_trans`: the order laws; transitivity on three pairwise compatible
  values.
-/

namespace SpockIR

namespace Val

/-! ### The order: reflexive and oriented -/

mutual
theorem cmp_refl : ∀ a : Val, cmp a a = .eq
  | .bool _ | .int _ | .atom _ _ => by simp [cmp]
  | .struct _ xs | .tuple xs => by simp [cmp, cmpL_refl xs]
  | .ctor _ _ xs => by simp [cmp, cmpL_refl xs]
  | .set xs | .seq xs => by simp [cmp, cmpL_refl xs]
  | .map es => by simp [cmp, cmpP_refl es]

theorem cmpL_refl : ∀ as : List Val, cmpL as as = .eq
  | [] => by simp [cmpL]
  | a :: as => by simp [cmpL, cmp_refl a, cmpL_refl as]

theorem cmpP_refl : ∀ es : List (Val × Val), cmpP es es = .eq
  | [] => by simp [cmpP]
  | (a, x) :: es => by simp [cmpP, cmp_refl a, cmp_refl x, cmpP_refl es]
end

theorem swap_lex {o o' p p' : Ordering} (h : o' = o.swap) (hp : p' = p.swap) :
    (match o' with | .eq => p' | o => o) = (match o with | .eq => p | o => o).swap := by
  subst h hp; cases o <;> rfl

mutual
theorem cmp_swap : ∀ a b : Val, cmp b a = (cmp a b).swap
  | .bool x, b => by
    cases b <;> first
      | (simp only [cmp]; exact Std.OrientedOrd.eq_swap)
      | rfl
  | .int x, b => by
    cases b <;> first
      | (simp only [cmp]; exact Std.OrientedOrd.eq_swap)
      | rfl
  | .atom _ x, b => by
    cases b <;> first
      | (simp only [cmp]; exact Std.OrientedOrd.eq_swap)
      | rfl
  | .struct _ xs, b => by
    cases b with
    | struct _ ys => simp only [cmp]; exact cmpL_swap xs ys
    | _ => rfl
  | .ctor _ i xs, b => by
    cases b with
    | ctor _ j ys => simp only [cmp]; exact swap_lex Std.OrientedOrd.eq_swap (cmpL_swap xs ys)
    | _ => rfl
  | .tuple xs, b => by
    cases b with
    | tuple ys => simp only [cmp]; exact cmpL_swap xs ys
    | _ => rfl
  | .set xs, b => by
    cases b with
    | set ys => simp only [cmp]; exact swap_lex Std.OrientedOrd.eq_swap (cmpL_swap xs ys)
    | _ => rfl
  | .seq xs, b => by
    cases b with
    | seq ys => simp only [cmp]; exact swap_lex Std.OrientedOrd.eq_swap (cmpL_swap xs ys)
    | _ => rfl
  | .map xs, b => by
    cases b with
    | map ys => simp only [cmp]; exact swap_lex Std.OrientedOrd.eq_swap (cmpP_swap xs ys)
    | _ => rfl

theorem cmpL_swap : ∀ as bs : List Val, cmpL bs as = (cmpL as bs).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [cmpL]; exact swap_lex (cmp_swap a b) (cmpL_swap as bs)

theorem cmpP_swap : ∀ as bs : List (Val × Val), cmpP bs as = (cmpP as bs).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (a, x) :: as, (b, y) :: bs => by
    simp only [cmpP]
    exact swap_lex (cmp_swap a b) (swap_lex (cmp_swap x y) (cmpP_swap as bs))
end

theorem cmp_eq_comm {a b : Val} : cmp a b = .eq ↔ cmp b a = .eq := by
  rw [cmp_swap a b]; cases cmp a b <;> simp

theorem cmp_gt_iff {a b : Val} : cmp a b = .gt ↔ cmp b a = .lt := by
  rw [cmp_swap b a]; cases cmp b a <;> simp

theorem cmp_lt_irrefl {a : Val} : cmp a a ≠ .lt := by simp [cmp_refl]

/-! ### Compatible values

`compat a b`: `a` and `b` have one shape, with atoms, structs and constructors of the same
types at the same places. Elements of two sets (sequences, maps) are compared pair by pair, so
an empty collection is compatible with every collection of its kind: the relation is symmetric
and not transitive. `compat a a` says that `a` is homogeneous. Values of one type are
compatible; the symmetric evaluator checks it where the plain one compares values. -/

mutual
def compat : Val → Val → Bool
  | .bool _, .bool _ => true
  | .int _, .int _ => true
  | .atom t _, .atom t' _ => t == t'
  | .struct t xs, .struct t' ys => t == t' && compatZ xs ys
  | .ctor t i xs, .ctor t' j ys => t == t' && (i != j || compatZ xs ys)
  | .tuple xs, .tuple ys => compatZ xs ys
  | .set xs, .set ys => compatA xs ys
  | .seq xs, .seq ys => compatA xs ys
  | .map xs, .map ys => compatP xs ys
  | _, _ => false

/-- Field by field, the same number of fields. -/
def compatZ : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => compat x y && compatZ xs ys
  | _, _ => false

/-- Every element of the first with every element of the second. -/
def compatA : List Val → List Val → Bool
  | [], _ => true
  | x :: xs, ys => ys.all (compat x) && compatA xs ys
termination_by structural xs => xs

/-- Every key with every key, every value with every value. -/
def compatP : List (Val × Val) → List (Val × Val) → Bool
  | [], _ => true
  | (k, v) :: es, fs => fs.all (fun f => compat k f.1 && compat v f.2) && compatP es fs
end

theorem compatA_iff {xs ys : List Val} :
    compatA xs ys = true ↔ ∀ x ∈ xs, ∀ y ∈ ys, compat x y = true := by
  induction xs with
  | nil => simp [compatA]
  | cons x xs ih => simp [compatA, ih]

theorem compatP_iff {es fs : List (Val × Val)} :
    compatP es fs = true ↔
      ∀ e ∈ es, ∀ f ∈ fs, compat e.1 f.1 = true ∧ compat e.2 f.2 = true := by
  induction es with
  | nil => simp [compatP]
  | cons e es ih => obtain ⟨k, v⟩ := e; simp [compatP, ih]

/-- Compatible at each common position. -/
def ZipC (xs ys : List Val) : Prop := ∀ p ∈ xs.zip ys, compat p.1 p.2 = true

theorem ZipC.cons {x y : Val} {xs ys : List Val} (h : ZipC (x :: xs) (y :: ys)) :
    compat x y = true ∧ ZipC xs ys :=
  ⟨h (x, y) (by simp), fun p hp => h p (by simp [hp])⟩

theorem zipC_of_compatZ : ∀ {xs ys : List Val}, compatZ xs ys = true → ZipC xs ys
  | [], _, _ => by simp [ZipC]
  | _ :: _, [], _ => by simp [ZipC]
  | x :: xs, y :: ys, h => by
    simp only [compatZ, Bool.and_eq_true] at h
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact zipC_of_compatZ h.2 p hp

theorem zipC_of_compatA {xs ys : List Val} (h : compatA xs ys = true) : ZipC xs ys :=
  fun p hp => compatA_iff.1 h p.1 (List.of_mem_zip hp).1 p.2 (List.of_mem_zip hp).2

/-- Compatible at each common position, keys and values. -/
def ZipCP (xs ys : List (Val × Val)) : Prop :=
  ∀ p ∈ xs.zip ys, compat p.1.1 p.2.1 = true ∧ compat p.1.2 p.2.2 = true

theorem zipCP_of_compatP {xs ys : List (Val × Val)} (h : compatP xs ys = true) : ZipCP xs ys :=
  fun p hp => compatP_iff.1 h p.1 (List.of_mem_zip hp).1 p.2 (List.of_mem_zip hp).2

theorem ZipCP.cons {x y : Val × Val} {xs ys : List (Val × Val)}
    (h : ZipCP (x :: xs) (y :: ys)) :
    (compat x.1 y.1 = true ∧ compat x.2 y.2 = true) ∧ ZipCP xs ys :=
  ⟨h (x, y) (by simp), fun p hp => h p (by simp [hp])⟩

theorem lex_eq {o p : Ordering} (h : (match o with | .eq => p | o => o) = .eq) :
    o = .eq ∧ p = .eq := by
  cases o <;> simp_all

/-! On compatible values, equal in the order is equal. -/

mutual
theorem eq_of_cmp_eq : ∀ a b : Val, compat a b = true → cmp a b = .eq → a = b
  | .bool x, b, hc, h => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hc
    simp only [cmp] at h; rw [Std.compare_eq_iff_eq.1 h]
  | .int x, b, hc, h => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hc
    simp only [cmp] at h; rw [Std.compare_eq_iff_eq.1 h]
  | .atom t x, b, hc, h => by
    cases b <;> simp only [compat, Bool.false_eq_true, beq_iff_eq] at hc
    simp only [cmp] at h; rw [Std.compare_eq_iff_eq.1 h, hc]
  | .struct t xs, b, hc, h => by
    cases b <;> simp only [compat, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    simp only [cmp] at h
    rw [hc.1, eqL_of_cmp_eq xs _ (zipC_of_compatZ hc.2) h]
  | .ctor t i xs, b, hc, h => by
    cases b <;> simp only [compat, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
    simp only [cmp] at h
    obtain ⟨h1, h2⟩ := lex_eq h
    have hi := Std.compare_eq_iff_eq.1 h1
    rw [hc.1, hi, eqL_of_cmp_eq xs _ (zipC_of_compatZ (hc.2.resolve_left (by simp [hi]))) h2]
  | .tuple xs, b, hc, h => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hc
    simp only [cmp] at h
    rw [eqL_of_cmp_eq xs _ (zipC_of_compatZ hc) h]
  | .set xs, b, hc, h => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hc
    simp only [cmp] at h
    rw [eqL_of_cmp_eq xs _ (zipC_of_compatA hc) (lex_eq h).2]
  | .seq xs, b, hc, h => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hc
    simp only [cmp] at h
    rw [eqL_of_cmp_eq xs _ (zipC_of_compatA hc) (lex_eq h).2]
  | .map xs, b, hc, h => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hc
    simp only [cmp] at h
    rw [eqP_of_cmp_eq xs _ (zipCP_of_compatP hc) (lex_eq h).2]

theorem eqL_of_cmp_eq : ∀ as bs : List Val, ZipC as bs → cmpL as bs = .eq → as = bs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [cmpL] at h
  | _ :: _, [], _, h => by simp [cmpL] at h
  | a :: as, b :: bs, hc, h => by
    simp only [cmpL] at h
    obtain ⟨h1, h2⟩ := lex_eq h
    rw [eq_of_cmp_eq a b hc.cons.1 h1, eqL_of_cmp_eq as bs hc.cons.2 h2]

theorem eqP_of_cmp_eq : ∀ as bs : List (Val × Val), ZipCP as bs → cmpP as bs = .eq → as = bs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [cmpP] at h
  | _ :: _, [], _, h => by simp [cmpP] at h
  | (a, x) :: as, (b, y) :: bs, hc, h => by
    simp only [cmpP] at h
    obtain ⟨h1, h2⟩ := lex_eq h
    obtain ⟨h2, h3⟩ := lex_eq h2
    rw [eq_of_cmp_eq a b hc.cons.1.1 h1, eq_of_cmp_eq x y hc.cons.1.2 h2,
      eqP_of_cmp_eq as bs hc.cons.2 h3]
end

theorem cmp_eq_iff {a b : Val} (h : compat a b = true) : cmp a b = .eq ↔ a = b :=
  ⟨eq_of_cmp_eq a b h, fun e => e ▸ cmp_refl a⟩

/-! `compat` is symmetric. -/

theorem compatA_cons_right (x : Val) : ∀ ys xs : List Val,
    compatA ys (x :: xs) = (ys.all (fun y => compat y x) && compatA ys xs)
  | [], _ => by simp [compatA]
  | y :: ys, xs => by
    simp only [compatA, List.all_cons, compatA_cons_right x ys xs]
    cases compat y x <;> cases xs.all (compat y) <;> simp

theorem compatP_cons_right (k v : Val) : ∀ es fs : List (Val × Val),
    compatP es ((k, v) :: fs) =
      (es.all (fun e => compat e.1 k && compat e.2 v) && compatP es fs)
  | [], _ => by simp [compatP]
  | (k', v') :: es, fs => by
    simp only [compatP, List.all_cons, compatP_cons_right k v es fs]
    cases compat k' k <;> cases compat v' v <;>
      cases fs.all (fun f => compat k' f.1 && compat v' f.2) <;> simp

theorem compatA_nil_right : ∀ xs : List Val, compatA xs [] = true
  | [] => rfl
  | _ :: xs => by simp [compatA, compatA_nil_right xs]

theorem compatP_nil_right : ∀ xs : List (Val × Val), compatP xs [] = true
  | [] => rfl
  | (_, _) :: xs => by simp [compatP, compatP_nil_right xs]

mutual
theorem compat_comm : ∀ a b : Val, compat a b = compat b a
  | .bool _, b => by cases b <;> rfl
  | .int _, b => by cases b <;> rfl
  | .atom t _, b => by
    cases b <;> first | rfl | (simp only [compat]; exact Bool.beq_comm)
  | .struct t xs, b => by
    cases b with
    | struct t' ys => simp only [compat, compatZ_comm xs ys, Bool.beq_comm (a := t)]
    | _ => rfl
  | .ctor t i xs, b => by
    cases b with
    | ctor t' j ys =>
      simp only [compat, compatZ_comm xs ys, Bool.beq_comm (a := t), bne, Bool.beq_comm (a := i)]
    | _ => rfl
  | .tuple xs, b => by
    cases b with
    | tuple ys => simp only [compat, compatZ_comm xs ys]
    | _ => rfl
  | .set xs, b => by
    cases b with
    | set ys => simp only [compat, compatA_comm xs ys]
    | _ => rfl
  | .seq xs, b => by
    cases b with
    | seq ys => simp only [compat, compatA_comm xs ys]
    | _ => rfl
  | .map xs, b => by
    cases b with
    | map ys => simp only [compat, compatP_comm xs ys]
    | _ => rfl

theorem compatZ_comm : ∀ xs ys : List Val, compatZ xs ys = compatZ ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp only [compatZ, compat_comm x y, compatZ_comm xs ys]

theorem compatA_comm : ∀ xs ys : List Val, compatA xs ys = compatA ys xs
  | [], ys => by simp [compatA, compatA_nil_right]
  | x :: xs, ys => by
    rw [compatA_cons_right, compatA, compatA_comm xs ys]
    congr 1
    exact List.all_congr rfl fun y => compat_comm x y

theorem compatP_comm : ∀ xs ys : List (Val × Val), compatP xs ys = compatP ys xs
  | [], ys => by simp [compatP, compatP_nil_right]
  | (k, v) :: xs, ys => by
    rw [compatP_cons_right, compatP, compatP_comm xs ys]
    congr 1
    exact List.all_congr rfl fun y => by rw [compat_comm k y.1, compat_comm v y.2]
end

/-! `<` is transitive on compatible values. -/

theorem lex_lt {o p : Ordering} (h : (match o with | .eq => p | o => o) = .lt) :
    o = .lt ∨ (o = .eq ∧ p = .lt) := by
  cases o <;> simp_all

theorem lex_trans {o₁ o₂ o₃ p₁ p₂ p₃ : Ordering}
    (h₁ : (match o₁ with | .eq => p₁ | o => o) = .lt)
    (h₂ : (match o₂ with | .eq => p₂ | o => o) = .lt)
    (hll : o₁ = .lt → o₂ = .lt → o₃ = .lt) (hle : o₁ = .lt → o₂ = .eq → o₃ = .lt)
    (hel : o₁ = .eq → o₂ = .lt → o₃ = .lt) (hee : o₁ = .eq → o₂ = .eq → o₃ = .eq)
    (hp : o₁ = .eq → o₂ = .eq → p₁ = .lt → p₂ = .lt → p₃ = .lt) :
    (match o₃ with | .eq => p₃ | o => o) = .lt := by
  rcases lex_lt h₁ with a | ⟨a, a'⟩ <;> rcases lex_lt h₂ with b | ⟨b, b'⟩
  · rw [hll a b]
  · rw [hle a b]
  · rw [hel a b]
  · rw [hee a b]; exact hp a b a' b'

theorem nat_lex_trans {i j k : Nat} {p₁ p₂ p₃ : Ordering}
    (h₁ : (match compare i j with | .eq => p₁ | o => o) = .lt)
    (h₂ : (match compare j k with | .eq => p₂ | o => o) = .lt)
    (hp : i = j → j = k → p₁ = .lt → p₂ = .lt → p₃ = .lt) :
    (match compare i k with | .eq => p₃ | o => o) = .lt := by
  refine lex_trans h₁ h₂ (fun a b => Std.TransCmp.lt_trans a b) (fun a b => ?_) (fun a b => ?_)
    (fun a b => ?_) fun a b => hp (Std.compare_eq_iff_eq.1 a) (Std.compare_eq_iff_eq.1 b)
  · rw [Std.compare_eq_iff_eq.1 b] at a; exact a
  · rw [Std.compare_eq_iff_eq.1 a]; exact b
  · rw [Std.compare_eq_iff_eq.1 a, Std.compare_eq_iff_eq.1 b]; exact Std.ReflCmp.compare_self

mutual
theorem lt_trans : ∀ a b c : Val, compat a b = true → compat b c = true → compat a c = true →
    cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
  | .bool x, b, c, hab, hbc, _, h₁, h₂ => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hab
    cases c <;> simp only [compat, Bool.false_eq_true] at hbc
    simp only [cmp] at h₁ h₂ ⊢; exact Std.TransCmp.lt_trans h₁ h₂
  | .int x, b, c, hab, hbc, _, h₁, h₂ => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hab
    cases c <;> simp only [compat, Bool.false_eq_true] at hbc
    simp only [cmp] at h₁ h₂ ⊢; exact Std.TransCmp.lt_trans h₁ h₂
  | .atom _ x, b, c, hab, hbc, _, h₁, h₂ => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hab
    cases c <;> simp only [compat, Bool.false_eq_true] at hbc
    simp only [cmp] at h₁ h₂ ⊢; exact Std.TransCmp.lt_trans h₁ h₂
  | .struct _ xs, b, c, hab, hbc, hac, h₁, h₂ => by
    cases b <;> simp only [compat, Bool.false_eq_true, Bool.and_eq_true] at hab
    cases c <;> simp only [compat, Bool.false_eq_true, Bool.and_eq_true] at hbc
    simp only [compat, Bool.and_eq_true] at hac
    simp only [cmp] at h₁ h₂ ⊢
    exact ltL_trans xs _ _ (zipC_of_compatZ hab.2) (zipC_of_compatZ hbc.2)
      (zipC_of_compatZ hac.2) h₁ h₂
  | .ctor _ i xs, b, c, hab, hbc, hac, h₁, h₂ => by
    cases b <;> simp only [compat, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at hab
    cases c <;> simp only [compat, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at hbc
    simp only [compat, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hac
    simp only [cmp] at h₁ h₂ ⊢
    refine nat_lex_trans h₁ h₂ fun hij hjk a b => ?_
    subst hij hjk
    exact ltL_trans xs _ _ (zipC_of_compatZ (hab.2.resolve_left (by simp)))
      (zipC_of_compatZ (hbc.2.resolve_left (by simp)))
      (zipC_of_compatZ (hac.2.resolve_left (by simp))) a b
  | .tuple xs, b, c, hab, hbc, hac, h₁, h₂ => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hab
    cases c <;> simp only [compat, Bool.false_eq_true] at hbc
    simp only [compat] at hac
    simp only [cmp] at h₁ h₂ ⊢
    exact ltL_trans xs _ _ (zipC_of_compatZ hab) (zipC_of_compatZ hbc) (zipC_of_compatZ hac) h₁ h₂
  | .set xs, b, c, hab, hbc, hac, h₁, h₂ => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hab
    cases c <;> simp only [compat, Bool.false_eq_true] at hbc
    simp only [compat] at hac
    simp only [cmp] at h₁ h₂ ⊢
    exact nat_lex_trans h₁ h₂ fun _ _ => ltL_trans xs _ _ (zipC_of_compatA hab)
      (zipC_of_compatA hbc) (zipC_of_compatA hac)
  | .seq xs, b, c, hab, hbc, hac, h₁, h₂ => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hab
    cases c <;> simp only [compat, Bool.false_eq_true] at hbc
    simp only [compat] at hac
    simp only [cmp] at h₁ h₂ ⊢
    exact nat_lex_trans h₁ h₂ fun _ _ => ltL_trans xs _ _ (zipC_of_compatA hab)
      (zipC_of_compatA hbc) (zipC_of_compatA hac)
  | .map xs, b, c, hab, hbc, hac, h₁, h₂ => by
    cases b <;> simp only [compat, Bool.false_eq_true] at hab
    cases c <;> simp only [compat, Bool.false_eq_true] at hbc
    simp only [compat] at hac
    simp only [cmp] at h₁ h₂ ⊢
    exact nat_lex_trans h₁ h₂ fun _ _ => ltP_trans xs _ _ (zipCP_of_compatP hab)
      (zipCP_of_compatP hbc) (zipCP_of_compatP hac)

theorem ltL_trans : ∀ as bs cs : List Val, ZipC as bs → ZipC bs cs → ZipC as cs →
    cmpL as bs = .lt → cmpL bs cs = .lt → cmpL as cs = .lt
  | [], [], _, _, _, _, h, _ => by simp [cmpL] at h
  | _, [], [], _, _, _, _, h => by simp [cmpL] at h
  | _ :: _, [], _, _, _, _, h, _ => by simp [cmpL] at h
  | _, _ :: _, [], _, _, _, _, h => by simp [cmpL] at h
  | [], _ :: _, _ :: _, _, _, _, _, _ => by simp [cmpL]
  | a :: as, b :: bs, c :: cs, hab, hbc, hac, h₁, h₂ => by
    simp only [cmpL] at h₁ h₂ ⊢
    refine lex_trans h₁ h₂ (lt_trans a b c hab.cons.1 hbc.cons.1 hac.cons.1) (fun x y => ?_)
      (fun x y => ?_) (fun x y => ?_) fun _ _ => ltL_trans as bs cs hab.cons.2 hbc.cons.2 hac.cons.2
    · rw [← eq_of_cmp_eq b c hbc.cons.1 y]; exact x
    · rw [eq_of_cmp_eq a b hab.cons.1 x]; exact y
    · rw [eq_of_cmp_eq a b hab.cons.1 x, eq_of_cmp_eq b c hbc.cons.1 y]; exact cmp_refl c

theorem ltP_trans : ∀ as bs cs : List (Val × Val), ZipCP as bs → ZipCP bs cs → ZipCP as cs →
    cmpP as bs = .lt → cmpP bs cs = .lt → cmpP as cs = .lt
  | [], [], _, _, _, _, h, _ => by simp [cmpP] at h
  | _, [], [], _, _, _, _, h => by simp [cmpP] at h
  | _ :: _, [], _, _, _, _, h, _ => by simp [cmpP] at h
  | _, _ :: _, [], _, _, _, _, h => by simp [cmpP] at h
  | [], _ :: _, _ :: _, _, _, _, _, _ => by simp [cmpP]
  | (a, x) :: as, (b, y) :: bs, (c, z) :: cs, hab, hbc, hac, h₁, h₂ => by
    simp only [cmpP] at h₁ h₂ ⊢
    refine lex_trans h₁ h₂ (lt_trans a b c hab.cons.1.1 hbc.cons.1.1 hac.cons.1.1) (fun u v => ?_)
      (fun u v => ?_) (fun u v => ?_) fun _ _ h₁ h₂ => ?_
    · rw [← eq_of_cmp_eq b c hbc.cons.1.1 v]; exact u
    · rw [eq_of_cmp_eq a b hab.cons.1.1 u]; exact v
    · rw [eq_of_cmp_eq a b hab.cons.1.1 u, eq_of_cmp_eq b c hbc.cons.1.1 v]; exact cmp_refl c
    · refine lex_trans h₁ h₂ (lt_trans x y z hab.cons.1.2 hbc.cons.1.2 hac.cons.1.2) (fun u v => ?_)
        (fun u v => ?_) (fun u v => ?_) fun _ _ => ltP_trans as bs cs hab.cons.2 hbc.cons.2 hac.cons.2
      · rw [← eq_of_cmp_eq y z hbc.cons.1.2 v]; exact u
      · rw [eq_of_cmp_eq x y hab.cons.1.2 u]; exact v
      · rw [eq_of_cmp_eq x y hab.cons.1.2 u, eq_of_cmp_eq y z hbc.cons.1.2 v]; exact cmp_refl z
end

end Val
end SpockIR
