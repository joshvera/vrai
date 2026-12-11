/-! Partial Boolean assignments as two bitmasks, which the kernel evaluates with its
arbitrary-precision `Nat` operations. Passing `A.set v b` on unevaluated is fastest:
forcing the masks through `Nat` pattern matching costs more than it saves. -/

namespace Lia

structure Asg where
  /-- Bit `v` set when variable `v` is assigned. -/
  mask : Nat
  /-- Bit `v` is the value of an assigned variable `v`. -/
  vals : Nat

namespace Asg

def empty : Asg := ⟨0, 0⟩

def get (A : Asg) (v : Nat) : Option Bool :=
  if A.mask.testBit v then some (A.vals.testBit v) else none

def set (A : Asg) (v : Nat) (b : Bool) : Asg :=
  ⟨A.mask ||| 2 ^ v, if b then A.vals ||| 2 ^ v else A.vals ^^^ (A.vals &&& 2 ^ v)⟩

theorem get_empty (v : Nat) : empty.get v = none := by
  simp [empty, get]

theorem get_set_eq (A : Asg) (v w : Nat) (b : Bool) :
    (A.set v b).get w = if v = w then some b else A.get w := by
  unfold get set
  by_cases hvw : v = w
  · subst hvw; cases b <;> simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  · cases b <;> simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hvw]

theorem get_set {A : Asg} {v w : Nat} {b c : Bool} (h : (A.set v b).get w = some c) :
    (w = v ∧ c = b) ∨ A.get w = some c := by
  rw [get_set_eq] at h
  by_cases hvw : v = w
  · simp [hvw] at h; left; exact ⟨hvw.symm, h.symm⟩
  · simp [hvw] at h; right; exact h

end Asg
end Lia
