import Cover
open Cover
-- 1 copies of a lock-protected critical section, 3 places; every N processes per copy.
def net : Net := Net.mk [0, 1, 0] [true, false, false]
  [Tr.mk [1, 1, 0] [0, 0, 1], Tr.mk [0, 0, 1] [1, 1, 0]]
def bad : List Vec := [[0, 0, 2]]
def B : List Vec := [[0, 0, 2], [1, 1, 1], [2, 2, 0]]
theorem ok : check net bad B = true := by decide +kernel
theorem safe (n : Nat) (s : Vec) (h : Reach net n s) : ∀ x ∈ bad, le x s = false :=
  check_sound ok n s h
