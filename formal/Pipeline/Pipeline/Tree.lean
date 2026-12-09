import Pipeline.Model

/-!
# State sets as search trees

For kernel-checked runs past a few hundred states, list membership is the cost. `checkTree`
takes the state set as a binary tree and finds a state by descending with `Val.cmp`. Its
soundness needs nothing about the tree: a descent that answers `true` stopped at an equal
node, so the state is in the tree, ordered or not, balanced or not. An unordered tree only
makes the check fail.
-/

namespace Pipeline

open TypedTLA

inductive VTree where
  | leaf
  | node (l : VTree) (x : Val) (r : VTree)

namespace VTree

def toList : VTree → List Val
  | leaf => []
  | node l x r => l.toList ++ x :: r.toList

def mem (y : Val) : VTree → Bool
  | leaf => false
  | node l x r => match Val.cmp y x with
    | .lt => mem y l
    | .eq => true
    | .gt => mem y r

theorem mem_sound {y : Val} : ∀ {t : VTree}, mem y t = true → y ∈ t.toList
  | leaf, h => by simp [mem] at h
  | node l x r, h => by
    simp only [mem] at h
    simp only [toList, List.mem_append, List.mem_cons]
    split at h
    · exact Or.inl (mem_sound h)
    · next he => exact Or.inr (Or.inl ((Val.cmp_eq_iff y x).1 he))
    · exact Or.inr (Or.inr (mem_sound h))

/-- Every node satisfies `p`, structurally (the kernel reduces it without building a list). -/
def all (p : Val → Bool) : VTree → Bool
  | leaf => true
  | node l x r => all p l && p x && all p r

theorem all_sound {p : Val → Bool} : ∀ {t : VTree}, all p t = true → ∀ x ∈ t.toList, p x = true
  | leaf, _ => by simp [toList]
  | node l x r, h => by
    simp only [all, Bool.and_eq_true] at h
    intro y hy
    simp only [toList, List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact all_sound h.1.1 y hy
    · exact h.1.2
    · exact all_sound h.2 y hy

/-- A balanced tree of a list (for the emitter; nothing depends on it being balanced). -/
def ofList (xs : List Val) : VTree :=
  go xs.toArray 0 xs.length (xs.length + 1)
where
  go (a : Array Val) (lo hi : Nat) : Nat → VTree
    | 0 => leaf
    | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        node (go a lo mid fuel) a[mid]! (go a (mid + 1) hi fuel)
      else leaf


/-- Insert by `Val.cmp`; the flag says whether `y` was new. -/
def ins (y : Val) : VTree → VTree × Bool
  | leaf => (node leaf y leaf, true)
  | node l x r => match Val.cmp y x with
    | .lt => let p := ins y l; (node p.1 x r, p.2)
    | .eq => (node l x r, false)
    | .gt => let p := ins y r; (node l x p.1, p.2)

/-- A balanced tree of the first `n` elements of `xs`, structural on `fuel`. -/
def build : Nat → Nat → List Val → VTree × List Val
  | 0, _, xs => (leaf, xs)
  | _, 0, xs => (leaf, xs)
  | fuel + 1, n + 1, xs =>
    match build fuel ((n + 1) / 2) xs with
    | (l, x :: rest) => match build fuel (n - (n + 1) / 2) rest with
      | (r, rest') => (node l x r, rest')
    | (l, []) => (l, [])

/-- The same elements, rebalanced (the kernel's lookups cost the tree's depth). -/
def rebal (t : VTree) : VTree := let xs := t.toList; (build (xs.length + 1) xs.length xs).1

end VTree

end Pipeline
