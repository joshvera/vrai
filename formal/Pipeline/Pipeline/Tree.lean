import Pipeline.Model

/-!
# State sets as search trees

For kernel-checked runs past a few hundred states, list membership is the cost. A check takes
the state set as a binary tree and finds a state by descending with a comparison. Soundness
needs nothing about the tree: a descent that answers `true` stopped at a node the comparison
calls equal, so the state is in the tree, ordered or not, balanced or not, provided the
comparison's `.eq` is equality. An unordered tree only makes the check fail.

`Tree α` is generic in the states and the comparison: `VTree` is the tree of Typed TLA values
under `Val.cmp`, and the lowered checker uses IR values (`Pipeline.IR.Check`). `Tree.search` is
the structural breadth-first search both run inside the term.
-/

namespace Pipeline

open TypedTLA

inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)

namespace Tree

variable {α : Type}

def toList : Tree α → List α
  | leaf => []
  | node l x r => l.toList ++ x :: r.toList

def mem (cmp : α → α → Ordering) (y : α) : Tree α → Bool
  | leaf => false
  | node l x r => match cmp y x with
    | .lt => mem cmp y l
    | .eq => true
    | .gt => mem cmp y r

theorem mem_sound {cmp : α → α → Ordering} (hc : ∀ y x, cmp y x = .eq → y = x) {y : α} :
    ∀ {t : Tree α}, mem cmp y t = true → y ∈ t.toList
  | leaf, h => by simp [mem] at h
  | node l x r, h => by
    simp only [mem] at h
    simp only [toList, List.mem_append, List.mem_cons]
    split at h
    · exact Or.inl (mem_sound hc h)
    · next he => exact Or.inr (Or.inl (hc y x he))
    · exact Or.inr (Or.inr (mem_sound hc h))

/-- Every node satisfies `p`, structurally (the kernel reduces it without building a list). -/
def all (p : α → Bool) : Tree α → Bool
  | leaf => true
  | node l x r => all p l && p x && all p r

theorem all_sound {p : α → Bool} : ∀ {t : Tree α}, all p t = true → ∀ x ∈ t.toList, p x = true
  | leaf, _ => by simp [toList]
  | node l x r, h => by
    simp only [all, Bool.and_eq_true] at h
    intro y hy
    simp only [toList, List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact all_sound h.1.1 y hy
    · exact h.1.2
    · exact all_sound h.2 y hy

/-- The value at key `k` in a tree of pairs ordered by key. -/
def lookup {κ β : Type} (cmp : κ → κ → Ordering) (k : κ) : Tree (κ × β) → Option β
  | leaf => none
  | node l (k', v) r => match cmp k k' with
    | .lt => lookup cmp k l
    | .eq => some v
    | .gt => lookup cmp k r

/-- A balanced tree of a list (nothing depends on it being balanced). -/
def ofList [Inhabited α] (xs : List α) : Tree α :=
  go xs.toArray 0 xs.length (xs.length + 1)
where
  go (a : Array α) (lo hi : Nat) : Nat → Tree α
    | 0 => leaf
    | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        node (go a lo mid fuel) a[mid]! (go a (mid + 1) hi fuel)
      else leaf

/-- Insert by `cmp`; the flag says whether `y` was new. -/
def ins (cmp : α → α → Ordering) (y : α) : Tree α → Tree α × Bool
  | leaf => (node leaf y leaf, true)
  | node l x r => match cmp y x with
    | .lt => let p := ins cmp y l; (node p.1 x r, p.2)
    | .eq => (node l x r, false)
    | .gt => let p := ins cmp y r; (node l x p.1, p.2)

/-- A balanced tree of the first `n` elements of `xs`, structural on `fuel`. -/
def build : Nat → Nat → List α → Tree α × List α
  | 0, _, xs => (leaf, xs)
  | _, 0, xs => (leaf, xs)
  | fuel + 1, n + 1, xs =>
    match build fuel ((n + 1) / 2) xs with
    | (l, x :: rest) => match build fuel (n - (n + 1) / 2) rest with
      | (r, rest') => (node l x r, rest')
    | (l, []) => (l, [])

/-- The same elements, rebalanced (the kernel's lookups cost the tree's depth). -/
def rebal (t : Tree α) : Tree α := let xs := t.toList; (build (xs.length + 1) xs.length xs).1

/-! ### A structural breadth-first search (untrusted: a check follows it) -/

/-- Add the new states of `ys` to `t`, collecting them (the next frontier). -/
def addAll (cmp : α → α → Ordering) : List α → Tree α → List α → Tree α × List α
  | [], t, acc => (t, acc)
  | y :: ys, t, acc => match t.ins cmp y with
    | (t', true) => addAll cmp ys t' (y :: acc)
    | (t', false) => addAll cmp ys t' acc

/-- One breadth-first level. -/
def level (cmp : α → α → Ordering) (succ : α → List α) :
    List α → Tree α → List α → Tree α × List α
  | [], t, nxt => (t, nxt)
  | s :: rest, t, nxt =>
    match addAll cmp (succ s) t nxt with
    | (t', nxt') => level cmp succ rest t' nxt'

/-- Breadth-first search, structural on `fuel` levels, rebalancing after each level. -/
def bfs (cmp : α → α → Ordering) (succ : α → List α) : Nat → List α → Tree α → Tree α
  | 0, _, t => t
  | _, [], t => t
  | fuel + 1, fr, t => match level cmp succ fr t [] with
    | (t', nxt) => bfs cmp succ fuel nxt t'.rebal

/-- The states reachable from `inits` by `succ` within `fuel` levels. -/
def search (cmp : α → α → Ordering) (succ : α → List α) (inits : List α) (fuel : Nat) : Tree α :=
  match addAll cmp inits leaf [] with
  | (t, fr) => bfs cmp succ fuel fr t.rebal

end Tree

/-- A tree of Typed TLA values, searched by `Val.cmp`. -/
abbrev VTree := Tree Val

namespace VTree

abbrev mem (y : Val) (t : VTree) : Bool := Tree.mem Val.cmp y t

theorem mem_sound {y : Val} {t : VTree} (h : mem y t = true) : y ∈ t.toList :=
  Tree.mem_sound (fun y x => (Val.cmp_eq_iff y x).1) h

abbrev ins (y : Val) (t : VTree) : VTree × Bool := Tree.ins Val.cmp y t

theorem all_sound {p : Val → Bool} {t : VTree} (h : t.all p = true) : ∀ x ∈ t.toList, p x = true :=
  Tree.all_sound h

end VTree

end Pipeline
