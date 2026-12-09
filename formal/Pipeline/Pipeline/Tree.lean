import Pipeline.Check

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

end VTree

def checkTree (M : Model) (t : VTree) : Bool :=
  let i := evA (fun _ => none) M.init
  (!i.2 && !i.1.isEmpty && i.1.all (t.mem ·)) &&
  t.all fun s =>
    let r := evA (Model.env s) M.next
    (!r.2 && r.1.all (t.mem ·)) &&
    M.invs.all fun φ => match eval (Model.env s) φ with
      | .ok (.bool true) => true
      | _ => false

theorem checkTree_sound (M : Model) (t : VTree) (h : checkTree M t = true) : Safe M := by
  simp only [checkTree, evA_eq, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨hi, hne⟩, hiS⟩, hS⟩ := h
  have hS := VTree.all_sound hS
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hS
  have key : ∀ s, Reachable M.Init M.Next s → s ∈ t.toList := by
    intro s hr
    induction hr with
    | init h => exact VTree.mem_sound (hiS _ h)
    | step _ hstep ih =>
      rcases hstep with h | rfl
      · exact VTree.mem_sound ((hS _ ih).1.2 _ h)
      · exact ih
  refine ⟨hi, ?_, fun s hr => ?_⟩
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨s, hs⟩
  · have hs := hS s (key s hr)
    refine ⟨hs.1.1, fun φ hφ => ?_⟩
    have := hs.2 φ hφ
    split at this
    · next heq => exact heq
    · cases this

end Pipeline
#print axioms Pipeline.checkTree_sound
