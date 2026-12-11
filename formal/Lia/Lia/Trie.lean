/-! Binary tries keyed by `Nat` (0 at the root, `k + 1` under child `k % 2` at key `k / 2`),
small enough for the kernel to evaluate. -/

namespace Lia

inductive Trie (α : Type) where
  | nil
  | node (v : Option α) (l r : Trie α)

namespace Trie

def get {α} : Trie α → Nat → Option α
  | .nil, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, k + 1 => if k % 2 = 0 then get l (k / 2) else get r (k / 2)

/-- Passes `t` on in weak head normal form, so that the kernel evaluates tries as they are
built rather than as chains of pending inserts. -/
def withTrie {α β} (t : Trie α) (k : Trie α → β) : β :=
  match t with
  | .nil => k .nil
  | .node v l r => k (.node v l r)

theorem withTrie_eq {α β} (t : Trie α) (k : Trie α → β) : withTrie t k = k t := by
  cases t <;> rfl

/-- `insert f t k a`, where the fuel `f` bounds the key's depth; strict along the key's path. -/
def insert {α} : Nat → Trie α → Nat → α → Trie α
  | _, .nil, 0, a => .node (some a) .nil .nil
  | _, .node _ l r, 0, a => .node (some a) l r
  | 0, t, _ + 1, _ => t
  | f + 1, .nil, k + 1, a =>
    if k % 2 = 0 then withTrie (insert f .nil (k / 2) a) (fun c => .node none c .nil)
    else withTrie (insert f .nil (k / 2) a) (fun c => .node none .nil c)
  | f + 1, .node v l r, k + 1, a =>
    if k % 2 = 0 then withTrie (insert f l (k / 2) a) (fun c => .node v c r)
    else withTrie (insert f r (k / 2) a) (fun c => .node v l c)

theorem get_nil {α} (j : Nat) : (Trie.nil : Trie α).get j = none := by
  cases j <;> rfl

theorem get_insert {α} (f : Nat) (t : Trie α) (k : Nat) (a : α) (j : Nat) (b : α)
    (h : (insert f t k a).get j = some b) : (j = k ∧ b = a) ∨ t.get j = some b := by
  induction f generalizing t k j with
  | zero =>
    cases t <;> cases k <;> cases j <;> simp_all [insert, get]
  | succ f ih =>
    cases t with
    | nil =>
      cases k with
      | zero => cases j <;> simp_all [insert, get]
      | succ k =>
        cases j with
        | zero => simp [insert, withTrie_eq] at h; split at h <;> simp [get] at h
        | succ j =>
          simp only [insert, withTrie_eq] at h
          split at h
          · simp only [get] at h
            split at h
            · rcases ih _ _ _ h with ⟨h1, h2⟩ | h1
              · left; refine ⟨?_, h2⟩; omega
              · simp [get_nil] at h1
            · simp [get_nil] at h
          · simp only [get] at h
            split at h
            · simp [get_nil] at h
            · rcases ih _ _ _ h with ⟨h1, h2⟩ | h1
              · left; refine ⟨?_, h2⟩; omega
              · simp [get_nil] at h1
    | node v l r =>
      cases k with
      | zero => cases j <;> simp_all [insert, get]
      | succ k =>
        cases j with
        | zero => simp [insert, withTrie_eq] at h; split at h <;> simp_all [get]
        | succ j =>
          simp only [insert, withTrie_eq] at h
          split at h
          · simp only [get] at h ⊢
            split at h
            · rcases ih _ _ _ h with ⟨h1, h2⟩ | h1
              · left; refine ⟨?_, h2⟩; omega
              · right; simp_all
            · right; simp_all
          · simp only [get] at h ⊢
            split at h
            · right; simp_all
            · rcases ih _ _ _ h with ⟨h1, h2⟩ | h1
              · left; refine ⟨?_, h2⟩; omega
              · right; simp_all

end Trie
end Lia
