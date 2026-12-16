import TypedTLA.Bounded

/-! Experimental F0023. Universal safety obligations for the shapes in
TemporalInventory.md. The history bit belongs to a path, never just to a
user state. Deadlines instead quantify over all genuine changes. -/

namespace Pipeline.Ledger.Temporal
open TypedTLA

inductive History (α : Type) where
  | once (p : α)
  | historically (p : α)
  | since (p q : α)
  | prevDistinct (p : α)

inductive Request (α : Type) where
  | past (trigger : α) (h : History α)
  | deadline (k : Nat) (trigger goal : α)

variable {α S : Type}

namespace History

def formula (test : α → S → Bool) : History α → PastFormula S
  | .once p => .once (.state (fun s => test p s))
  | .historically p => .historically (.state (fun s => test p s))
  | .since p q => .since (.state (fun s => test p s)) (.state (fun s => test q s))
  | .prevDistinct p => .prevDistinct (.state (fun s => test p s))

def initial (test : α → S → Bool) (s : S) : History α → Bool
  | .once p | .historically p | .since _ p => test p s
  | .prevDistinct _ => false

def advance [DecidableEq S] (test : α → S → Bool) (s t : S) (bit : Bool) :
    History α → Bool
  | .once p => test p t || bit
  | .historically p => test p t && bit
  | .since p q => test q t || (test p t && bit)
  | .prevDistinct p => if s = t then bit else test p s

/-- The last distinct predecessor is unchanged on a stutter. On a change
it is the previous index, even if two states agree on every atom. -/
private theorem distinct_step (σ : Behavior S) (i : Nat) (P : S → Prop) :
    SatisfiesAt σ (i+1) (.prevDistinct (.state P)) ↔
    (σ i = σ (i+1) ∧ SatisfiesAt σ i (.prevDistinct (.state P))) ∨
    (σ i ≠ σ (i+1) ∧ P (σ i)) := by
  simp only [SatisfiesAt]
  constructor
  · rintro ⟨j, hj, ne, last, ok⟩
    by_cases h : j = i
    · subst j; exact .inr ⟨ne, ok⟩
    have eq := last i (by omega) (by omega)
    exact .inl ⟨eq, j, by omega, by rwa [eq], fun m lo hi => by
      rw [eq]; exact last m lo (by omega), ok⟩
  · rintro (⟨eq, j, hj, ne, last, ok⟩ | ⟨ne, ok⟩)
    · refine ⟨j, by omega, by rwa [← eq], ?_, ok⟩
      intro m lo hi
      by_cases h : m = i+1
      · rw [h]
      exact (last m lo (by omega)).trans eq
    · exact ⟨i, by omega, ne, fun m lo hi => congrArg σ (by omega), ok⟩

variable [DecidableEq S]

def run (h : History α) (test : α → S → Bool) (σ : Behavior S) : Nat → Bool
  | 0 => h.initial test (σ 0)
  | i+1 => h.advance test (σ i) (σ (i+1)) (run h test σ i)

/-- The bit is the indexed past formula, for every prefix of every behavior. -/
theorem exact_bit (h : History α) (test : α → S → Bool) (σ : Behavior S) (i : Nat) :
    h.run test σ i = true ↔ SatisfiesAt σ i (h.formula test) := by
  induction i with
  | zero =>
    cases h <;> simp [run, initial, formula, SatisfiesAt]
    intro _ m hm hz; omega
  | succ i ih =>
    rw [run]
    cases h with
    | once p =>
      rw [formula, once_recurrence]
      simp only [advance, Bool.or_eq_true, ih, formula, SatisfiesAt]
      simp
    | historically p =>
      rw [formula, historically_recurrence]
      simp only [advance, Bool.and_eq_true, ih, formula, SatisfiesAt]
      simp
    | since p q =>
      rw [formula, since_recurrence]
      simp only [advance, Bool.or_eq_true, Bool.and_eq_true, ih, formula, SatisfiesAt]
      simp
    | prevDistinct p =>
      rw [formula, distinct_step]
      by_cases e : σ i = σ (i+1) <;> simp [advance, e, ih, formula]

end History

/-- Specification independent of how the obligation is discharged. -/
def Meaning (M : TransitionSystem S) (test : α → S → Bool) : Request α → Prop
  | .past p h => ∀ σ, M.init (σ 0) → NextOrStutter M.next σ →
      SatisfiesAt σ 0 (.always (.imp (.state (fun s => test p s)) (h.formula test)))
  | .deadline k p q => ∀ s, M.init s → ∀ σ, ProgressValid M s σ →
      SatisfiesBounded σ 0 (.leadsToWithin k (.state (fun x => test p x))
        (.state (fun x => test q x)))

def Obligation [DecidableEq S] (M : TransitionSystem S) (test : α → S → Bool) :
    Request α → Prop
  | .past p h => ∀ σ, M.init (σ 0) → NextOrStutter M.next σ →
      ∀ i, test p (σ i) → h.run test σ i
  | .deadline k p q => ∀ s, M.init s → ∀ u, ReachableFrom M.next s u →
      test p u → boundedAF M (fun x => test q x) k u

theorem preservation [DecidableEq S] (M : TransitionSystem S) (test : α → S → Bool)
    (r : Request α) : Obligation M test r ↔ Meaning M test r := by
  cases r with
  | past p h => simp [Obligation, Meaning, History.exact_bit, SatisfiesAt]
  | deadline k p q => simp only [Obligation, Meaning, leadsToWithin_iff_dp]

end Pipeline.Ledger.Temporal
