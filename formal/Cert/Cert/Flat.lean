/-
The flat progress rule of `Progress.lean` is the one-level case of the lexicographic rule
of `ProgressLex.lean`: a passing flat check passes the lexicographic check. Std only.
-/
import Cert.ProgressLex

namespace LeslieSim

universe u v w x y

theorem allIdx_mono {α : Type u} {p q : Nat → α → Bool} (hpq : ∀ j a, p j a = true → q j a = true) :
    ∀ {L : List α} {k : Nat}, allIdx p L k = true → allIdx q L k = true
  | [], _, _ => rfl
  | _ :: _, _, h => by
    simp only [allIdx, Bool.and_eq_true] at h ⊢
    exact ⟨hpq _ _ h.1, allIdx_mono hpq h.2⟩

variable {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x} {κ : Type y}
  [DecidableEq σ] [DecidableEq τ] [DecidableEq O] [DecidableEq κ]
  {Q : σ → Prop} {C : action σ}

/-- A flat ranking as a one-level lexicographic ranking. -/
def Ranking.toLex (rk : Ranking κ) : LexRanking κ where
  depth := 1
  lv := fun n => [(rk.rank n, some (rk.help n))]

omit [DecidableEq τ] [DecidableEq O] in
/-- **Flat ⇒ lexicographic.** For any declaration `sf` of strongly fair helpers. -/
theorem ProgressOracle.check_toLex (p : ProgressOracle κ Q C) (o : CertOracle σ τ O ι)
    (c : Cert σ τ ι) (rk : Ranking κ) (sf : κ → Bool) (h : p.check o c rk = true) :
    p.lexCheck o c sf false rk.toLex = true := by
  simp only [ProgressOracle.check, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  simp only [ProgressOracle.lexCheck, ProgressOracle.lexCheckNode, List.all_eq_true,
    List.mem_range, Bool.and_eq_true]
  intro n hn
  obtain ⟨hnode, hedge⟩ := h n hn
  refine ⟨?_, allIdx_mono (fun j s' he => ?_) hedge⟩
  · simp only [ProgressOracle.nodeOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff] at hnode
    simp only [ProgressOracle.lexNodeOK, Ranking.toLex, List.length_singleton, Nat.le_refl,
      decide_true, Bool.true_and, lvOKl, lvOK, edgeLex, ↓reduceIte, Bool.and_true,
      Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true]
    cases hq : p.QB (c.st n)
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · rcases hnode.1 with h1 | h1
        · rw [hq] at h1; cases h1
        · exact h1
      · rcases hnode.2 with (h1 | h1) | h1
        · rw [hq] at h1; cases h1
        · exact Or.inl (by simpa using h1)
        · exact Or.inr h1
  · simp only [ProgressOracle.edgeOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff] at he
    obtain ⟨⟨hlt, hst⟩, he⟩ := he
    simp only [ProgressOracle.lexEdgeOK, Ranking.toLex, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, Bool.not_false, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff]
    refine ⟨⟨hlt, hst⟩, ?_⟩
    rcases he with ((h1 | h1) | h1) | ⟨⟨hle, hH⟩, hhelp⟩
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inl (Or.inr (Or.inr h1))
    · exact Or.inl (Or.inl (by simpa using h1))
    · refine Or.inr ?_
      by_cases heq : (rk.rank n, some (rk.help n)) =
          (rk.rank (c.tgt n j), some (rk.help (c.tgt n j)))
      · simp only [edgeLex, heq, ↓reduceIte, Bool.and_true, Bool.not_eq_true']
        have hr : rk.rank (c.tgt n j) = rk.rank n := (congrArg Prod.fst heq).symm
        rcases hH with h1 | h1
        · simpa using h1
        · omega
      · simp only [edgeLex, heq, ↓reduceIte, decide_eq_true_eq]
        refine Nat.lt_of_le_of_ne hle fun hr => heq ?_
        rcases hhelp with h1 | h1
        · omega
        · rw [hr, h1]

end LeslieSim
