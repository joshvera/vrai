import ChamTurn

namespace F0029.Cohort.Cham
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

theorem mix_defined (x y : Hue) : ∃ c, mix x y = .ok (hue c) := by
  have h : mix x y ∈ [Hue.blue,.red,.yellow,.faded].map (fun c => EvalRes.ok (hue c)) := by
    cases x <;> cases y <;> decide +kernel
  obtain ⟨c,_,eq⟩ := List.mem_map.mp h
  exact ⟨c,eq.symm⟩

def bump (r : Rows) (i : Who) (c : Hue) := put r i ⟨c,(r i).met + 1⟩

theorem bump_score (r : Rows) (i : Who) (c : Hue) :
    sum (bump r i c) = sum r + 1 := by
  cases i <;> simp [bump,put,sum] <;> omega

theorem bump_count (r : Rows) (i : Who) (c : Hue) (k : Who) :
    (bump r i c k).met = (r k).met + (if k = i then 1 else 0) := by
  by_cases eq : k = i <;> simp [bump,put,eq]

theorem paint_eq (r : Rows) (i : Who) (c : Hue) (lo : 0 ≤ (r i).met) (hi : (r i).met < 4) :
    paint (.ok (table r)) r i (hue c) = .ok (table (bump r i c)) := by
  rw [paint,checked (by omega) (by omega)]
  cases i <;> rfl

theorem wait_ok {r n} (h : Inv ⟨r,none,n⟩) (i : Who) : AllResults Valid (first r n i) := by
  apply AllResults.both
  · apply AllResults.guard
    intro test
    exact AllResults.give ⟨⟨r,some i,n⟩,⟨h.quota,fun _ => of_decide_eq_true test,h.bound,h.balance⟩,rfl⟩
  · change AllResults Valid (reqR (B (!decide (n < 4))) _)
    apply AllResults.guard
    intro _
    have same (k : Who) : (fade r i k).met = (r k).met := by
      unfold fade put; split <;> simp_all only
    refine AllResults.give ⟨⟨fade r i,none,n⟩,⟨h.quota,fun e => False.elim (e rfl),?_,?_⟩,rfl⟩
    · intro k
      simpa only [same] using h.bound k
    · simpa only [sum,same] using h.balance

theorem pair_ok {r j n} (h : Inv ⟨r,some j,n⟩) (i : Who) : AllResults Valid (meeting r n i j) := by
  apply AllResults.guard
  intro distinct
  have ne : j ≠ i := by intro eq; subst i; simp at distinct
  have small : n < 4 := h.pending (by simp)
  have pos : 0 ≤ n := h.quota.1
  have b (k : Who) : 0 ≤ (r k).met ∧ (r k).met ≤ n := h.bound k
  obtain ⟨c,color⟩ := mix_defined (r i).color (r j).color
  let u := bump r i c
  have same : u j = r j := by simp [u,bump,put,ne]
  have firstStep := paint_eq r i c (b i).1 (Int.lt_of_le_of_lt (b i).2 small)
  have secondStep := paint_eq u j c (by rw [same];exact (b j).1)
    (by rw [same];exact Int.lt_of_le_of_lt (b j).2 small)
  have write : paint (.ok (table u)) r j (hue c) = .ok (table (bump u j c)) := by
    unfold paint at secondStep ⊢
    rwa [same] at secondStep
  simp only [color,bindA,firstStep]
  rw [write,checked (by omega) (by omega)]
  refine AllResults.give ⟨⟨bump u j c,none,n+1⟩,⟨?_,fun e => False.elim (e rfl),?_,?_⟩,rfl⟩
  · change 0 ≤ n+1 ∧ n+1 ≤ 4
    omega
  · intro k
    have prior := b k
    change 0 ≤ (bump u j c k).met ∧ (bump u j c k).met ≤ n+1
    simp only [u,bump_count]
    by_cases e : k = j
    · simp only [e,ite_eq_right ne,ite_true]
      have priorJ := b j
      omega
    · rw [ite_eq_right e]
      split <;> omega
  · change sum (bump u j c) = 2 * (n+1)
    rw [bump_score,show sum u = _ from bump_score r i c,show sum r = 2*n from h.balance]
    omega

theorem closure {w} (h : Inv w) : AllResults Valid (game.source.successors (enc w)) := by
  have one (i : Who) : AllResults Valid (turn w i) := by
    obtain ⟨r,p,n⟩ := w
    cases p with
    | none =>
      rw [vacant]
      exact AllResults.guard fun _ => AllResults.both AllResults.empty (wait_ok h i)
    | some j =>
      rw [occupied]
      exact AllResults.guard fun _ => AllResults.both (pair_ok h i) AllResults.empty
  rw [turns]
  exact .both (one _) (.both (one _) (.both (one _) (.both (one _) .empty)))

#print axioms mix_defined
#print axioms pair_ok
#print axioms closure
end F0029.Cohort.Cham
