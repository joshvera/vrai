import Discipline.BridgeSubst

/-!
# An unguarded behaviour, up to the first step that leaves the guard

`ofIR_behaviourG_iff` is about the guarded bound model. A driver, or the model with effects
that a validator replays, is not guarded: it steps wherever its actions do, also from a state
the constraints exclude, where `SafeG` says nothing. This file states what a guard's
hypotheses give of an unguarded behaviour: **as long as it stays within the guard it is a
behaviour of the IR model within the guard**, and the first step that leaves is still a step
of the IR. After that step nothing is claimed.

* `Within cf G b n`: the first state of `b` is one the guard keeps, and each of the first `n`
  steps is a stutter or a step the guard keeps, read on the IR states the worlds stand for.
* `ir_within_prefix`: a behaviour of the unguarded bound model that is within the guard for `n`
  steps agrees up to `n` with a behaviour of the IR within the guard (which stutters from `n`
  on), and its step `n` is a stutter or a step of the IR from that behaviour's state.
* `ir_behaviour_subst_within` (`EModel.behaviour_subst`): for a driver that simulates the IR's
  handler, every behaviour is matched index by index by a behaviour of the unguarded bound
  model, and each prefix of the match that is within the guard is a prefix of a behaviour of
  the IR within the guard, with the driver's data states and related handles.
* `Guard.OnData`, `ir_behaviour_subst_data`: for a guard that does not read the carrier, the
  bound is read on the driver's own data states.

The finite forms, for a log, are `ir_linesG` and `ir_attempts_pathG`
(`Discipline.BridgeDriver`) and `ir_explains_pathG`, `ir_acheck_soundG`
(`Discipline.BridgeValidator`).
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Prog (HSim World)
open TypedTLA (Behavior)

variable {L : Layout} {c : Ctx} {fuel : Nat} {labels : List Label} {t₀ : Val} {G : Guard}

/-- The behaviour `b` of worlds stays within the guard for its first `n` steps. -/
def Within (cf : List Nat) (G : Guard) (b : Behavior (Val × Val)) (n : Nat) : Prop :=
  G.init (join cf (b 0)) = true ∧
    ∀ k, k < n → b (k + 1) = b k ∨ G.step (join cf (b k)) (join cf (b (k + 1))) = true

/-- **An unguarded behaviour within the guard for `n` steps is, up to `n`, a behaviour of the
IR within the guard**, and its next step is a stutter or a step of the IR. `SafeG` is asked
only at states reached within the guard. -/
theorem ir_within_prefix (E : Emitted L c fuel labels t₀) (S : SafeG c fuel labels G)
    {b : Behavior (Val × Val)} (hb : (irSpec L c fuel labels t₀).IsBehavior b) {n : Nat}
    (hw : Within L.cf G b n) :
    ∃ e, IRBehaviorG c fuel labels G e ∧ (∀ k, k ≤ n → b k = split L.cf (e k)) ∧
      (∀ k, n ≤ k → e k = e n) ∧
      (b (n + 1) = b n ∨
        ∃ l ∈ labels, ∃ s', IRStep c fuel l (e n) s' ∧ b (n + 1) = split L.cf s') := by
  obtain ⟨⟨⟨s₀, hi₀, hd₀⟩, ht₀⟩, hnext⟩ := hb
  have hcar₀ := E.init _ hi₀
  have h0 : b 0 = split L.cf s₀ := by rw [split_fst hcar₀]; exact Prod.ext hd₀ ht₀
  have hj₀ : join L.cf (b 0) = s₀ := by rw [h0, join_split hcar₀]
  have hr₀ : IRReachG c fuel labels G s₀ := .init hi₀ (by rw [← hj₀]; exact hw.1)
  have hone : ∀ k s, IRReachG c fuel labels G s → b k = split L.cf s →
      b (k + 1) = b k ∨ ∃ l ∈ labels, ∃ s', IRStep c fuel l s s' ∧ b (k + 1) = split L.cf s' ∧
        join L.cf (b (k + 1)) = s' := by
    intro k s hr hk
    rcases hnext k with hn | heq
    · obtain ⟨l, hl, hst⟩ := (EModel.toSpec_next _ _ _ _ _).1 hn
      obtain ⟨t, ht⟩ := E.carrier_reach hr
      rw [hk] at hst
      obtain ⟨s', hst', he, t', ht'⟩ := ir_of_ofIR_step E.prog E.pair ht (S s hr l hl) hst
      exact Or.inr ⟨l, hl, s', hst', he, by rw [he, join_split ht']⟩
    · exact Or.inl heq
  have hall : ∀ k, k ≤ n →
      ∃ s, IRReachG c fuel labels G s ∧ b k = split L.cf s ∧ join L.cf (b k) = s := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨s₀, hr₀, h0, hj₀⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, hr, hbk, hj⟩ := ih (Nat.le_of_succ_le hk)
      rcases hone k s hr hbk with heq | ⟨l, hl, s', hst, he, hj'⟩
      · exact ⟨s, hr, heq.trans hbk, by rw [heq]; exact hj⟩
      · rcases hw.2 k hk with heq | hg
        · exact ⟨s, hr, heq.trans hbk, by rw [heq]; exact hj⟩
        · rw [hj, hj'] at hg
          exact ⟨s', .step hr hl hst hg, he, hj'⟩
  refine ⟨fun k => join L.cf (b (min k n)), ⟨⟨?_, ?_⟩, fun k => ?_⟩, fun k hk => ?_,
    fun k hk => ?_, ?_⟩
  · show IRInit c fuel (join L.cf (b (min 0 n)))
    rw [Nat.zero_min, hj₀]; exact hi₀
  · show G.init (join L.cf (b (min 0 n))) = true
    rw [Nat.zero_min]; exact hw.1
  · show (∃ l ∈ labels, IRStep c fuel l (join L.cf (b (min k n))) (join L.cf (b (min (k + 1) n))) ∧
        G.step (join L.cf (b (min k n))) (join L.cf (b (min (k + 1) n))) = true) ∨
      join L.cf (b (min (k + 1) n)) = join L.cf (b (min k n))
    by_cases hk : k < n
    · rw [Nat.min_eq_left (Nat.le_of_lt hk), Nat.min_eq_left hk]
      obtain ⟨s, hr, hbk, hj⟩ := hall k (Nat.le_of_lt hk)
      rcases hone k s hr hbk with heq | ⟨l, hl, s', hst, -, hj'⟩
      · exact Or.inr (congrArg (join L.cf) heq)
      · rcases hw.2 k hk with heq | hg
        · exact Or.inr (congrArg (join L.cf) heq)
        · exact Or.inl ⟨l, hl, by rw [hj, hj']; exact hst, hg⟩
    · rw [Nat.min_eq_right (Nat.le_of_not_lt hk),
        Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_lt hk))]
      exact Or.inr rfl
  · show b k = split L.cf (join L.cf (b (min k n)))
    obtain ⟨s, -, hbk, hj⟩ := hall k hk
    rw [Nat.min_eq_left hk, hj]; exact hbk
  · show join L.cf (b (min k n)) = join L.cf (b (min n n))
    rw [Nat.min_eq_right hk, Nat.min_self]
  · show b (n + 1) = b n ∨ ∃ l ∈ labels, ∃ s',
      IRStep c fuel l (join L.cf (b (min n n))) s' ∧ b (n + 1) = split L.cf s'
    obtain ⟨s, hr, hbk, hj⟩ := hall n (Nat.le_refl n)
    rcases hone n s hr hbk with heq | ⟨l, hl, s', hst, he, -⟩
    · exact Or.inl heq
    · exact Or.inr ⟨l, hl, s', by rw [Nat.min_self, hj]; exact hst, he⟩

variable {τ₁ : Type} {R : τ₁ → Val → Prop} {h₁ : Handler OpE τ₁ Err}

/-- **Handler substitution, up to the first step that leaves the guard.** A driver that
simulates the IR's handler is not guarded. Each of its behaviours is matched, index by index,
by a behaviour `b₂` of the unguarded bound model with the same data states and related handles;
and for every `n` such that `b₂` is within the guard for `n` steps, the driver's first `n`
steps are those of a behaviour of the IR within the guard. -/
theorem ir_behaviour_subst_within (E : Emitted L c fuel labels t₀) (S : SafeG c fuel labels G)
    (hh : HSim R h₁ (hd (L.den c fuel))) {I₁ : τ₁ → Prop} (hI : ∀ t₁, I₁ t₁ → R t₁ t₀)
    {b₁ : Behavior (Val × τ₁)}
    (hb : ((EModel.ofIR L c fuel labels).toSpec h₁ I₁).IsBehavior b₁) :
    ∃ b₂, (irSpec L c fuel labels t₀).IsBehavior b₂ ∧ (∀ k, World R (b₁ k) (b₂ k)) ∧
      ∀ n, Within L.cf G b₂ n → ∃ e, IRBehaviorG c fuel labels G e ∧
        ∀ k, k ≤ n → (b₁ k).1 = plugL L.cf (e k) P ∧
          ∃ t, carrierL L.cf (e k) = some t ∧ R (b₁ k).2 t := by
  obtain ⟨b₂, hb₂, hW⟩ := EModel.behaviour_subst (I₂ := (· = t₀)) _ hh
    (fun t₁ h => ⟨t₀, rfl, hI t₁ h⟩) hb
  refine ⟨b₂, hb₂, hW, fun n hw => ?_⟩
  obtain ⟨e, he, hk, -⟩ := ir_within_prefix E S hb₂ hw
  exact ⟨e, he, fun k hkn => E.world_reach (he.reach k) (hk k hkn ▸ hW k)⟩

/-- A guard that does not read the carrier field `cf`. -/
def Guard.OnData (G : Guard) (cf : List Nat) : Prop :=
  (∀ s t, G.init (plugL cf s t) = G.init (plugL cf s P)) ∧
    ∀ s s' t t', G.step (plugL cf s t) (plugL cf s' t') = G.step (plugL cf s P) (plugL cf s' P)

/-- **Handler substitution within a guard on the data**, the bound read on the driver. For a
guard that does not read the carrier: if the driver's first data state is one the guard keeps
and each of its first `n` steps is one the guard keeps, its first `n` steps are those of a
behaviour of the IR within the guard, with the same data states and related handles. -/
theorem ir_behaviour_subst_data (E : Emitted L c fuel labels t₀) (S : SafeG c fuel labels G)
    (hh : HSim R h₁ (hd (L.den c fuel))) {I₁ : τ₁ → Prop} (hI : ∀ t₁, I₁ t₁ → R t₁ t₀)
    (hG : G.OnData L.cf) {b₁ : Behavior (Val × τ₁)}
    (hb : ((EModel.ofIR L c fuel labels).toSpec h₁ I₁).IsBehavior b₁) {n : Nat}
    (h0 : G.init (plugL L.cf (b₁ 0).1 P) = true)
    (hn : ∀ k, k < n → G.step (plugL L.cf (b₁ k).1 P) (plugL L.cf (b₁ (k + 1)).1 P) = true) :
    ∃ e, IRBehaviorG c fuel labels G e ∧ ∀ k, k ≤ n → (b₁ k).1 = plugL L.cf (e k) P ∧
      ∃ t, carrierL L.cf (e k) = some t ∧ R (b₁ k).2 t := by
  obtain ⟨b₂, -, hW, hpre⟩ := ir_behaviour_subst_within E S hh hI hb
  refine hpre n ⟨?_, fun k hk => Or.inr ?_⟩
  · rw [join, hG.1, ← (hW 0).1]; exact h0
  · rw [join, join, hG.2, ← (hW k).1, ← (hW (k + 1)).1]; exact hn k hk

end Discipline
