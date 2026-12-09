import Composed.EffectAttemptDriver
import Composed.EffectAnswer

/-!
# Failed attempts after operations returned: the bounded validator theorem

A harness that goes on, writing nothing, after a run that failed after operations returned
(`Recover.worldOps`) leaves those operations in no line. `skip_world_ops` (`EffectFailed.lean`)
matches them by a reflexive and transitive gap of the model, which is a statement about the
logs the model explains: a closer for such a gap answers only where the gap's reach is finite.
This file gives the bounded form, the one the validator answers, from hypotheses on the
operations alone.

* `OpsLe x n`: every run of `x` performs at most `n` operations. It holds of no loop.
  `runL_counts` is the counting induction behind the file: an invariant indexed by the number
  of operations that returned.
* `skip_world_opsK`: every operation of the actions that returns is matched by at most `a`
  hidden steps of the model, and one that fails with an error the harness goes on after by at
  most `b`. Then a failed attempt at an action of at most `L` operations is matched by at most
  `m` hidden steps, for `a * L ≤ m` and `a * (L - 1) + b ≤ m`: a run that failed at an operation
  had at most `L - 1` operations return.
* **The validator** (`acheck_attempts_world_opsK`): with at most `k` failed attempts in a row
  and a closer for at most `j ≥ m * k` hidden steps, the validator does not reject the log.
  With `Hd.closerK` and a searchable model it answers (`attempts_world_opsK_answered`).
* The bound is in the number of operations, so an action with a loop is not covered: there the
  statement is `skip_world_ops`, about `Explains`.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

/-- Every run of the program performs at most `n` operations. No loop has such a bound. -/
def OpsLe : {α : Type} → Prog E σ ε α → Nat → Prop
  | _, .act _, _ => True
  | _, .op _, n => 1 ≤ n
  | _, .bind x f, n => ∃ a b, OpsLe x a ∧ (∀ r, OpsLe (f r) b) ∧ a + b ≤ n
  | _, .loop _ _, _ => False

theorem OpsLe.mono : ∀ {α : Type} {x : Prog E σ ε α} {n m : Nat}, OpsLe x n → n ≤ m → OpsLe x m
  | _, .act _, _, _, _, _ => trivial
  | _, .op _, _, _, h, hm => Nat.le_trans h hm
  | _, .bind x f, n, m, h, hm => by
    obtain ⟨a, b, hx, hf, hab⟩ : ∃ a b, OpsLe x a ∧ (∀ r, OpsLe (f r) b) ∧ a + b ≤ n := h
    exact show ∃ a b, OpsLe x a ∧ (∀ r, OpsLe (f r) b) ∧ a + b ≤ m from
      ⟨a, b, hx, hf, Nat.le_trans hab hm⟩
  | _, .loop _ _, _, _, h, _ => h.elim

theorem opsLe_lift {ρ : Type} (F : Lens ρ σ) :
    ∀ {α : Type} (x : Prog E σ ε α) {n : Nat}, OpsLe x n → OpsLe (lift F x) n
  | _, .act _, _, _ => trivial
  | _, .op _, _, h => h
  | _, .bind x f, n, h => by
    obtain ⟨a, b, hx, hf, hab⟩ : ∃ a b, OpsLe x a ∧ (∀ r, OpsLe (f r) b) ∧ a + b ≤ n := h
    exact show ∃ a b, OpsLe (lift F x) a ∧ (∀ r, OpsLe (lift F (f r)) b) ∧ a + b ≤ n from
      ⟨a, b, opsLe_lift F x hx, fun r => opsLe_lift F (f r) (hf r), hab⟩
  | _, .loop _ _, _, h => h.elim

/-- **The counting induction.** `I j f` is an invariant of the state after `j` operations
returned, before any failed (`f = false`) or after one did (`f = true`). The step-layer parts
keep `I j false`, an operation in `P` that returns takes `I j false` to `I (j + 1) false`, and
one that fails with an error in `K` takes it to `I j true`. Then a run that ends well, or fails
with an error in `K`, ends in `I (j + tr.length) f`, with `f = false` if it ended well; and
with a bound `n` on the operations of the program, `tr.length ≤ n`, strictly if `f = true`. -/
theorem runL_counts {h : Handler E σ ε} {I : Nat → Bool → σ → Prop} {K : ε → Prop}
    {P : (β : Type) → E β → Prop}
    (hok : ∀ β (c : E β) s b s' j, P β c → I j false s → (h β c).Run s (.ok b s') →
      I (j + 1) false s')
    (hop : ∀ β (c : E β) s e s' j, P β c → I j false s → K e → (h β c).Run s (.err e s') →
      I j true s')
    {x : Prog E σ ε α} {s : σ} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) :
    ∀ j, OpsSat P x → (∀ j, PartsKeep (I j false) x) → I j false s →
      (∀ e s', o = .err e s' → K e) →
      ∃ f, (∀ b s', o = .ok b s' → f = false) ∧ I (j + tr.length) f o.state ∧
        ∀ n, OpsLe x n → tr.length + f.toNat ≤ n := by
  induction hr with
  | act hx =>
    intro j _ hk hI _
    exact ⟨false, fun _ _ _ => rfl, hk j _ _ hI hx, fun n _ => Nat.zero_le n⟩
  | @op _ c s o hc =>
    intro j hp _ hI hK
    cases o with
    | ok b s' => exact ⟨false, fun _ _ _ => rfl, hok _ c _ _ _ j hp hI hc, fun n hn => hn⟩
    | err e s' =>
      exact ⟨true, fun _ _ he => (nomatch he), hop _ c _ _ _ j hp hI (hK e s' rfl) hc,
        fun n hn => hn⟩
  | @bindOk _ _ _ _ _ _ _ tr₁ tr₂ _ _ _ ih₁ ih₂ =>
    intro j hp hk hI hK
    obtain ⟨f₁, hf₁, hI₁, hn₁⟩ := ih₁ j hp.1 (fun j => (hk j).1) hI (fun _ _ he => nomatch he)
    cases hf₁ _ _ rfl
    obtain ⟨f, hf, hI₂, hn₂⟩ := ih₂ (j + tr₁.length) (hp.2 _) (fun j => (hk j).2 _) hI₁ hK
    refine ⟨f, hf, ?_, ?_⟩
    · rw [List.length_append, ← Nat.add_assoc]
      exact hI₂
    · rintro n ⟨a, b, hx, hfb, hab⟩
      have h₁ := hn₁ a hx
      have h₂ := hn₂ b (hfb _)
      simp only [Bool.toNat_false, Nat.add_zero] at h₁
      rw [List.length_append]
      omega
  | bindErr _ ih =>
    intro j hp hk hI hK
    obtain ⟨f, _, hI₁, hn₁⟩ := ih j hp.1 (fun j => (hk j).1) hI
      (fun e s' he => hK e s' (by cases he; rfl))
    refine ⟨f, fun _ _ he => (nomatch he), hI₁, ?_⟩
    rintro n ⟨a, b, hx, -, hab⟩
    have := hn₁ a hx
    omega
  | @loop _ _ k a _ _ _ _ ih =>
    intro j hp hk hI hK
    have hp' : OpsSat P (.bind (k a) (again k)) := ⟨hp _, fun r => by
      cases r with
      | inl a => exact hp
      | inr b => exact trivial⟩
    have hk' : ∀ j, PartsKeep (I j false) (.bind (k a) (again k)) := fun j => ⟨hk j _, fun r => by
      cases r with
      | inl a => exact hk j
      | inr b =>
        intro s o hI' ho
        rw [Act.run_pure] at ho
        subst ho
        exact hI'⟩
    obtain ⟨f, hf, hI₁, -⟩ := ih j hp' hk' hI hK
    exact ⟨f, hf, hI₁, fun _ hn => hn.elim⟩

section Ops

variable {ρ τ₁ τ₂ : Type} {keep : ε → Bool} {R : τ₁ → τ₂ → Prop} {H₂ : τ₂ → τ₂ → Prop}
  {h₁ : Handler E τ₁ ε} {P : (β : Type) → E β → Prop} {acts : Lab → Prog E ρ ε α}
  {a b L m : Nat}

/-- **From operations to attempts, bounded, for a harness that goes on after operations
returned.** Every operation in `P` of the driver that returns is matched by at most `a` steps
of `H₂` (`ho`), and one that fails with an error the harness goes on after by at most `b`
(`hf`). The actions have operations in `P` only, and at most `L` of them. Then a failed
attempt, wherever the run failed, is matched by at most `m` steps of `H₂` on the model's
handler state: `a * L ≤ m` for a run that failed in a step-layer part, `a * (L - 1) + b ≤ m`
for one that failed at an operation. -/
theorem skip_world_opsK (hP : ∀ l, OpsSat P (acts l)) (hL : ∀ l, OpsLe (acts l) L)
    (ho : ∀ β (c : E β), P β c → ∀ s₁ s₂ r s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.ok r s₁') →
      ∃ s₂', ReachK H₂ a s₂ s₂' ∧ R s₁' s₂')
    (hf : ∀ β (c : E β), P β c → ∀ s₁ s₂ e s₁', R s₁ s₂ → keep e = true →
      (h₁ β c).Run s₁ (.err e s₁') → ∃ s₂', ReachK H₂ b s₂ s₂' ∧ R s₁' s₂')
    (hm₁ : a * L ≤ m) (hm₂ : a * (L - 1) + b ≤ m) :
    GapSim (World R)
      (Skip (Recover.worldOps keep) (Handler.at (Lens.snd ρ τ₁) h₁) fun l => inWorld τ₁ (acts l))
      (ReachK (World (ρ := ρ) H₂) m) := by
  rintro w _ v hR ⟨lab, tr, e, t, hr, hk, rfl⟩
  let I : Nat → Bool → ρ × τ₁ → Prop := fun j f w' =>
    ∃ t₂, ReachK H₂ (a * j + if f then b else 0) v.2 t₂ ∧ R w'.2 t₂
  have hcount := runL_counts (I := I) (K := fun e => keep e = true)
    (P := P) ?_ ?_ hr 0 (opsSat_lift _ _ (hP lab))
    (fun j => partsKeep_inWorld (fun t => ∃ t₂, ReachK H₂ (a * j + 0) v.2 t₂ ∧ R t t₂)
      (acts lab))
    ⟨v.2, ReachK.refl _ _, hR.2⟩ (fun _ _ he => by cases he; exact hk)
  · obtain ⟨f, -, ⟨t₂, hg, hR'⟩, hn⟩ := hcount
    refine ⟨(v.1, t₂), ?_, hR.1, hR'⟩
    have hlen := hn L (opsLe_lift _ _ (hL lab))
    have hv : v = (v.1, v.2) := rfl
    rw [hv]
    refine (reachK_world hg v.1).mono (fun _ _ h => h) ?_
    rw [Nat.zero_add]
    cases f with
    | false =>
      simp only [Bool.toNat_false, Nat.add_zero] at hlen
      exact Nat.le_trans (Nat.mul_le_mul_left a hlen) hm₁
    | true =>
      simp only [Bool.toNat_true] at hlen
      refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left a ?_) b) hm₂
      omega
  · rintro β c s r s' j hp ⟨t₂, hg, hI⟩ hrun
    obtain ⟨o', ho', he⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) s _).1 hrun
    cases o' with
    | err _ _ => cases he
    | ok r' t' =>
      cases he
      obtain ⟨t₂', hg', hR'⟩ := ho β c hp _ _ _ _ hI ho'
      refine ⟨t₂', (hg.trans hg').mono (fun _ _ h => h) ?_, hR'⟩
      simp [Nat.mul_add]
  · rintro β c s e s' j hp ⟨t₂, hg, hI⟩ hKe hrun
    obtain ⟨o', ho', he⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) s _).1 hrun
    cases o' with
    | ok _ _ => cases he
    | err e' t' =>
      cases he
      obtain ⟨t₂', hg', hR'⟩ := hf β c hp _ _ _ _ hI hKe ho'
      refine ⟨t₂', (hg.trans hg').mono (fun _ _ h => h) ?_, hR'⟩
      simp

variable {h₂ : Handler E τ₂ ε} (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A)
  (view : ρ → Ob) {w : ρ × τ₁} {v : ρ × τ₂} {atts : List (Attempt Lab W Ob A)}
  {o₁ : AState (ρ × τ₁)} {k j : Nat}

include hh

/-- **The validator with a bounded closure does not reject the log of a driver whose harness
goes on after operations returned**, from hypotheses on the operations: `HSim` for the lines,
and the bounded matching of `skip_world_opsK` for the operations of abandoned runs. With at
most `k` failed attempts in a row, a closer for at most `j ≥ m * k` hidden steps will do.

The trade: the log does not say where an attempt failed, so the closer runs before every
entry, and the bound follows a `k` chosen ahead. The validator checks the log against the model
with up to `j` hidden steps at every gap, also where nothing failed, so it rejects fewer wrong
logs than the model alone, in logs with no failure too (`phantom_accepted_churn`,
`Examples/NetAttemptMarked.lean`). `mcheck_attempts_world_ops` (`EffectAttemptMarked.lean`) is
the statement for a log that marks the failed attempts: the closer runs at the marks only, for
`m` hidden steps, and `k` is gone. -/
theorem acheck_attempts_world_opsK (hP : ∀ l, OpsSat P (acts l)) (hL : ∀ l, OpsLe (acts l) L)
    (ho : ∀ β (c : E β), P β c → ∀ s₁ s₂ r s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.ok r s₁') →
      ∃ s₂', ReachK H₂ a s₂ s₂' ∧ R s₁' s₂')
    (hf : ∀ β (c : E β), P β c → ∀ s₁ s₂ e s₁', R s₁ s₂ → keep e = true →
      (h₁ β c).Run s₁ (.err e s₁') → ∃ s₂', ReachK H₂ b s₂ s₂' ∧ R s₁' s₂')
    (hm₁ : a * L ≤ m) (hm₂ : a * (L - 1) + b ≤ m) (hj : m * k ≤ j)
    (C : Closer (ρ × τ₂) (ReachK (World (ρ := ρ) H₂) j)) (hk : failsLe k 0 atts = true)
    (hR : World R w v)
    (hs : Steps (AttStep (Recover.worldOps keep) (Handler.at (Lens.snd ρ τ₁) h₁) M N
      (fun l => inWorld τ₁ (acts l)) (fun w => view w.1)) (.live w) atts o₁)
    {n : Nat} {res : AEnd (ρ × τ₂)}
    (hver : acheck C n (Handler.at (Lens.snd ρ τ₂) h₂) M N (fun l => inWorld τ₂ (acts l))
      (fun v => view v.1) [v] (logOf atts) = some res) :
    ∃ o₂, res.Has o₂ ∧ aGap (World R) o₁ o₂ :=
  acheck_attemptsK (hsim_world hh) M (fun l => psim_world R (acts l))
    (fun _ _ hR => congrArg view hR.1) N (skip_world_opsK hP hL ho hf hm₁ hm₂) hj C hk hR hs hver

/-- **And it answers**, for a searchable model and a hidden relation `Hd` of the world whose
steps are those of `H₂` on the handler's state and whose search for successors never gives up:
the validator with `Hd.closerK q j` answers on the log, with any fuel, and does not reject. -/
theorem attempts_world_opsK_answered (hP : ∀ l, OpsSat P (acts l)) (hL : ∀ l, OpsLe (acts l) L)
    (ho : ∀ β (c : E β), P β c → ∀ s₁ s₂ r s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.ok r s₁') →
      ∃ s₂', ReachK H₂ a s₂ s₂' ∧ R s₁' s₂')
    (hf : ∀ β (c : E β), P β c → ∀ s₁ s₂ e s₁', R s₁ s₂ → keep e = true →
      (h₁ β c).Run s₁ (.err e s₁') → ∃ s₂', ReachK H₂ b s₂ s₂' ∧ R s₁' s₂')
    (hm₁ : a * L ≤ m) (hm₂ : a * (L - 1) + b ≤ m) (hj : m * k ≤ j)
    (hS : Searchable (Handler.at (Lens.snd ρ τ₂) h₂) fun l => inWorld τ₂ (acts l))
    {Hd : Hidden (ρ × τ₂)} (hrel : ∀ u u', World (ρ := ρ) H₂ u u' → Hd.rel u u')
    (hg : ∀ q s, Hd.gave q s = false) (hk : failsLe k 0 atts = true) (hR : World R w v)
    (hs : Steps (AttStep (Recover.worldOps keep) (Handler.at (Lens.snd ρ τ₁) h₁) M N
      (fun l => inWorld τ₁ (acts l)) (fun w => view w.1)) (.live w) atts o₁) (n q : Nat) :
    ∃ res, acheck (Hd.closerK q j) n (Handler.at (Lens.snd ρ τ₂) h₂) M N
        (fun l => inWorld τ₂ (acts l)) (fun v => view v.1) [v] (logOf atts) = some res ∧
      ∃ o₂, res.Has o₂ ∧ aGap (World R) o₁ o₂ := by
  obtain ⟨res, hres⟩ := acheck_answers_closerK (N := N) (view := fun v : ρ × τ₂ => view v.1)
    (n := n) hS hg q j (logOf atts) [v]
  refine ⟨res, hres, ?_⟩
  exact acheck_attemptsK (hsim_world hh) M (fun l => psim_world R (acts l))
    (fun _ _ hR => congrArg view hR.1) N
    (fun u₁ u₁' u₂ hRu hsk =>
      let ⟨u₂', hg', hR'⟩ := skip_world_opsK hP hL ho hf hm₁ hm₂ u₁ u₁' u₂ hRu hsk
      ⟨u₂', hg'.mono hrel (Nat.le_refl m), hR'⟩)
    hj _ hk hR hs hres

end Ops

end Prog

end Composed
