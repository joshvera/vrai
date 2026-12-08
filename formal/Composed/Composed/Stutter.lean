import Composed.System
import Composed.Lentil

/-!
# Divergent and blocked steps under the temporal layer

A step of an action can diverge, or stop at an empty choice (blocked: the miracle).
`Act.toTransition` gives such a run no transition. The other reading gives it a stutter step.
This file states when the two readings agree, in Typed TLA's logic and in Lentil's.

* In Typed TLA they agree on behaviours and on fairness. `□[Next]_v` admits a stutter anyway
  (`nextOrStutter_stutterAt`, `Spec.isBehavior_nextDiv`), and `WF`, `SF` and `Enabled` count
  only non-stuttering steps (`weakFair_stutterAt`, `strongFair_stutterAt`). So invariance needs
  no side condition (`Spec.inv_rule`), and total triples add that no action diverges in a
  reachable state (`Spec.inv_rule_total`). They differ on `Spec.Deadlocked`, which counts
  self-loops: a state where an action diverges and none steps is deadlocked over `Next` and
  not over `nextDiv` (`Spec.deadlocked_divergent_counterexample`).
* In Lentil they do not: `⟨A⟩` and `Enabled A` count stutters. Lentil's fairness of `A` is Typed
  TLA's when `A` has no stutter step, that is `∀ s, ¬ A s s` (`weak_fairness_iff_of_irrefl`,
  `strong_fairness_iff_of_irrefl`). Reading a divergent step as a stutter breaks the condition,
  and the correspondence with it (`weak_fairness_divStutter_counterexample`).
* Veil's spec `⌜Init⌝ ∧ □⟨Next⟩` (without its `□⌜Inv⌝` conjunct, see `Spec.IsExec`) has no
  stutter. Its executions are behaviours
  (`Spec.isExec_isBehavior`), so safety transfers (`Spec.inv_rule_exec`); the converse needs
  `Next` to be stutter-closed, `∀ s, Next s s` (`Spec.isExec_iff_of_refl`). Without it, a spec
  whose only action is blocked or divergent has no execution
  (`Spec.isExec_blocked_counterexample`, `Spec.isExec_divergent_counterexample`); reading
  divergence as a stutter gives the divergent spec an execution, and not the blocked one.
-/

namespace Composed

open TypedTLA Lentil

variable {S : Type}

/-- `A`, and a stutter step at the states in `D`. -/
def stutterAt (A : S → S → Prop) (D : S → Prop) (s s' : S) : Prop := A s s' ∨ (D s ∧ s' = s)

theorem nonStutterStep_stutterAt (A : S → S → Prop) (D : S → Prop) (s s' : S) :
    NonStutterStep (stutterAt A D) s s' ↔ NonStutterStep A s s' := by
  constructor
  · rintro ⟨h | ⟨_, heq⟩, hne⟩
    · exact ⟨h, hne⟩
    · exact absurd heq hne
  · rintro ⟨h, hne⟩
    exact ⟨Or.inl h, hne⟩

/-- `□[A]_v` does not see added stutter steps. -/
theorem nextOrStutter_stutterAt (A : S → S → Prop) (D : S → Prop) (b : Behavior S) :
    NextOrStutter (stutterAt A D) b ↔ NextOrStutter A b := by
  constructor
  · intro h i
    rcases h i with (h1 | ⟨_, h2⟩) | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inr h3
  · intro h i
    rcases h i with h1 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h3

theorem weakFair_congr {A B : S → S → Prop}
    (h : ∀ s s', NonStutterStep A s s' ↔ NonStutterStep B s s') (b : Behavior S) :
    WeakFair A b → WeakFair B b := by
  rintro (h1 | h2)
  · refine Or.inl (fun k => ?_)
    obtain ⟨m, hm, hne⟩ := h1 k
    refine ⟨m, hm, ?_⟩
    rintro ⟨s', hs⟩
    exact hne ⟨s', (h _ _).2 hs⟩
  · refine Or.inr (fun k => ?_)
    obtain ⟨m, hm, hs⟩ := h2 k
    exact ⟨m, hm, (h _ _).1 hs⟩

theorem strongFair_congr {A B : S → S → Prop}
    (h : ∀ s s', NonStutterStep A s s' ↔ NonStutterStep B s s') (b : Behavior S) :
    StrongFair A b → StrongFair B b := by
  rintro (h1 | h2)
  · obtain ⟨k, hk⟩ := h1
    refine Or.inl ⟨k, fun m hm => ?_⟩
    rintro ⟨s', hs⟩
    exact hk m hm ⟨s', (h _ _).2 hs⟩
  · refine Or.inr (fun k => ?_)
    obtain ⟨m, hm, hs⟩ := h2 k
    exact ⟨m, hm, (h _ _).1 hs⟩

/-- **Typed TLA's weak fairness does not see added stutter steps.** -/
theorem weakFair_stutterAt (A : S → S → Prop) (D : S → Prop) (b : Behavior S) :
    WeakFair (stutterAt A D) b ↔ WeakFair A b :=
  ⟨weakFair_congr (nonStutterStep_stutterAt A D) b,
   weakFair_congr (fun s s' => (nonStutterStep_stutterAt A D s s').symm) b⟩

/-- **Typed TLA's strong fairness does not see added stutter steps.** -/
theorem strongFair_stutterAt (A : S → S → Prop) (D : S → Prop) (b : Behavior S) :
    StrongFair (stutterAt A D) b ↔ StrongFair A b :=
  ⟨strongFair_congr (nonStutterStep_stutterAt A D) b,
   strongFair_congr (fun s s' => (nonStutterStep_stutterAt A D s s').symm) b⟩

theorem nonStutterStep_eq_of_irrefl {A : S → S → Prop} (hA : ∀ s, ¬ A s s) :
    NonStutterStep A = A := by
  funext s s'
  exact propext ⟨fun h => h.1, fun h => ⟨h, fun heq => by subst heq; exact hA _ h⟩⟩

/-- **Lentil's weak fairness is Typed TLA's on an action with no stutter step.** -/
theorem weak_fairness_iff_of_irrefl {A : S → S → Prop} (hA : ∀ s, ¬ A s s) (b : Behavior S) :
    weak_fairness A b 0 ↔ WeakFair A b := by
  have h := weak_fairness_iff A b
  rw [nonStutterStep_eq_of_irrefl hA] at h
  exact h

/-- **Lentil's strong fairness is Typed TLA's on an action with no stutter step.** -/
theorem strong_fairness_iff_of_irrefl {A : S → S → Prop} (hA : ∀ s, ¬ A s s) (b : Behavior S) :
    strong_fairness A b 0 ↔ StrongFair A b := by
  have h := strong_fairness_iff A b
  rw [nonStutterStep_eq_of_irrefl hA] at h
  exact h

/-- Lentil's `□⟨R⟩` at `0`, unfolded. -/
theorem always_action_iff (R : S → S → Prop) (b : Behavior S) :
    always (action_pred R) b 0 ↔ ∀ i, R (b i) (b (i + 1)) := by
  simp only [always, action_pred, Nat.zero_add]

/-! ## A divergent step read as a stutter, in Lentil -/

/-- Set the state to `true`, or loop forever. -/
def setOrSpin : Act Bool Unit Unit :=
  Act.bind (Act.pick (.list [true, false])) fun c => bif c then Act.set true else Act.diverge

theorem run_setOrSpin {s : Bool} {o : Out Bool Unit Unit} :
    setOrSpin.Run s o ↔ o = .ok () true := by
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := Act.run_pick_bind.1 h
    cases c with
    | false =>
      have hc' : (Act.diverge : Act Bool Unit Unit).Run s o := hc
      exact absurd hc' Act.not_run_diverge
    | true =>
      have hc' : (Act.set true : Act Bool Unit Unit).Run s o := hc
      exact Act.run_set.1 hc'
  · intro h
    have h1 : (Act.set true : Act Bool Unit Unit).Run s o := Act.run_set.2 h
    have hm : true ∈ [true, false] := by simp
    exact Act.run_pick_bind.2 ⟨true, hm, h1⟩

theorem diverges_setOrSpin (s : Bool) : setOrSpin.Diverges s := by
  intro ht
  have hm : false ∈ [true, false] := by simp
  have hr : (Act.pick (.list [true, false]) : Act Bool Unit Bool).Run s (.ok false s) :=
    Act.run_pick.2 ⟨false, hm, rfl⟩
  have h1 : (Act.diverge : Act Bool Unit Unit).Halts s := (Act.halts_bind.1 ht).2 false s hr
  exact Act.diverges_diverge h1

/-- **Reading divergence as a stutter changes Lentil's fairness, not Typed TLA's.** On the
behaviour that stays at `false`, `setOrSpin` is always enabled and never taken. Lentil's weak
fairness of its transition relation fails, as Typed TLA's does. With its divergent step added
as a stutter, Lentil's holds: the stutter counts as the action. Typed TLA's is unchanged. -/
theorem weak_fairness_divStutter_counterexample :
    weak_fairness (stutterAt setOrSpin.toTransition setOrSpin.Diverges) (fun _ => false) 0 ∧
      ¬ weak_fairness setOrSpin.toTransition (fun _ => false) 0 ∧
      ¬ WeakFair setOrSpin.toTransition (fun _ => false) ∧
      ¬ WeakFair (stutterAt setOrSpin.toTransition setOrSpin.Diverges) (fun _ => false) := by
  have hen : setOrSpin.toTransition false true := ⟨(), run_setOrSpin.2 rfl⟩
  have hwf : ¬ WeakFair setOrSpin.toTransition (fun _ => false) := by
    rintro (h | h)
    · obtain ⟨m, _, hm⟩ := h 0
      exact hm ⟨true, hen, Bool.noConfusion⟩
    · obtain ⟨m, _, _, hne⟩ := h 0
      exact hne rfl
  refine ⟨fun _ _ => ⟨0, Or.inr ⟨diverges_setOrSpin _, rfl⟩⟩, ?_, hwf, ?_⟩
  · intro h
    have hall : ∀ j : Nat, ∃ s', setOrSpin.toTransition false s' := fun _ => ⟨true, hen⟩
    obtain ⟨j, hj⟩ := h 0 hall
    have hj' : setOrSpin.toTransition false false := hj
    obtain ⟨u, hr⟩ := hj'
    have ho := run_setOrSpin.1 hr
    cases ho
  · intro h
    exact hwf ((weakFair_stutterAt _ _ _).1 h)

namespace Spec

variable {σ ε : Type}

/-- Some action can diverge from `s`. -/
def Divergent (M : Spec σ ε) (s : σ) : Prop := ∃ a, a ∈ M.actions ∧ a.Diverges s

/-- `Next`, with a stutter step where some action can diverge. -/
def nextDiv (M : Spec σ ε) : σ → σ → Prop := stutterAt M.next M.Divergent

/-- Veil's spec in Lentil's operators, without a stutter step. Veil's behaviours are
`⌜Init⌝ ∧ □⟨NextStep⟩ ∧ □⌜Invariants⌝` (`Veil/Frontend/DSL/Module/Elaborators/Temporal.lean:75`
at b1128cc5). The third conjunct is dropped here. It only removes executions, so what is
proved below from `IsExec` as a hypothesis, and each "no execution" counterexample, holds
with it too; the converse direction of `isExec_iff_of_refl` is about the two conjuncts. -/
def IsExec (M : Spec σ ε) (b : Behavior σ) : Prop :=
  M.init (b 0) ∧ always (action_pred M.next) b 0

/-- **The two readings of divergence give the same behaviours.** -/
theorem isBehavior_nextDiv (M : Spec σ ε) (b : Behavior σ) :
    (M.init (b 0) ∧ NextOrStutter M.nextDiv b) ↔ M.IsBehavior b :=
  ⟨fun h => ⟨h.1, (nextOrStutter_stutterAt M.next M.Divergent b).1 h.2⟩,
   fun h => ⟨h.1, (nextOrStutter_stutterAt M.next M.Divergent b).2 h.2⟩⟩

/-- **Inductive invariant rule, total.** With total triples (`wp`), every behaviour also
satisfies `□` no action fails or diverges. -/
theorem inv_rule_total (M : Spec σ ε) {Inv : σ → Prop}
    (hinit : ∀ s, M.init s → Inv s)
    (hstep : ∀ a, a ∈ M.actions → ∀ s, Inv s → a.wp (fun _ => Inv) (fun _ _ => False) s)
    {b : Behavior σ} (hb : M.IsBehavior b) :
    Satisfies b (.always (.state (fun s => Inv s ∧ M.ErrFree s ∧ ¬ M.Divergent s))) := by
  have hpart : ∀ a, a ∈ M.actions → Act.Triple Inv a (fun _ => Inv) (fun _ _ => False) :=
    fun a ha s hs => (hstep a ha s hs).2
  simp only [Satisfies, Behavior.drop, Nat.add_zero]
  intro k
  have h := reachable_inv M hinit hpart hb k
  refine ⟨h, fun a ha => Act.triple_noErr (hpart a ha) h, ?_⟩
  intro hdiv
  obtain ⟨a, ha, hd⟩ := hdiv
  exact hd (Act.wp_halts (hstep a ha _ h))

/-- An execution of Veil's stutter-free spec is a behaviour of `Init ∧ □[Next]_v`. -/
theorem isExec_isBehavior (M : Spec σ ε) {b : Behavior σ} (h : M.IsExec b) : M.IsBehavior b :=
  ⟨h.1, fun i => Or.inl ((always_action_iff M.next b).1 h.2 i)⟩

/-- **Safety transfers to Veil's spec.** -/
theorem inv_rule_exec (M : Spec σ ε) {Inv : σ → Prop}
    (hinit : ∀ s, M.init s → Inv s)
    (hstep : ∀ a, a ∈ M.actions → Act.Triple Inv a (fun _ => Inv) (fun _ _ => False))
    {b : Behavior σ} (hb : M.IsExec b) :
    Satisfies b (.always (.state (fun s => Inv s ∧ M.ErrFree s))) :=
  M.inv_rule hinit hstep (M.isExec_isBehavior hb)

/-- **Stutter closure.** When `Next` has a stutter step at every state, Veil's spec and
`Init ∧ □[Next]_v` have the same behaviours. -/
theorem isExec_iff_of_refl (M : Spec σ ε) (hrefl : ∀ s, M.next s s) (b : Behavior σ) :
    M.IsExec b ↔ M.IsBehavior b := by
  refine ⟨M.isExec_isBehavior, fun h => ⟨h.1, (always_action_iff M.next b).2 (fun i => ?_)⟩⟩
  rcases h.2 i with h1 | h2
  · exact h1
  · rw [h2]
    exact hrefl (b i)

/-- A spec whose one action is `assume False`. -/
def blockedSpec : Spec Unit Unit where
  init _ := True
  actions := [Act.assume False]

/-- **A blocked step is no stutter.** `blockedSpec` has a behaviour (it stutters) and no
execution in Veil's stutter-free spec, over `Next` or over `Next` with divergence as a
stutter: its action does not diverge. -/
theorem isExec_blocked_counterexample :
    blockedSpec.IsBehavior (fun _ => ()) ∧ (∀ b, ¬ blockedSpec.IsExec b) ∧
      ∀ b, ¬ always (action_pred blockedSpec.nextDiv) b 0 := by
  have hnext : ∀ s s', ¬ blockedSpec.next s s' := by
    intro s s' h
    obtain ⟨a, ha, ht⟩ := h
    have ha' : a = Act.assume False := List.mem_singleton.1 ha
    subst ha'
    obtain ⟨u, hr⟩ := ht
    exact (Act.run_assume.1 hr).1
  have hdiv : ∀ s, ¬ blockedSpec.Divergent s := by
    intro s h
    obtain ⟨a, ha, hd⟩ := h
    have ha' : a = Act.assume False := List.mem_singleton.1 ha
    subst ha'
    exact hd Act.Halts.step
  refine ⟨⟨True.intro, fun _ => Or.inr rfl⟩, ?_, ?_⟩
  · intro b hb
    exact hnext _ _ ((always_action_iff blockedSpec.next b).1 hb.2 0)
  · intro b hb
    have h0 : blockedSpec.next (b 0) (b (0 + 1)) ∨
        (blockedSpec.Divergent (b 0) ∧ b (0 + 1) = b 0) :=
      (always_action_iff blockedSpec.nextDiv b).1 hb 0
    rcases h0 with h1 | h2
    · exact hnext _ _ h1
    · exact hdiv _ h2.1

/-- A spec whose one action is `while true do skip`. -/
def divergentSpec : Spec Unit Unit where
  init _ := True
  actions := [Act.diverge]

/-- **A divergent step is no transition, and it can be read as a stutter.** `divergentSpec`
has no execution in Veil's stutter-free spec over `Next`; over `Next` with divergence as a
stutter it has one. -/
theorem isExec_divergent_counterexample :
    (∀ b, ¬ divergentSpec.IsExec b) ∧
      always (action_pred divergentSpec.nextDiv) (fun _ => ()) 0 := by
  constructor
  · intro b hb
    obtain ⟨a, ha, ht⟩ := (always_action_iff divergentSpec.next b).1 hb.2 0
    have ha' : a = Act.diverge := List.mem_singleton.1 ha
    subst ha'
    obtain ⟨u, hr⟩ := ht
    exact Act.not_run_diverge hr
  · refine (always_action_iff divergentSpec.nextDiv (fun _ => ())).2 (fun _ => ?_)
    exact Or.inr ⟨⟨Act.diverge, List.mem_singleton.2 rfl, Act.diverges_diverge⟩, rfl⟩

/-- **Deadlock tells the two readings apart.** `Deadlocked` counts self-loops, so the state
of `divergentSpec` is deadlocked over `Next` and has a step over `nextDiv`. -/
theorem deadlocked_divergent_counterexample :
    divergentSpec.Deadlocked () ∧ ∃ s', divergentSpec.nextDiv () s' := by
  constructor
  · intro h
    obtain ⟨s', a, ha, ht⟩ := h
    have ha' : a = Act.diverge := List.mem_singleton.1 ha
    subst ha'
    obtain ⟨u, hr⟩ := ht
    exact Act.not_run_diverge hr
  · exact ⟨(), Or.inr ⟨⟨Act.diverge, List.mem_singleton.2 rfl, Act.diverges_diverge⟩, rfl⟩⟩

end Spec

end Composed
