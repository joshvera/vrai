import Composed.EffectSubst
import Composed.EffectReplay
import Composed.EffectLog

/-!
# Each semantic decision for effects is forced

The paper's three decisions, each backed by a counterexample to the alternative.

1. **Failure, blocking and divergence stay apart.** Each arises from a one-operation handler
   (`hFail`, `hBlock`, `hDiv`). All three bound models have no transition, so their TLA
   behaviours are the same (stuttering only, `three_same_transitions`). Each pair is identified
   by a reading a tool uses and separated by a verdict a checker must give:
   * fail and block: equal under partial correctness read with errors allowed (`wlp Q ⊤`,
     Velvet's `E = ⊤`); one has a reachable error and the other none (`fail_block_forced`);
   * block and diverge: equal on every run, so on `wlp`, `wpA`, `Errs` and transitions; only
     `Halts`, so total correctness, separates them (`block_diverge_forced`);
   * fail and diverge: equal under total correctness with errors forbidden (`wp Q ⊥`, Velvet's
     `E = ⊥`); one has a reachable error and the other halts on no run (`fail_diverge_forced`).
   A semantics with one slot for "does not return" merges at least one pair.
   Separating them is forced, not just possible: a blocked branch is the unit of choice and a
   divergent one is not (`block_unit_of_choice`), and no observation that reads total correctness
   or reachable errors merges a pair (`no_merge_block_diverge`, `no_merge_fail_block`,
   `no_merge_fail_diverge`). Handler substitution is silent on failures
   unless failures simulate too (`failing_driver_simulates`, `EModel.errFree_subst`).
2. **Handlers are step-layer programs with every outcome.** Contracts choose from predicates
   (`Dom.pred`): no finitely branching interpreter has every outcome (`list_misses`), nor any
   stream of outcomes (`stream_misses`); a deterministic one misses even a coin (`det_misses`). A handler read as a relation on good
   outcomes cannot see errors: two handlers with the same good outcomes (`Covers` both ways)
   differ on `Errs` (`relation_loses_errors`).
3. **The temporal layer stays over states.** Under commuting handlers, `a; b` and `b; a` have the
   same transitions but opposite event orders inside one atomic step (`order_inside_step`), so a
   temporal operator over operation events observes inside an action. And binding a handler and
   inlining it give the same step-layer program, so the same `Spec`
   (`EModel.toSpec_inline`), with different logs (`events_not_invariant`), so logs are not a
   function of the bound program (`no_log_of_act`). Event properties stay expressible: a log
   kept in handler state is ordinary state (`EffectLog`'s `logH` writes one, `run_logged`;
   `EffectReplay`'s `repH` reads one). Keeping the log preserves the fair behaviours only under
   views that ignore it: with the log in the view, weak fairness is strictly stronger
   (`logged_fairness_needs_log_free_view`).
-/

namespace Composed.Forced

/-! ## 1. Failure, blocking and divergence -/

/-- One operation with no result. -/
inductive Ping : Type → Type where
  | ping : Ping Unit

/-- `ping` fails. -/
def hFail : Handler Ping Unit Unit := fun _ c => match c with | .ping => Act.fail ()

/-- `ping` is blocked: an empty choice. -/
def hBlock : Handler Ping Unit Unit := fun _ c => match c with | .ping => Act.pick (.list [])

/-- `ping` diverges. -/
def hDiv : Handler Ping Unit Unit := fun _ c => match c with | .ping => Act.diverge

/-- The model: perform `ping`. -/
abbrev x : Prog Ping Unit Unit Unit := .op .ping

theorem run_fail' {o : Out Unit Unit Unit} : (Prog.handle hFail x).Run () o ↔ o = .err () () :=
  Act.run_fail

theorem not_run_block {o : Out Unit Unit Unit} : ¬ (Prog.handle hBlock x).Run () o := by
  intro h
  change (Act.pick (.list ([] : List Unit)) : Act Unit Unit Unit).Run () o at h
  obtain ⟨_, hx, _⟩ := Act.run_pick.1 h
  exact absurd hx (by simp [Dom.Mem])

theorem not_run_div {o : Out Unit Unit Unit} : ¬ (Prog.handle hDiv x).Run () o :=
  Act.not_run_diverge

/-- **The TLA reading cannot tell them apart**: none of the three has a transition. -/
theorem three_same_transitions :
    (∀ s s', ¬ (Prog.handle hFail x).toTransition s s') ∧
    (∀ s s', ¬ (Prog.handle hBlock x).toTransition s s') ∧
    (∀ s s', ¬ (Prog.handle hDiv x).toTransition s s') := by
  refine ⟨fun () () ⟨_, h⟩ => ?_, fun () () ⟨_, h⟩ => not_run_block h,
    fun () () ⟨_, h⟩ => not_run_div h⟩
  cases run_fail'.1 h

/-- **Fail and block**: equal under partial correctness with errors allowed, apart on errors. -/
theorem fail_block_forced :
    (∀ Q : Unit → Unit → Prop, (Prog.handle hFail x).wlp Q (fun _ _ => True) () ↔
      (Prog.handle hBlock x).wlp Q (fun _ _ => True) ()) ∧
    (Prog.handle hFail x).Errs () ∧ ¬ (Prog.handle hBlock x).Errs () := by
  refine ⟨fun Q => ⟨fun _ o ho => absurd ho not_run_block, fun _ o ho => ?_⟩,
    ⟨(), (), run_fail'.2 rfl⟩, fun ⟨_, _, h⟩ => not_run_block h⟩
  rw [run_fail'.1 ho]
  trivial

/-- **Block and diverge**: the same runs, so the same `wlp`, `wpA`, `Errs` and transitions at
every postcondition; only `Halts` (total correctness) separates them. -/
theorem block_diverge_forced :
    (∀ o, (Prog.handle hBlock x).Run () o ↔ (Prog.handle hDiv x).Run () o) ∧
    (Prog.handle hBlock x).Halts () ∧ (Prog.handle hDiv x).Diverges () :=
  ⟨fun _ => ⟨fun h => absurd h not_run_block, fun h => absurd h not_run_div⟩, Act.Halts.step,
    Act.diverges_diverge⟩

/-- **Fail and diverge**: equal under total correctness with errors forbidden, apart on errors
and on halting. -/
theorem fail_diverge_forced :
    (∀ Q : Unit → Unit → Prop, (Prog.handle hFail x).wp Q (fun _ _ => False) () ↔
      (Prog.handle hDiv x).wp Q (fun _ _ => False) ()) ∧
    (Prog.handle hFail x).Errs () ∧ ¬ (Prog.handle hDiv x).Errs () ∧
    (Prog.handle hFail x).Halts () ∧ (Prog.handle hDiv x).Diverges () := by
  refine ⟨fun Q => ⟨fun h => ?_, fun h => absurd (Act.wp_halts h) Act.diverges_diverge⟩,
    ⟨(), (), run_fail'.2 rfl⟩, fun ⟨_, _, h⟩ => not_run_div h, Act.Halts.step,
    Act.diverges_diverge⟩
  exact absurd ((Act.wp_iff.1 h).2 _ (run_fail'.2 rfl)) id

/-- A guarded choice: one branch is `dead`, the other returns. -/
def guarded (dead : Act Unit Unit Unit) : Act Unit Unit Unit :=
  .bind (Act.pick (.list [true, false])) fun b => bif b then dead else Act.pure ()

/-- **Why block and diverge cannot share a slot.** A blocked branch is the unit of choice: the
guarded choice terminates. A divergent branch is not: it does not. A semantics with one slot
for both makes every guarded choice possibly non-terminating, or every loop terminating. -/
theorem block_unit_of_choice :
    (guarded (Act.pick (.list []))).wp (fun _ _ => True) (fun _ _ => False) () ∧
    ¬ (guarded Act.diverge).wp (fun _ _ => True) (fun _ _ => False) () := by
  constructor
  · refine Act.wp_iff.2 ⟨Act.halts_bind.2 ⟨Act.Halts.step, fun a s' _ => ?_⟩, fun o ho => ?_⟩
    · cases a
      · exact Act.Halts.step
      · exact Act.Halts.step
    · obtain ⟨b, -, hb⟩ := Act.run_pick_bind.1 ho
      cases b
      · cases Act.run_pure.1 hb; trivial
      · change (Act.pick (.list ([] : List Unit)) : Act Unit Unit Unit).Run () o at hb
        obtain ⟨_, hx, _⟩ := Act.run_pick.1 hb
        exact absurd hx (by simp [Dom.Mem])
  · intro h
    have := (Act.halts_bind.1 (Act.wp_halts h)).2 true ()
      (Act.run_pick.2 ⟨true, by simp [Dom.Mem], rfl⟩)
    exact Act.diverges_diverge this

/-- **No sound observation merges block and diverge.** Any observation `O` from which total
correctness of the guarded choice can be read must tell the two apart. -/
theorem no_merge_block_diverge {X : Type} (O : Act Unit Unit Unit → X)
    (hc : ∀ a b, O a = O b → ((guarded a).wp (fun _ _ => True) (fun _ _ => False) () ↔
      (guarded b).wp (fun _ _ => True) (fun _ _ => False) ())) :
    O (Act.pick (.list [])) ≠ O Act.diverge := fun h =>
  block_unit_of_choice.2 ((hc _ _ h).1 block_unit_of_choice.1)


/-- **No sound observation merges fail and block**: any `O` from which a model checker can read
whether an error is reachable tells them apart. -/
theorem no_merge_fail_block {X : Type} (O : Act Unit Unit Unit → X)
    (hc : ∀ a b, O a = O b → (a.Errs () ↔ b.Errs ())) :
    O (Prog.handle hFail x) ≠ O (Prog.handle hBlock x) := fun h =>
  fail_block_forced.2.2 ((hc _ _ h).1 fail_block_forced.2.1)

/-- **No sound observation merges fail and diverge**: the same, with errors. -/
theorem no_merge_fail_diverge {X : Type} (O : Act Unit Unit Unit → X)
    (hc : ∀ a b, O a = O b → (a.Errs () ↔ b.Errs ())) :
    O (Prog.handle hFail x) ≠ O (Prog.handle hDiv x) := fun h =>
  fail_diverge_forced.2.2.1 ((hc _ _ h).1 fail_diverge_forced.2.1)

/-! ## 2. Handlers into the step layer, with every outcome -/

/-- One operation: pick a bit. -/
inductive Coin : Type → Type where
  | flip : Coin Bool

/-- The contract: either bit. -/
def hCoin : Handler Coin Bool Unit := fun _ c => match c with | .flip => Act.pick (.list [true, false])

/-- Flip, and store the bit. -/
abbrev y : Prog Coin Bool Unit Unit := .bind (.op .flip) fun b => .act (Act.set b)

theorem coin_step (s s' : Bool) : (Prog.handle hCoin y).toTransition s s' := by
  refine ⟨(), Act.Run.bindOk (s' := s) (a := s') ?_ (Act.run_set.2 rfl)⟩
  show (Act.pick (.list [true, false]) : Act Bool Unit Bool).Run s (.ok s' s)
  exact Act.run_pick.2 ⟨s', by cases s' <;> simp [Dom.Mem], rfl⟩

/-- **A deterministic interpreter misses a transition.** Whatever `g` returns, the handler with
one outcome per state leaves out a successor the coin contract allows. A list interpreter is
exact on the coin (it is a two-element `pick`); `list_misses` is the general case. -/
theorem det_misses (g : Bool → Out Bool Unit Bool) :
    ∃ s s', (Prog.handle hCoin y).toTransition s s' ∧
      ¬ (Prog.handle (fun _ c => match c with | .flip => Act.det g) y).toTransition s s' := by
  have key : ∀ s', (Prog.handle (fun _ c => match c with | .flip => Act.det g) y).toTransition
      false s' → g false = .ok s' (match g false with | .ok _ t => t | .err _ t => t) := by
    rintro s' ⟨_, h⟩
    rcases Act.run_bind.1 h with ⟨a, t, ha, hs⟩ | ⟨_, _, _, he⟩
    · have := Act.run_det.1 ha
      rw [← this]
      cases Act.run_set.1 hs
      rfl
    · cases he
  refine ⟨false, ?_⟩
  cases hg : g false with
  | err e t => exact ⟨true, coin_step _ _, fun h => by have := key _ h; rw [hg] at this; cases this⟩
  | ok b t =>
    refine ⟨!b, coin_step _ _, fun h => ?_⟩
    have := key _ h
    rw [hg] at this
    cases b <;> simp at this

/-- **A finitely branching interpreter misses an outcome of predicate choice.** Contracts use
`Dom.pred` (any `n : ℕ`, any message in a set); no handler that lists its outcomes, whatever
`g` lists, has them all. So the handler's codomain is the step layer, whose `Run` gives every
outcome, not an executable monad. -/
theorem list_misses (g : Unit → List (Out Unit Unit Nat)) :
    ∃ n, (Act.pick (.pred fun _ : Nat => True) : Act Unit Unit Nat).Run () (.ok n ()) ∧
      ¬ (Act.step (fun s => .list (g s)) : Act Unit Unit Nat).Run () (.ok n ()) := by
  have : ∀ xs : List (Out Unit Unit Nat), ∃ n, Out.ok n () ∉ xs := by
    intro xs
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons o xs ih =>
      obtain ⟨n, hn⟩ := ih
      have key : ∀ ys : List (Out Unit Unit Nat), ∃ N, ∀ m, m ≥ N → Out.ok m () ∉ ys := by
        intro ys
        induction ys with
        | nil => exact ⟨0, by simp⟩
        | cons o ys ih =>
          obtain ⟨N, hN⟩ := ih
          cases o with
          | err _ _ => exact ⟨N, fun m hm => by simp [hN m hm]⟩
          | ok a _ => exact ⟨max N (a + 1), fun m hm => by
              have h1 : m ≥ N := Nat.le_trans (Nat.le_max_left _ _) hm
              have h2 : m ≥ a + 1 := Nat.le_trans (Nat.le_max_right _ _) hm
              simp only [List.mem_cons, Out.ok.injEq, not_or]
              exact ⟨fun h => by omega, hN m h1⟩⟩
      obtain ⟨N, hN⟩ := key (o :: xs)
      exact ⟨N, hN N (Nat.le_refl _)⟩
  obtain ⟨n, hn⟩ := this (g ())
  exact ⟨n, Act.run_pick.2 ⟨n, trivial, rfl⟩, fun h => hn (Act.run_step.1 h)⟩

/-- The diagonal of an enumeration of `ℕ → Bool`. -/
def diag (g : Nat → Out Unit Unit (Nat → Bool)) : Nat → Bool :=
  fun n => match g n with | .ok h _ => !h n | .err _ _ => true

/-- **Not even a lazy enumeration has every outcome.** A contract that picks any `ℕ → Bool`
has an outcome that no stream `g` of outcomes lists (Cantor). So the step layer's `Run` is
relational; `Act.eval` is sound always and complete exactly on `Listed` programs
(`Act.eval_complete`, `Prog.checkLines_complete`). -/
theorem stream_misses (g : Nat → Out Unit Unit (Nat → Bool)) :
    ∃ f, (Act.pick (.pred fun _ : Nat → Bool => True) : Act Unit Unit (Nat → Bool)).Run () (.ok f ()) ∧
      ∀ n, g n ≠ .ok f () := by
  refine ⟨diag g, Act.run_pick.2 ⟨_, trivial, rfl⟩, fun n hn => ?_⟩
  have h : diag g n = !(diag g n) := by
    conv => lhs; unfold diag
    simp only [hn]
  cases hd : diag g n <;> rw [hd] at h <;> cases h
/-- `ok` or fail. -/
def hMayFail : Handler Ping Unit Unit := fun _ c => match c with
  | .ping => .bind (Act.pick (.list [true, false])) fun b => bif b then Act.pure () else Act.fail ()

/-- Always `ok`. -/
def hOk : Handler Ping Unit Unit := fun _ c => match c with | .ping => Act.pure ()

/-- **A failing driver simulates every handler.** `HSim` matches good outcomes only (drivers have
harness failures), so freedom from errors needs `Prog.ESim` (`EModel.errFree_subst`). -/
theorem failing_driver_simulates :
    Prog.HSim Eq hFail hOk ∧ (Prog.handle hFail x).Errs () ∧ ¬ (Prog.handle hOk x).Errs () := by
  refine ⟨?_, ⟨(), (), run_fail'.2 rfl⟩, fun ⟨_, _, h⟩ => ?_⟩
  · intro β c s₁ s₂ b s₁' _ ho
    cases c
    cases Act.run_fail.1 ho
  · cases Act.run_pure.1 h

/-- **A relation on good outcomes cannot see errors.** `hOk` and `hMayFail` have the same good
outcomes, yet only one can fail. -/
theorem relation_loses_errors :
    Prog.Covers hOk hMayFail ∧ Prog.Covers hMayFail hOk ∧
      (Prog.handle hMayFail x).Errs () ∧ ¬ (Prog.handle hOk x).Errs () := by
  refine ⟨fun β c s b s' _ => ?_, fun β c s b s' h => ?_, ⟨(), (), ?_⟩, fun ⟨_, _, h⟩ => ?_⟩
  · cases c; exact Act.run_pure.2 rfl
  · cases c
    cases Act.run_pure.1 h
    exact Act.Run.bindOk (a := true) (Act.run_pick.2 ⟨true, by simp [Dom.Mem], rfl⟩)
      (Act.run_pure.2 rfl)
  · exact Act.Run.bindOk (a := false) (Act.run_pick.2 ⟨false, by simp [Dom.Mem], rfl⟩)
      (Act.run_fail.2 rfl)
  · cases Act.run_pure.1 h

/-! ## 3. The temporal layer stays over states -/

/-- **Operation events are not a function of the bound model.** Performing `ping` under `hOk`
and running `hOk`'s program inline are the same step-layer program, so the same `Spec`; one logs
`ping` and the other logs nothing. -/
theorem events_not_invariant :
    Prog.handle hOk x = Prog.handle hOk (Prog.inline (F := Ping) hOk x) ∧
      Prog.RunL hOk x () [⟨Ping.ping, ()⟩] (.ok () ()) ∧
      ∀ tr o, Prog.RunL hOk (Prog.inline (F := Ping) hOk x) () tr o → tr = [] := by
  have hr : Prog.RunL hOk x () ((Out.ok () () : Out Unit Unit Unit).log Ping.ping) (.ok () ()) :=
    .op (show (Act.pure () : Act Unit Unit Unit).Run () _ from Act.run_pure.2 rfl)
  refine ⟨(Prog.handle_inline hOk hOk x).symm, hr, fun tr o h => ?_⟩
  cases h
  rfl

/-- Two operations with no result. -/
inductive AB : Type → Type where
  | a : AB Unit
  | b : AB Unit

/-- Both succeed and change nothing: they commute. -/
def hAB : Handler AB Unit Unit := fun _ c => match c with | .a => Act.pure () | .b => Act.pure ()

/-- Which operation an event performed. -/
def isA : Event AB → Bool
  | ⟨.a, _⟩ => true
  | ⟨.b, _⟩ => false

theorem runL_two {c d : AB Unit} {tr : List (Event AB)} {o : Out Unit Unit Unit}
    (h : Prog.RunL hAB (.bind (.op c) fun _ => .op d) () tr o) :
    tr = [⟨c, ()⟩, ⟨d, ()⟩] := by
  have hpure : ∀ (e : AB Unit) (o : Out Unit Unit Unit), (hAB Unit e).Run () o → o = .ok () () := by
    intro e o ho; cases e <;> exact Act.run_pure.1 ho
  cases h with
  | bindOk h₁ h₂ =>
    cases h₁ with
    | op hc =>
      cases h₂ with
      | op hd => rw [hpure _ _ hc, hpure _ _ hd]; rfl
  | bindErr h₁ =>
    cases h₁ with
    | op hc => cases hpure _ _ hc

/-- **Event order inside a step is not a property of behaviours.** `a; b` and `b; a` under
commuting handlers have the same transitions, so the same `Spec` behaviours, yet perform their
operations in opposite orders inside one atomic step. A temporal operator over operation events
would observe inside an action, which TLA's step semantics (and `inv_rule`) treats as atomic. -/
theorem order_inside_step :
    (∀ s s', (Prog.handle hAB (.bind (.op .a) fun _ => .op .b)).toTransition s s' ↔
      (Prog.handle hAB (.bind (.op .b) fun _ => .op .a)).toTransition s s') ∧
    (∀ tr o, Prog.RunL hAB (.bind (.op .a) fun _ => .op .b) () tr o → tr.map isA = [true, false]) ∧
    (∀ tr o, Prog.RunL hAB (.bind (.op .b) fun _ => .op .a) () tr o → tr.map isA = [false, true]) := by
  refine ⟨fun () () => ⟨fun _ => ⟨(), ?_⟩, fun _ => ⟨(), ?_⟩⟩,
    fun tr o h => by rw [runL_two h]; rfl, fun tr o h => by rw [runL_two h]; rfl⟩ <;>
    exact Act.Run.bindOk (Act.run_pure.2 rfl) (Act.run_pure.2 rfl)

/-- **Logs are not a function of the bound program.** No reading of the handled `Act` recovers
the operations a run performed; an operator over events needs more than the `Spec`. -/
theorem no_log_of_act :
    ¬ ∃ L : Act Unit Unit Unit → List (Event Ping) → Prop,
      ∀ (x : Prog Ping Unit Unit Unit) tr, L (Prog.handle hOk x) tr ↔ ∃ o, Prog.RunL hOk x () tr o := by
  rintro ⟨L, hL⟩
  obtain ⟨heq, hr, hnil⟩ := events_not_invariant
  have h1 := (hL x _).2 ⟨_, hr⟩
  rw [heq] at h1
  obtain ⟨o, ho⟩ := (hL _ _).1 h1
  cases hnil _ _ ho

/-! ### A log in the view strengthens fairness -/

/-- One label that performs `ping`, over a workload with no state. -/
def pingM : EModel Ping Unit Unit Unit where
  init _ := True
  labels := [()]
  acts _ := x

/-- `Ping` has one event, so any wire entry encodes it. -/
def pingEnc : Prog.Matcher Ping Unit where
  enc _ := ()
  enc_inj := by rintro ⟨op, r⟩ ⟨op', r'⟩ _; cases op; cases op'; rfl

/-- Under the logging handler, `ping` is always a step that appends one entry. -/
theorem ping_logged_step (w : Unit × (Unit × List Unit)) :
    pingM.step (Prog.logH hOk pingEnc) () w (w.1, (w.2.1, w.2.2 ++ [()])) := by
  have hr : Prog.RunL (Handler.at (Lens.snd Unit Unit) hOk) (Prog.inWorld Unit x) (w.1, w.2.1)
      ((Out.ok () (w.1, w.2.1) : Out (Unit × Unit) Unit Unit).log Ping.ping)
      (.ok () (w.1, w.2.1)) :=
    .op ((Act.run_zoom _ _ _ _).2 ⟨.ok () (),
      show (Act.pure () : Act Unit Unit Unit).Run _ _ from Act.run_pure.2 rfl, rfl⟩)
  exact (EModel.step_logH pingM hOk pingEnc () w _).2 ⟨_, ⟨(), hr⟩, rfl⟩

/-- The behaviour of the handled system that never moves. -/
def stay : TypedTLA.Behavior (Unit × Unit) := fun _ => ((), ())

/-- The same behaviour with the empty log beside it. -/
def stayLogged : TypedTLA.Behavior (Unit × (Unit × List Unit)) := fun _ => ((), ((), []))

/-- **With the log in the view, weak fairness is strictly stronger.** `ping` changes no state
of the handled system, so under the identity view it is never enabled as a visible step and the
constant behaviour is `WF`-fair. Its lift with the empty log is a behaviour of the logged
system, but not `WF`-fair under the identity view there: the logged `ping` changes the log, so
it is always enabled and never taken. `EModel.logged_fair_obs` is therefore restricted to
views that ignore the log. -/
theorem logged_fairness_needs_log_free_view :
    pingM.Fair hOk (fun _ => True) id (fun _ => True) (fun _ => False) stay ∧
      (pingM.toSpec (Prog.logH hOk pingEnc) (Prog.fromEmpty fun _ => True)).IsBehavior
        stayLogged ∧
      (∀ k, ((stayLogged k).1, (stayLogged k).2.1) = stay k) ∧
      ¬ pingM.WF (Prog.logH hOk pingEnc) id () stayLogged := by
  refine ⟨⟨⟨⟨trivial, trivial⟩, fun i => Or.inr rfl⟩,
    fun l _ => Or.inl fun k => ⟨k, Nat.le_refl _, ?_⟩, fun _ h => h.elim⟩,
    ⟨⟨trivial, trivial, rfl⟩, fun i => Or.inr rfl⟩, fun _ => rfl, ?_⟩
  · rintro ⟨s', ⟨-, hne⟩, -⟩
    exact hne rfl
  · rintro (h | h)
    · obtain ⟨m, -, hn⟩ := h 0
      refine hn ⟨_, ⟨ping_logged_step _, ?_⟩, ?_⟩ <;> simp [stayLogged]
    · obtain ⟨m, -, -, hne⟩ := h 0
      exact hne rfl

end Composed.Forced
