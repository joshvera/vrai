import Composed.EffectReplay
import Composed.EffectSubst

/-!
# A log kept in state

The temporal layer is over states, and logs are not a function of the handled program
(`Forced.no_log_of_act`). An event property is still a state property, once the handler keeps
the log. `logH h M` runs the operation's handler `h` on the model's part of the state and
appends the event to a wire log beside it; `logged h M x` is the program `x` under that handler.

* `runL_logged`, `run_logged`: a logged run from `(s, L)` is exactly a `RunL` run of `x` from `s`
  with the same outcome on the model's part, and it ends with the log `L ++ tr.map M.enc`.
  `run_logged_exact` is exactness per event list: a logged run ends with the log
  `L ++ tr.map M.enc` exactly when it is a `RunL` run with the events `tr`.
* `toTransition_logged`: the same for the transitions the temporal layer sees.
* `reach_logged`: a labelled system under the logging handler reaches `(s', L)` from `(s, [])`
  exactly when lines of the handled system lead from `s` to `s'` and their logs encode to `L`.
  `event_invariant_logged`: so a property of the event history of every logged behaviour is an
  invariant of the logged system.
* `run_logged_fst`, `toTransition_logged_fst`, `reach_logged_fst`: forgetting the log gives the
  handled program's runs, transitions and reachability; keeping a log changes nothing else.
* `loggedSpec`, `event_always_logged`, `event_always_logged_iff`: the logged system as a `Spec`
  from `init` with the empty log. A property of finite event histories holds of the handled
  system exactly when every behaviour of the logged `Spec` satisfies `□` of a state predicate
  over the log, in Typed TLA's `Satisfies`. The equivalence needs the `Spec`'s labels to be all
  the labels; the direction from histories to `□` does not.
* `runL_logH_world`, `EModel.step_logH`, `EModel.toSpec_logH_isBehavior`,
  `EModel.event_always_logged`, `EModel.event_always_logged_iff`: the same with the log in
  handler state, for a model with effects bound to `logH h M` (`EModel.toSpec`), over the world
  `ρ × (τ × List W)`. The proof reassociates the world to `(ρ × τ) × List W` (`logAssoc`) and
  carries good runs across with `runL_sim`, so `runL_logH_world` is about runs that end well.
* `hsim_log_fwd`, `hsim_log_bwd`, `EModel.logged_obs`, `EModel.logged_fair_obs`: the logging
  handler and `h` simulate each other, forgetting the log, so the bound models have the same
  behaviours on the workload part, and the same `WF`/`SF`-fair observed behaviours under every
  view that ignores the log. With the log in the view fairness is strictly stronger
  (`Forced.logged_fairness_needs_log_free_view`).
* `replay_logged`: the log written is one `replay` accepts.

Scope. The properties are properties of finite event histories (safety over events). Liveness
over events is not covered: the fairness theorem is for views that ignore the log. A line that
fails takes no transition, so the log of a failed line is visible to `Run` (`run_logged`) and
not to the `Spec`. The log only grows, so the logged system has infinitely many reachable
states whenever a cycle of the handled system performs an operation.

The log is the wire log `List W` of `EffectReplay`, not `List (Event E)`. An `Event` carries its
result type, so it lives in `Type 1`, and a step-layer state is a `Type`. Nothing is lost: the
encoding is injective (`Matcher.enc_inj`), so the wire log determines the events
(`run_logged_exact`, `event_invariant_logged`). A state of type `σ × List (Event E)` needs `Act`
over a state universe; that is a change to the base layer and is not made here.

A failed operation is not an event: it appends nothing, and the log after an error is the log of
the operations that returned before it. `logH` appends where `repH` pops, so `logged` writes
what `replay` reads (`replay_logged`).
-/

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α β : Type} {W : Type}

/-- After the call `c` returns `b`, append its event to the log. -/
def pushOk (M : Matcher E W) (c : E β) (b : β) : Act (σ × List W) ε β :=
  .step fun r => .list [.ok b (r.1, r.2 ++ [M.enc ⟨c, b⟩])]

/-- The logging handler: run the operation's handler on the model's state, then append the
event. A failure appends nothing and ends the run. -/
def logH (h : Handler E σ ε) (M : Matcher E W) : Handler E (σ × List W) ε :=
  fun β c => Act.bind (Act.zoom (Lens.fst σ (List W)) (h β c)) (pushOk M c)

/-- `x` under the logging handler, on a state that carries the log. -/
def logged (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε α) : Act (σ × List W) ε α :=
  handle (logH h M) (liftP x)

/-- One logged operation: the handler's outcome, with what it logs appended. -/
theorem run_logH (h : Handler E σ ε) (M : Matcher E W) (c : E β) (r : σ × List W)
    (o' : Out (σ × List W) ε β) :
    (logH h M β c).Run r o' ↔
      ∃ o, (h β c).Run r.1 o ∧ o' = o.mapState (·, r.2 ++ (o.log c).map M.enc) := by
  obtain ⟨s, L⟩ := r
  unfold logH
  rw [Act.run_bind]
  constructor
  · rintro (⟨b, r₁, h₁, h₂⟩ | ⟨e, r₁, h₁, rfl⟩) <;>
      obtain ⟨o, ho, he⟩ := (Act.run_zoom _ _ _ _).1 h₁ <;>
      cases o <;> cases he
    · have h₂' := Act.run_step.1 h₂
      simp only [Dom.Mem, List.mem_singleton] at h₂'
      exact ⟨_, ho, h₂'⟩
    · exact ⟨_, ho, by simp [Out.mapState, Out.log, Lens.fst]⟩
  · rintro ⟨o, ho, rfl⟩
    cases o with
    | ok b s₁ =>
      refine Or.inl ⟨b, (s₁, L), (Act.run_zoom _ _ _ _).2 ⟨_, ho, rfl⟩, Act.run_step.2 ?_⟩
      simp [Dom.Mem, Out.mapState, Out.log]
    | err e s₁ =>
      refine Or.inr ⟨e, (s₁, L), (Act.run_zoom _ _ _ _).2 ⟨_, ho, rfl⟩, ?_⟩
      simp [Out.mapState, Out.log]

/-- A run under the logging handler is a logged run of the model with the same events, and its
log grew by their encoding. -/
theorem runL_of_logged {h : Handler E σ ε} {M : Matcher E W} {α : Type}
    {y : Prog E (σ × List W) ε α} {r : σ × List W} {tr : List (Event E)}
    {o' : Out (σ × List W) ε α} (hr : RunL (logH h M) y r tr o') :
    ∀ x, Sim x y → ∃ o, RunL h x r.1 tr o ∧ o' = o.mapState (·, r.2 ++ tr.map M.enc) := by
  induction hr with
  | @act α y r o' hy =>
    intro x hs
    cases hs with
    | act x =>
      obtain ⟨o, ho, rfl⟩ := (Act.run_zoom (Lens.fst σ (List W)) x r o').1 hy
      exact ⟨o, RunL.act ho, by simp [Lens.fst]⟩
    | pure a =>
      rw [Act.run_pure] at hy
      subst hy
      exact ⟨.ok a r.1, RunL.act (Act.run_pure.2 rfl), by simp [Out.mapState]⟩
  | @op α c r o' hc =>
    intro x hs
    cases hs
    obtain ⟨o, ho, rfl⟩ := (run_logH h M c r o').1 hc
    rw [log_mapState]
    exact ⟨o, RunL.op ho, rfl⟩
  | bindOk _ _ ih₁ ih₂ =>
    intro x hs
    cases hs with
    | bind hx hf =>
      obtain ⟨o₁, h₁, he₁⟩ := ih₁ _ hx
      cases o₁ <;> cases he₁
      obtain ⟨o, h₂, rfl⟩ := ih₂ _ (hf _)
      exact ⟨o, RunL.bindOk h₁ h₂, by rw [List.map_append, List.append_assoc]⟩
  | bindErr _ ih =>
    intro x hs
    cases hs with
    | bind hx hf =>
      obtain ⟨o, h₁, he⟩ := ih _ hx
      cases o <;> cases he
      exact ⟨.err _ _, RunL.bindErr h₁, rfl⟩
  | loop _ ih =>
    intro x hs
    cases hs with
    | loop hk =>
      obtain ⟨o, h₁, rfl⟩ := ih _ (Sim.bind (hk _) (sim_again hk))
      exact ⟨o, RunL.loop h₁, rfl⟩

/-- A logged run of the model runs under the logging handler from any log, and appends the
encoding of its events. -/
theorem logged_of_runL {h : Handler E σ ε} (M : Matcher E W) {α : Type} {x : Prog E σ ε α}
    {s : σ} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) :
    ∀ (L : List W) (y : Prog E (σ × List W) ε α), Sim x y →
      RunL (logH h M) y (s, L) tr (o.mapState (·, L ++ tr.map M.enc)) := by
  induction hr with
  | @act α x s o hx =>
    intro L y hs
    rw [List.map_nil, List.append_nil]
    cases hs with
    | act x => exact RunL.act ((Act.run_zoom (Lens.fst σ (List W)) x _ _).2 ⟨o, hx, rfl⟩)
    | pure a =>
      rw [Act.run_pure] at hx
      subst hx
      exact RunL.act (Act.run_pure.2 rfl)
  | @op α c s o hc =>
    intro L y hs
    cases hs
    have h₁ := RunL.op (h := logH h M) ((run_logH h M c (s, L) _).2 ⟨o, hc, rfl⟩)
    rw [log_mapState] at h₁
    exact h₁
  | bindOk _ _ ih₁ ih₂ =>
    intro L y hs
    cases hs with
    | bind hx hf =>
      rw [List.map_append, ← List.append_assoc]
      exact RunL.bindOk (ih₁ L _ hx) (ih₂ _ _ (hf _))
  | bindErr _ ih =>
    intro L y hs
    cases hs with
    | bind hx hf => exact RunL.bindErr (ih L _ hx)
  | loop _ ih =>
    intro L y hs
    cases hs with
    | loop hk => exact RunL.loop (ih L _ (Sim.bind (hk _) (sim_again hk)))

/-- **The logging handler performs the model's events.** Under `logH` the lifted program performs
`tr` exactly when `x` does under `h`, with the same outcome on the model's part, and the log
grows by the encoding of `tr`. -/
theorem runL_logged (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε α) (s : σ)
    (L : List W) (tr : List (Event E)) (o' : Out (σ × List W) ε α) :
    RunL (logH h M) (liftP x) (s, L) tr o' ↔
      ∃ o, RunL h x s tr o ∧ o' = o.mapState (·, L ++ tr.map M.enc) :=
  ⟨fun hr => runL_of_logged hr x (sim_liftP x),
    fun ⟨_, hr, he⟩ => he ▸ logged_of_runL M hr L _ (sim_liftP x)⟩

/-- **The state's log is the `RunL` log.** A run of the logged program from `(s, L)` is a logged
run of `x` from `s`, and it ends with the log `L` extended by the encoding of the events that
run performed. The log after an error holds the operations that returned before it. -/
theorem run_logged (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε α) (s : σ)
    (L : List W) (o' : Out (σ × List W) ε α) :
    (logged h M x).Run (s, L) o' ↔
      ∃ tr o, RunL h x s tr o ∧ o' = o.mapState (·, L ++ tr.map M.enc) := by
  unfold logged
  rw [run_handle]
  exact exists_congr fun tr => runL_logged h M x s L tr o'

/-- **Exactness per event list.** For each `tr`: a logged run ends with the log
`L ++ tr.map M.enc` exactly when it is a `RunL` run with the events `tr`. The encoding is
injective, so no other event list explains that final log. -/
theorem run_logged_exact (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε α) (s : σ)
    (L : List W) (tr : List (Event E)) (o' : Out (σ × List W) ε α) :
    (logged h M x).Run (s, L) o' ∧ o'.state.2 = L ++ tr.map M.enc ↔
      ∃ o, RunL h x s tr o ∧ o' = o.mapState (·, L ++ tr.map M.enc) := by
  rw [run_logged]
  constructor
  · rintro ⟨⟨tr', o, hr, rfl⟩, he⟩
    rw [state_mapState] at he
    cases map_inj M.enc_inj _ _ (List.append_cancel_left he)
    exact ⟨o, hr, rfl⟩
  · rintro ⟨o, hr, rfl⟩
    exact ⟨⟨tr, o, hr, rfl⟩, by rw [state_mapState]⟩

/-- **Logged transitions.** The temporal layer sees a step of the logged program from `(s, L)`
to `(s', L')` exactly when a logged run of `x` leads from `s` to `s'` and `L'` is `L` extended
by its events. -/
theorem toTransition_logged (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε α)
    (s s' : σ) (L L' : List W) :
    (logged h M x).toTransition (s, L) (s', L') ↔
      ∃ tr a, RunL h x s tr (.ok a s') ∧ L' = L ++ tr.map M.enc := by
  simp only [Act.toTransition, run_logged]
  constructor
  · rintro ⟨a, tr, o, hr, he⟩
    cases o <;> cases he
    exact ⟨tr, a, hr, rfl⟩
  · rintro ⟨tr, a, hr, rfl⟩
    exact ⟨a, tr, _, hr, rfl⟩

/-! ## Forgetting the log -/

/-- **Keeping a log changes nothing else.** The model's part of the logged program's outcomes
is exactly the outcomes of `x` under `h`, from any log. -/
theorem run_logged_fst (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε α) (s : σ)
    (L : List W) (o : Out σ ε α) :
    (∃ o', (logged h M x).Run (s, L) o' ∧ o'.mapState Prod.fst = o) ↔ (handle h x).Run s o := by
  have hid : ∀ (L' : List W) (o : Out σ ε α), (o.mapState (·, L')).mapState Prod.fst = o :=
    fun L' o => by cases o <;> rfl
  rw [run_handle]
  constructor
  · rintro ⟨o', ho', rfl⟩
    obtain ⟨tr, o, hr, rfl⟩ := (run_logged h M x s L o').1 ho'
    exact ⟨tr, by rw [hid]; exact hr⟩
  · rintro ⟨tr, hr⟩
    exact ⟨_, (run_logged h M x s L _).2 ⟨tr, o, hr, rfl⟩, hid _ o⟩

/-- The logged program's transitions, without the log, are the handled program's. -/
theorem toTransition_logged_fst (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε α)
    (s s' : σ) (L : List W) :
    (∃ L', (logged h M x).toTransition (s, L) (s', L')) ↔ (handle h x).toTransition s s' := by
  rw [toTransition_handle]
  constructor
  · rintro ⟨L', ht⟩
    obtain ⟨tr, a, hr, -⟩ := (toTransition_logged h M x s s' L L').1 ht
    exact ⟨a, tr, hr⟩
  · rintro ⟨a, tr, hr⟩
    exact ⟨_, (toTransition_logged h M x s s' L _).2 ⟨tr, a, hr, rfl⟩⟩

/-! ## A labelled system with a log -/

section System

variable {Lab : Type}

/-- The next-state relation of the labelled system `acts` under the logging handler. -/
def LoggedNext (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α)
    (r r' : σ × List W) : Prop :=
  ∃ l, (logged h M (acts l)).toTransition r r'

/-- The events of a logged behaviour, in order. -/
def eventsOf (lines : List (Lab × List (Event E))) : List (Event E) :=
  lines.flatMap (·.2)

/-- **Reachable logs are logged behaviours.** The logged system reaches `(s', L')` from `(s, L)`
exactly when lines of the handled system lead from `s` to `s'` and `L'` is `L` extended by
their events. -/
theorem reach_logged_from (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α)
    (s s' : σ) (L L' : List W) :
    Reach (LoggedNext h M acts) (s, L) (s', L') ↔
      ∃ lines, Steps (LStep h acts) s lines s' ∧ L' = L ++ (eventsOf lines).map M.enc := by
  constructor
  · intro hr
    generalize hp : (s, L) = p at hr
    generalize hq : (s', L') = q at hr
    induction hr generalizing s L with
    | refl u =>
      cases hp; cases hq
      exact ⟨[], Steps.refl _, by simp [eventsOf]⟩
    | @step u t v h₁ _ ih =>
      cases hp
      obtain ⟨t₁, L₁⟩ := t
      obtain ⟨l, ht⟩ := h₁
      obtain ⟨tr, a, hr₁, rfl⟩ := (toTransition_logged h M _ _ _ _ _).1 ht
      obtain ⟨lines, hs, hL⟩ := ih t₁ _ rfl hq
      refine ⟨(l, tr) :: lines, Steps.step ⟨a, hr₁⟩ hs, ?_⟩
      simp only [hL, eventsOf, List.flatMap_cons, List.map_append, List.append_assoc]
  · rintro ⟨lines, hs, rfl⟩
    induction hs generalizing L with
    | refl u =>
      simp only [eventsOf, List.flatMap_nil, List.map_nil, List.append_nil]
      exact Reach.refl _
    | @step u u₁ u' ln ls h₁ _ ih =>
      obtain ⟨a, hr₁⟩ := h₁
      have ht := (toTransition_logged h M (acts ln.1) u u₁ L _).2 ⟨ln.2, a, hr₁, rfl⟩
      have := Reach.step (r := LoggedNext h M acts) ⟨ln.1, ht⟩ (ih (L ++ ln.2.map M.enc))
      rw [List.append_assoc, ← List.map_append] at this
      exact this

/-- From the empty log: a reachable logged state holds exactly the encoded events of a logged
behaviour that ends in its model part. -/
theorem reach_logged (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α)
    (s s' : σ) (L : List W) :
    Reach (LoggedNext h M acts) (s, []) (s', L) ↔
      ∃ lines, Steps (LStep h acts) s lines s' ∧ L = (eventsOf lines).map M.enc := by
  rw [reach_logged_from]
  simp only [List.nil_append]

/-- **An event property is a state property.** `P` holds of the event history of every logged
behaviour from `s` exactly when the logged system, started with the empty log, keeps the
invariant "the events the log encodes, with the model state, satisfy `P`". The invariant is a
predicate on states of the logged system, so the temporal layer over states states it. -/
theorem event_invariant_logged (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (s : σ) (P : List (Event E) → σ → Prop) :
    (∀ lines s', Steps (LStep h acts) s lines s' → P (eventsOf lines) s') ↔
      ∀ r, Reach (LoggedNext h M acts) (s, []) r → ∀ tr, r.2 = tr.map M.enc → P tr r.1 := by
  constructor
  · rintro hP ⟨s', L⟩ hr tr rfl
    obtain ⟨lines, hs, hL⟩ := (reach_logged h M acts s s' _).1 hr
    rw [map_inj M.enc_inj _ _ hL]
    exact hP lines s' hs
  · intro hI lines s' hs
    exact hI (s', _) ((reach_logged h M acts s s' _).2 ⟨lines, hs, rfl⟩) _ rfl

/-- **The logged system is the handled system with a log beside it.** Forgetting the log, its
reachability is that of the system the model checker explores. -/
theorem reach_logged_fst (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α)
    (s s' : σ) (L : List W) :
    (∃ L', Reach (LoggedNext h M acts) (s, L) (s', L')) ↔
      Reach (fun t t' => ∃ l, (handle h (acts l)).toTransition t t') s s' := by
  rw [← steps_iff]
  constructor
  · rintro ⟨L', hr⟩
    obtain ⟨lines, hs, -⟩ := (reach_logged_from h M acts s s' L L').1 hr
    exact ⟨lines, hs⟩
  · rintro ⟨lines, hs⟩
    exact ⟨_, (reach_logged_from h M acts s s' L _).2 ⟨lines, hs, rfl⟩⟩

end System

/-! ## The logged system as a `Spec` -/

section Spec

open TypedTLA

variable {Lab : Type}

/-- Initial states of a system with a log: `init` on the model's part, and the empty log. -/
def fromEmpty (init : σ → Prop) (r : σ × List W) : Prop := init r.1 ∧ r.2 = []

/-- The labelled system `acts` under the logging handler, as a `Spec` over states that carry
the log: it starts from `init` with the empty log, and its actions are the logged programs of
the labels in `labels`. -/
def loggedSpec (h : Handler E σ ε) (M : Matcher E W) (init : σ → Prop) (labels : List Lab)
    (acts : Lab → Prog E σ ε Unit) : Spec (σ × List W) ε where
  init := fromEmpty init
  actions := labels.map fun l => logged h M (acts l)

/-- A step of the logged `Spec` is a logged transition of one of its labels. -/
theorem loggedSpec_next (h : Handler E σ ε) (M : Matcher E W) (init : σ → Prop)
    (labels : List Lab) (acts : Lab → Prog E σ ε Unit) (r r' : σ × List W) :
    (loggedSpec h M init labels acts).next r r' ↔
      ∃ l ∈ labels, (logged h M (acts l)).toTransition r r' := by
  simp only [Spec.next, loggedSpec, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, ht⟩; exact ⟨l, hl, ht⟩
  · rintro ⟨l, hl, ht⟩; exact ⟨_, ⟨l, hl, rfl⟩, ht⟩

/-- Every state of a behaviour of `□[r]` is reachable from its first state. -/
theorem reach_of_nextOrStutter {S : Type} {r : S → S → Prop} {b : Behavior S}
    (hb : NextOrStutter r b) (k : Nat) : Reach r (b 0) (b k) := by
  induction k with
  | zero => exact .refl _
  | succ n ih =>
    rcases hb n with ht | heq
    · exact ih.trans (.step ht (.refl _))
    · rw [heq]; exact ih

/-- A reachable state lies on a behaviour of `□[r]`: follow the path, then stutter. -/
theorem Reach.behavior {S : Type} {r : S → S → Prop} {a c : S} (h : Reach r a c) :
    ∃ b : Behavior S, b 0 = a ∧ NextOrStutter r b ∧ ∃ k, b k = c := by
  induction h with
  | refl s => exact ⟨fun _ => s, rfl, fun _ => Or.inr rfl, 0, rfl⟩
  | @step s t u h₁ _ ih =>
    obtain ⟨b, h0, hn, k, hk⟩ := ih
    refine ⟨fun n => match n with | 0 => s | n + 1 => b n, rfl, fun i => ?_, k + 1, hk⟩
    cases i with
    | zero => exact Or.inl (show r s (b 0) by rw [h0]; exact h₁)
    | succ n => exact hn n

/-- **An event property is an `□` formula of the logged `Spec`.** If `P` holds of the event
history of every logged behaviour of the handled system from `init`, every behaviour of the
logged `Spec` satisfies `□` of the state predicate "the events the log encodes, with the model
state, satisfy `P`", in Typed TLA's `Satisfies`. The labels of the `Spec` may be any list. -/
theorem event_always_logged (h : Handler E σ ε) (M : Matcher E W) (init : σ → Prop)
    (labels : List Lab) (acts : Lab → Prog E σ ε Unit) (P : List (Event E) → σ → Prop)
    (hP : ∀ s lines s', init s → Steps (LStep h acts) s lines s' → P (eventsOf lines) s')
    {b : Behavior (σ × List W)} (hb : (loggedSpec h M init labels acts).IsBehavior b) :
    Satisfies b (.always (.state fun r => ∀ tr, r.2 = tr.map M.enc → P tr r.1)) := by
  have hn : NextOrStutter (LoggedNext h M acts) b := fun i =>
    (hb.2 i).imp (fun ht => by
      obtain ⟨l, -, ht⟩ := (loggedSpec_next h M init labels acts _ _).1 ht
      exact ⟨l, ht⟩) id
  simp only [Satisfies, Behavior.drop, Nat.add_zero]
  intro k
  have hr := reach_of_nextOrStutter hn k
  have h0 : b 0 = ((b 0).1, []) := by rw [← hb.1.2]
  rw [h0] at hr
  exact (event_invariant_logged h M acts (b 0).1 P).1 (fun lines s' => hP _ lines s' hb.1.1) _ hr

/-- **Event properties are exactly the `□` state formulas over the log**, when the labels of the
`Spec` are all the labels: `P` holds of the event history of every logged behaviour from `init`
exactly when every behaviour of the logged `Spec` satisfies `□ (P of the decoded log)`. -/
theorem event_always_logged_iff (h : Handler E σ ε) (M : Matcher E W) (init : σ → Prop)
    (labels : List Lab) (acts : Lab → Prog E σ ε Unit) (hcov : ∀ l, l ∈ labels)
    (P : List (Event E) → σ → Prop) :
    (∀ s lines s', init s → Steps (LStep h acts) s lines s' → P (eventsOf lines) s') ↔
      ∀ b, (loggedSpec h M init labels acts).IsBehavior b →
        Satisfies b (.always (.state fun r => ∀ tr, r.2 = tr.map M.enc → P tr r.1)) := by
  constructor
  · intro hP b hb
    exact event_always_logged h M init labels acts P hP hb
  · intro hA s lines s' hi hs
    obtain ⟨b, h0, hn, k, hk⟩ := ((reach_logged h M acts s s' _).2 ⟨lines, hs, rfl⟩).behavior
    have hb : (loggedSpec h M init labels acts).IsBehavior b :=
      ⟨by rw [h0]; exact ⟨hi, rfl⟩, fun i => (hn i).imp
        (fun ⟨l, ht⟩ => (loggedSpec_next h M init labels acts _ _).2 ⟨l, hcov l, ht⟩) id⟩
    have hk' := hA b hb
    simp only [Satisfies, Behavior.drop, Nat.add_zero] at hk'
    have := hk' k (eventsOf lines) (by rw [hk])
    rw [hk] at this
    exact this

end Spec

/-! ## The log in handler state

A model with effects binds its interface to a handler over the handler's own state
(`EModel.toSpec`). With the logging handler that state is `τ × List W`, and the world is
`ρ × (τ × List W)`. Reassociating it to `(ρ × τ) × List W` gives the logged system of the
handler placed in the world. -/

section World

variable {ρ τ : Type}

/-- A world whose handler state carries the log, read as a world with the log beside it. -/
def logAssoc (w : ρ × (τ × List W)) : (ρ × τ) × List W := ((w.1, w.2.1), w.2.2)

/-- Reassociation loses nothing. -/
theorem logAssoc_inj {w w' : ρ × (τ × List W)} (h : logAssoc w = logAssoc w') : w = w' := by
  obtain ⟨r, t, L⟩ := w
  obtain ⟨r', t', L'⟩ := w'
  simp only [logAssoc, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  rfl

/-- One logged operation that returns: the handler returns, and the event is appended. -/
theorem run_logH_ok (h : Handler E σ ε) (M : Matcher E W) (c : E β) (r r' : σ × List W) (b : β) :
    (logH h M β c).Run r (.ok b r') ↔
      (h β c).Run r.1 (.ok b r'.1) ∧ r'.2 = r.2 ++ [M.enc ⟨c, b⟩] := by
  rw [run_logH]
  constructor
  · rintro ⟨o, ho, he⟩
    cases o <;> cases he
    exact ⟨ho, rfl⟩
  · rintro ⟨ho, he⟩
    obtain ⟨s', L'⟩ := r'
    cases he
    exact ⟨_, ho, rfl⟩

/-- A good run of a program on the second component of a pair. -/
theorem run_zoom_snd_ok (x : Act τ ε β) (w w' : ρ × τ) (b : β) :
    (Act.zoom (Lens.snd ρ τ) x).Run w (.ok b w') ↔ w'.1 = w.1 ∧ x.Run w.2 (.ok b w'.2) := by
  rw [Act.run_zoom]
  constructor
  · rintro ⟨o, ho, he⟩
    cases o <;> cases he
    exact ⟨rfl, ho⟩
  · rintro ⟨h₁, ho⟩
    obtain ⟨r', t'⟩ := w'
    cases h₁
    exact ⟨_, ho, rfl⟩

/-- The logging handler in the world is, up to reassociation, the logging handler of the
handler in the world, on operations that return. -/
theorem run_logH_at (h : Handler E τ ε) (M : Matcher E W) (c : E β) (w w' : ρ × (τ × List W))
    (b : β) :
    (Handler.at (Lens.snd ρ (τ × List W)) (logH h M) β c).Run w (.ok b w') ↔
      (logH (Handler.at (Lens.snd ρ τ) h) M β c).Run (logAssoc w) (.ok b (logAssoc w')) := by
  simp only [Handler.at, run_zoom_snd_ok, run_logH_ok, logAssoc]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩; exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨h₁, h₂, h₃⟩

/-- Forward simulation through reassociation. -/
theorem hsim_logAssoc (h : Handler E τ ε) (M : Matcher E W) :
    HSim (fun (w : ρ × (τ × List W)) v => logAssoc w = v)
      (Handler.at (Lens.snd ρ (τ × List W)) (logH h M)) (logH (Handler.at (Lens.snd ρ τ) h) M) := by
  rintro β c w _ b w' rfl ho
  exact ⟨_, (run_logH_at h M c w w' b).1 ho, rfl⟩

/-- Backward simulation through reassociation. -/
theorem hsim_logAssoc_symm (h : Handler E τ ε) (M : Matcher E W) :
    HSim (fun v (w : ρ × (τ × List W)) => logAssoc w = v)
      (logH (Handler.at (Lens.snd ρ τ) h) M) (Handler.at (Lens.snd ρ (τ × List W)) (logH h M)) := by
  rintro β c _ w b v' rfl ho
  exact ⟨(v'.1.1, (v'.1.2, v'.2)), (run_logH_at h M c w _ b).2 ho, rfl⟩

/-- A workload in the world with the log in handler state simulates the same workload with the
log beside the world. -/
theorem psim_logAssoc : ∀ {α : Type} (x : Prog E ρ ε α),
    PSim (fun (w : ρ × (τ × List W)) v => logAssoc w = v)
      (inWorld (τ × List W) x) (liftP (W := W) (inWorld τ x))
  | _, .act x => .act fun w _ o₁ hR ho => by
      cases hR
      obtain ⟨o, ho', rfl⟩ := (Act.run_zoom _ x w o₁).1 ho
      refine ⟨o.mapState fun r => ((r, w.2.1), w.2.2), (Act.run_zoom _ _ _ _).2
        ⟨o.mapState fun r => (r, w.2.1), (Act.run_zoom _ _ _ _).2 ⟨o, ho', rfl⟩, ?_⟩, ?_⟩
      · cases o <;> rfl
      · cases o <;> exact ⟨rfl, rfl⟩
  | _, .op c => .op c
  | _, .bind x f => .bind (psim_logAssoc x) (fun a => psim_logAssoc (f a))
  | _, .loop k a => .loop (fun a => psim_logAssoc (k a)) a

/-- The converse of `psim_logAssoc`. -/
theorem psim_logAssoc_symm : ∀ {α : Type} (x : Prog E ρ ε α),
    PSim (fun v (w : ρ × (τ × List W)) => logAssoc w = v)
      (liftP (W := W) (inWorld τ x)) (inWorld (τ × List W) x)
  | _, .act x => .act fun _ w o₁ hR ho => by
      cases hR
      obtain ⟨o', ho', rfl⟩ := (Act.run_zoom _ _ _ o₁).1 ho
      obtain ⟨o, ho'', rfl⟩ := (Act.run_zoom _ x _ o').1 ho'
      refine ⟨_, (Act.run_zoom _ x w _).2 ⟨o, ho'', rfl⟩, ?_⟩
      cases o <;> exact ⟨rfl, rfl⟩
  | _, .op c => .op c
  | _, .bind x f => .bind (psim_logAssoc_symm x) (fun a => psim_logAssoc_symm (f a))
  | _, .loop k a => .loop (fun a => psim_logAssoc_symm (k a)) a

/-- **The log in handler state is the `RunL` log.** In the world `ρ × (τ × List W)`, a workload
under the logging handler ends well with the events `tr` exactly when it does so under `h` on
the world without the log, and the log in the handler's state grew by the encoding of `tr`.
Good outcomes only: the proof goes through `runL_sim`, which is silent on failures. -/
theorem runL_logH_world (h : Handler E τ ε) (M : Matcher E W) (x : Prog E ρ ε α)
    (w w' : ρ × (τ × List W)) (tr : List (Event E)) (a : α) :
    RunL (Handler.at (Lens.snd ρ (τ × List W)) (logH h M)) (inWorld (τ × List W) x) w tr
        (.ok a w') ↔
      RunL (Handler.at (Lens.snd ρ τ) h) (inWorld τ x) (w.1, w.2.1) tr (.ok a (w'.1, w'.2.1)) ∧
        w'.2.2 = w.2.2 ++ tr.map M.enc := by
  constructor
  · intro hr
    obtain ⟨o₂, hr₂, he, hR⟩ := runL_sim (hsim_logAssoc h M) hr trivial _ _ (psim_logAssoc x) rfl
    obtain ⟨o, hr', he'⟩ := (runL_logged _ M _ (w.1, w.2.1) w.2.2 tr o₂).1 hr₂
    subst he'
    cases o with
    | err _ _ => cases he
    | ok a' v =>
      cases he
      have hR' : logAssoc w' = (v, w.2.2 ++ tr.map M.enc) := hR
      simp only [logAssoc, Prod.mk.injEq] at hR'
      obtain ⟨rfl, hL⟩ := hR'
      exact ⟨hr', hL⟩
  · rintro ⟨hr, hL⟩
    have hr₂ := (runL_logged (Handler.at (Lens.snd ρ τ) h) M (inWorld τ x) (w.1, w.2.1) w.2.2 tr
      _).2 ⟨_, hr, rfl⟩
    obtain ⟨o₁, hr₁, he, hR⟩ :=
      runL_sim (hsim_logAssoc_symm h M) hr₂ trivial _ w (psim_logAssoc_symm x) rfl
    cases o₁ with
    | err _ _ => cases he
    | ok a' w'' =>
      cases he
      have : w'' = w' := logAssoc_inj (hR.trans (by rw [← hL]; rfl))
      rw [← this]
      exact hr₁

end World

/-! ## What is logged is what replays -/

/-- The logged program writes what the validator reads: a run of `logged` from the empty log
ends with a log that `replay` consumes, reaching the same model outcome. -/
theorem replay_logged [DecidableEq W] (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε α)
    (s : σ) (o' : Out (σ × List W) ε α) (hr : (logged h M x).Run (s, []) o') :
    (replay h M x).Run (s, o'.state.2) (o'.mapState fun r => (r.1, [])) := by
  obtain ⟨tr, o, hl, rfl⟩ := (run_logged h M x s [] o').1 hr
  refine (run_replay h M x s _ _).2 ⟨tr, [], o, ?_, hl, ?_⟩
  · rw [state_mapState]; simp
  · rw [mapState_mapState]; rfl

end Prog

/-! ## Models with effects: the log in handler state -/

namespace EModel

open TypedTLA Prog

variable {E : Type → Type} {ρ τ ε Lab W : Type}

/-- **A step of the model bound to the logging handler** is a logged line of the model bound to
`h`, with the log in the handler's state extended by the line's events. -/
theorem step_logH (Md : EModel E ρ ε Lab) (h : Handler E τ ε) (M : Matcher E W) (l : Lab)
    (w w' : ρ × (τ × List W)) :
    Md.step (logH h M) l w w' ↔
      ∃ tr, LStep (Handler.at (Lens.snd ρ τ) h) (fun l => inWorld τ (Md.acts l)) (w.1, w.2.1)
        (l, tr) (w'.1, w'.2.1) ∧ w'.2.2 = w.2.2 ++ tr.map M.enc := by
  simp only [step, bound, toTransition_handle, LStep, runL_logH_world]
  constructor
  · rintro ⟨a, tr, hr, hL⟩; exact ⟨tr, ⟨a, hr⟩, hL⟩
  · rintro ⟨tr, ⟨a, hr⟩, hL⟩; exact ⟨a, tr, hr, hL⟩

/-- The same step, as a transition of the logged system of the handler placed in the world. -/
theorem step_logH_assoc (Md : EModel E ρ ε Lab) (h : Handler E τ ε) (M : Matcher E W) (l : Lab)
    (w w' : ρ × (τ × List W)) :
    Md.step (logH h M) l w w' ↔
      (logged (Handler.at (Lens.snd ρ τ) h) M (inWorld τ (Md.acts l))).toTransition
        (logAssoc w) (logAssoc w') := by
  simp only [step_logH, logAssoc, toTransition_logged, LStep]
  constructor
  · rintro ⟨tr, ⟨a, hr⟩, hL⟩; exact ⟨tr, a, hr, hL⟩
  · rintro ⟨tr, a, hr, hL⟩; exact ⟨tr, ⟨a, hr⟩, hL⟩

/-- **The model bound to the logging handler is a logged `Spec`.** Its behaviours, from handler
states `I` with the empty log, are the behaviours of the logged system of the world
(`loggedSpec`), reassociated. -/
theorem toSpec_logH_isBehavior (Md : EModel E ρ ε Lab) (h : Handler E τ ε) (M : Matcher E W)
    (I : τ → Prop) (b : Behavior (ρ × (τ × List W))) :
    (Md.toSpec (logH h M) (fromEmpty I)).IsBehavior b ↔
      (loggedSpec (Handler.at (Lens.snd ρ τ) h) M (fun v : ρ × τ => Md.init v.1 ∧ I v.2)
        Md.labels (fun l => inWorld τ (Md.acts l))).IsBehavior fun k => logAssoc (b k) := by
  unfold Spec.IsBehavior NextOrStutter
  refine and_congr ?_ (forall_congr' fun k => or_congr ?_ ?_)
  · simp only [toSpec, loggedSpec, fromEmpty, logAssoc, and_assoc]
  · rw [toSpec_next, loggedSpec_next]
    exact exists_congr fun l => and_congr_right fun _ => step_logH_assoc Md h M l _ _
  · exact ⟨fun he => congrArg logAssoc he, fun he => logAssoc_inj he⟩

/-- **An event property of a model with effects is an `□` formula of the bound model**, with
the log in handler state. If `P` holds of the event history of every logged behaviour of `Md`
bound to `h`, every behaviour of `Md` bound to the logging handler `logH h M`, started with the
empty log, satisfies `□ (P of the decoded log and the world without it)`. -/
theorem event_always_logged (Md : EModel E ρ ε Lab) (h : Handler E τ ε) (M : Matcher E W)
    (I : τ → Prop) (P : List (Event E) → ρ × τ → Prop)
    (hP : ∀ w lines w', Md.init w.1 → I w.2 →
      Steps (LStep (Handler.at (Lens.snd ρ τ) h) fun l => inWorld τ (Md.acts l)) w lines w' →
      P (eventsOf lines) w')
    {b : Behavior (ρ × (τ × List W))} (hb : (Md.toSpec (logH h M) (fromEmpty I)).IsBehavior b) :
    Satisfies b
      (.always (.state fun w => ∀ tr, w.2.2 = tr.map M.enc → P tr (w.1, w.2.1))) := by
  have := Prog.event_always_logged _ M _ Md.labels _ P
    (fun s lines s' hi => hP s lines s' hi.1 hi.2) ((toSpec_logH_isBehavior Md h M I b).1 hb)
  simp only [Satisfies, Behavior.drop, Nat.add_zero] at this ⊢
  exact this

/-- The same as an equivalence, when the model's labels are all the labels. -/
theorem event_always_logged_iff (Md : EModel E ρ ε Lab) (h : Handler E τ ε) (M : Matcher E W)
    (I : τ → Prop) (hcov : ∀ l, l ∈ Md.labels) (P : List (Event E) → ρ × τ → Prop) :
    (∀ w lines w', Md.init w.1 → I w.2 →
        Steps (LStep (Handler.at (Lens.snd ρ τ) h) fun l => inWorld τ (Md.acts l)) w lines w' →
        P (eventsOf lines) w') ↔
      ∀ b, (Md.toSpec (logH h M) (fromEmpty I)).IsBehavior b → Satisfies b
        (.always (.state fun w => ∀ tr, w.2.2 = tr.map M.enc → P tr (w.1, w.2.1))) := by
  constructor
  · intro hP b hb
    exact event_always_logged Md h M I P hP hb
  · intro hA w lines w' hi hI hs
    refine (Prog.event_always_logged_iff (Handler.at (Lens.snd ρ τ) h) M
      (fun v : ρ × τ => Md.init v.1 ∧ I v.2) Md.labels _ hcov P).2 (fun b' hb' => ?_)
      w lines w' ⟨hi, hI⟩ hs
    have := hA (fun k => ((b' k).1.1, ((b' k).1.2, (b' k).2)))
      ((toSpec_logH_isBehavior Md h M I _).2 hb')
    simp only [Satisfies, Behavior.drop, Nat.add_zero] at this ⊢
    exact this

/-! ## Conservativity of the log, with fairness -/

/-- The logging handler simulates the handler it logs, forgetting the log. -/
theorem _root_.Composed.Prog.hsim_log_fwd (h : Handler E τ ε) (M : Matcher E W) :
    HSim (fun (r : τ × List W) t => r.1 = t) (logH h M) h := by
  rintro β c r _ b r' rfl hr
  exact ⟨_, ((run_logH_ok h M c r r' b).1 hr).1, rfl⟩

/-- The handler is simulated by its logging handler, from any log. -/
theorem _root_.Composed.Prog.hsim_log_bwd (h : Handler E τ ε) (M : Matcher E W) :
    HSim (fun t (r : τ × List W) => r.1 = t) h (logH h M) := by
  rintro β c _ r b t' rfl hr
  exact ⟨(t', _), (run_logH_ok h M c r _ b).2 ⟨hr, rfl⟩, rfl⟩

/-- **Keeping a log is conservative for behaviours.** The workload parts of the behaviours of
the model bound to the logging handler are those of the model bound to `h`. -/
theorem logged_obs (Md : EModel E ρ ε Lab) (h : Handler E τ ε) (M : Matcher E W) (I : τ → Prop)
    (o : Behavior ρ) :
    (∃ b₁, (Md.toSpec (logH h M) (fromEmpty I)).IsBehavior b₁ ∧ o = fun k => (b₁ k).1) ↔
      ∃ b₂, (Md.toSpec h I).IsBehavior b₂ ∧ o = fun k => (b₂ k).1 :=
  obs_eq Md (hsim_log_fwd h M) (hsim_log_bwd h M) (fun t₁ ht => ⟨t₁.1, ht.1, rfl⟩)
    (fun t₂ ht => ⟨(t₂, []), ⟨ht, rfl⟩, rfl⟩) o

/-- **Keeping a log is conservative for fair behaviours, for views that ignore the log.** For a
view `v` of the world without the log, the observations of the `WF_v`/`SF_v`-fair behaviours of
the model bound to the logging handler are those of the fair behaviours of the model bound to
`h`. The restriction on the view is needed: `Forced.logged_fairness_needs_log_free_view`. -/
theorem logged_fair_obs {V : Type} (Md : EModel E ρ ε Lab) (h : Handler E τ ε)
    (M : Matcher E W) (I : τ → Prop) (v : ρ × τ → V) (wf sf : Lab → Prop)
    (hl : ∀ l, wf l ∨ sf l → l ∈ Md.labels) (o : Behavior V) :
    (∃ b₁, Md.Fair (logH h M) (fromEmpty I) (fun w => v (w.1, w.2.1)) wf sf b₁ ∧
        o = fun k => v ((b₁ k).1, (b₁ k).2.1)) ↔
      ∃ b₂, Md.Fair h I v wf sf b₂ ∧ o = fun k => v (b₂ k) :=
  fair_obs_eq Md (hsim_log_fwd h M) (hsim_log_bwd h M) hl (fun t₁ ht => ⟨t₁.1, ht.1, rfl⟩)
    (fun t₂ ht => ⟨(t₂, []), ⟨ht, rfl⟩, rfl⟩)
    (fun w₁ w₂ hw => by
      obtain ⟨h₁, h₂⟩ := hw
      obtain ⟨r, t⟩ := w₂
      cases h₁
      cases h₂
      rfl) o

end EModel

end Composed
