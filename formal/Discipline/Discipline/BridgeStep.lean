import Discipline.BridgeGuard

/-!
# The model with effects of an IR model has the IR's runs

`Discipline.Bridge` builds `EModel.ofIR` and reads its bound steps as source runs of translated
terms. `Discipline.faithful` (here in the form `ir_seval`, which keeps the shape of the
successor) says that those source runs, under the model's handler `hd`, are the runs of the IR
action's denotation `SpockIR.actionProg`. This file composes the two:

* `ofIR_step_of_ir`: an IR step of an accepted label is a step of the bound model between the
  worlds of the two states. No hypothesis on failures.
* `ir_of_ofIR_step`: a step of the bound model from the world of a state from which the IR
  action has no failing run is an IR step to a state whose world it reaches. No hypothesis on
  the label: a refused label has no step.
* `ofIR_step_iff`: the two together.
* `ir_errs_of_ofIR`: a failing run of the bound action is a failing run of the IR action. The
  converse does not hold (see `Discipline.faithful_err`).
* `ofIR_behaviourG_iff`: **the behaviours of the bound model are the IR's behaviours**, state
  by state through `split`, within a guard (`Discipline.BridgeGuard`), for a model that meets
  `Emitted` and `SafeG`. `ofIR_behaviour_iff` is the case of the guard that keeps everything,
  and `Discipline.BridgeConstraint` the case of a model's constraints.

`Emitted` and `SafeG` are the hypotheses, and `Discipline.BridgeCheck` decides both:

* `Emitted`: the context is the layout's program; operations with a result yield pairs
  (`OpsPair`); every label passes `labelB`; every initial state holds the handle `t₀` in its
  carrier field. The last one is a restriction: `EModel.toSpec` takes the initial workload
  states and the initial handler states separately, so a model whose `init` yields two
  different handles is outside.
* `SafeG`: no label has a failing run from a state the IR reaches within the guard
  (`IRReachG`). `faithful` needs it at each state (a term may have a good run where the IR
  action fails on a budget error). `Safe`, `IRReach`, `IRBehavior` are `SafeG`, `IRReachG`,
  `IRBehaviorG` at `Guard.top`.
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Source (SEval)
open TypedTLA (Behavior NextOrStutter)

variable {L : Layout} {c : Ctx} {fuel : Nat}

theorem frame0_plug (L : Layout) (a : ActionId) (s : Val) (args : List Val) :
    frame0 L a (plugL L.cf s P) args = frame0 L a s args := by
  simp [frame0, plugL_plugL]

/-- **`faithful`, with the successor's world.** For an accepted label and a state with a
carrier: each IR successor is the end of a good source run of the term under the model's
handler, and each source run is a failing IR run or ends in an IR successor. -/
theorem ir_seval (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel)) {l : Label}
    {t : Translated} (ht : translate L l.1 = .ok t) (hl : labelB L l = true) {s t₀ : Val}
    (hs : carrierL L.cf s = some t₀) (ob : Val → Val) :
    (∀ s', IRStep c fuel l s s' → ∃ log d t',
      SEval (hd (L.den c fuel)) ob (t.term.toTm (L.den c fuel))
        (env0 t (frame0 L l.1 s l.2) t₀) () log (.ok (d, t') ()) ∧
      s' = plugL L.cf d t' ∧ carrierL L.cf s' = some t' ∧ split L.cf s' = (plugL L.cf d P, t')) ∧
    (∀ log o, SEval (hd (L.den c fuel)) ob (t.term.toTm (L.den c fuel))
        (env0 t (frame0 L l.1 s l.2) t₀) () log o →
      IRErrs c fuel l s ∨ ∃ d t', o = .ok (d, t') () ∧ IRStep c fuel l s (plugL L.cf d t') ∧
        carrierL L.cf (plugL L.cf d t') = some t' ∧
        split L.cf (plugL L.cf d t') = (plugL L.cf d P, t')) := by
  obtain ⟨t₂, ht₂, hi, -, ha, -⟩ := labelB_spec hl
  cases ht₂.symm.trans ht
  obtain ⟨act, real, H, htr, hI, hokr, herr⟩ := start hc ht hi hp hs ha
  refine ⟨fun s' hst => ?_, fun log o hse => ?_⟩
  · obtain ⟨log, o, hse, hg⟩ := tr_fwd ob H htr hI ((hokr s').1 hst)
    obtain ⟨d, t', rfl, he, hc', hsp⟩ := good_split H.nodup hg
    exact ⟨log, d, t', hse, he, hc', hsp⟩
  · rcases tr_bwd ob H htr hI hse with he | ⟨s', hg, hst⟩
    · exact Or.inl (herr.2 he)
    · obtain ⟨d, t', rfl, rfl, hc', hsp⟩ := good_split H.nodup hg
      exact Or.inr ⟨d, t', rfl, (hokr _).2 hst, hc', hsp⟩

/-! ## Steps -/

/-- **An IR step is a step of the bound model.** -/
theorem ofIR_step_of_ir (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel))
    (labels : List Label) {l : Label} (hl : labelB L l = true) {s t₀ : Val}
    (hs : carrierL L.cf s = some t₀) {s' : Val} (h : IRStep c fuel l s s') :
    (EModel.ofIR L c fuel labels).step (hd (L.den c fuel)) l (split L.cf s) (split L.cf s') ∧
      ∃ t', carrierL L.cf s' = some t' := by
  obtain ⟨t, ht, -⟩ := labelB_spec hl
  obtain ⟨log, d, t', hse, -, hc', hsp⟩ := (ir_seval hc hp ht hl hs id).1 s' h
  rw [split_fst hs]
  exact ⟨(step_seval _ id l _ _ _).2 ⟨t, ht, hl, log, d, t', by rw [frame0_plug]; exact hse, hsp⟩,
    t', hc'⟩

/-- **A step of the bound model is an IR step**, from a state from which the IR action has no
failing run. -/
theorem ir_of_ofIR_step (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel))
    {labels : List Label} {l : Label} {s t₀ : Val} (hs : carrierL L.cf s = some t₀)
    (hsafe : ¬ IRErrs c fuel l s) {w' : Val × Val}
    (h : (EModel.ofIR L c fuel labels).step (hd (L.den c fuel)) l (split L.cf s) w') :
    ∃ s', IRStep c fuel l s s' ∧ w' = split L.cf s' ∧ ∃ t', carrierL L.cf s' = some t' := by
  rw [split_fst hs] at h
  obtain ⟨t, ht, hl, log, d, t', hse, rfl⟩ := (step_seval _ id l _ _ _).1 h
  rw [frame0_plug] at hse
  rcases (ir_seval hc hp ht hl hs id).2 log _ hse with he | ⟨d₂, t₂, ho, hst, hc', hsp⟩
  · exact (hsafe he).elim
  · cases ho
    exact ⟨_, hst, hsp.symm, t', hc'⟩

/-- **The bound model's steps are the IR's**, for an accepted label, from a state with a
carrier from which the IR action has no failing run. -/
theorem ofIR_step_iff (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel))
    (labels : List Label) {l : Label} (hl : labelB L l = true) {s t₀ : Val}
    (hs : carrierL L.cf s = some t₀) (hsafe : ¬ IRErrs c fuel l s) (w' : Val × Val) :
    (EModel.ofIR L c fuel labels).step (hd (L.den c fuel)) l (split L.cf s) w' ↔
      ∃ s', IRStep c fuel l s s' ∧ w' = split L.cf s' :=
  ⟨fun h => let ⟨s', hst, he, _⟩ := ir_of_ofIR_step hc hp hs hsafe h; ⟨s', hst, he⟩,
   fun ⟨_, hst, he⟩ => he ▸ (ofIR_step_of_ir hc hp labels hl hs hst).1⟩

/-- **A failing run of the bound action is a failing run of the IR action.** -/
theorem ir_errs_of_ofIR (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel))
    {labels : List Label} {l : Label} {s t₀ : Val} (hs : carrierL L.cf s = some t₀)
    (h : ((EModel.ofIR L c fuel labels).bound (hd (L.den c fuel)) l).Errs (split L.cf s)) :
    IRErrs c fuel l s := by
  obtain ⟨e, w', hr⟩ := h
  obtain ⟨tr, hrl⟩ := (Prog.run_handle _ _ _ _).1 hr
  rw [split_fst hs] at hrl
  obtain ⟨t, ht, hl, t', hr', -⟩ := runL_irAct_err.1 hrl
  obtain ⟨t₂, ht₂, -, hok, -, hnot⟩ := labelB_spec hl
  cases ht₂.symm.trans ht
  have hse := (Source.adequacy_err (hd := hd (L.den c fuel)) id (disciplineRB_sound _ hok).1
    (Source.rel_initEnv _ t₀ hnot) () () tr e).2 ⟨t', hr'⟩
  rw [frame0_plug] at hse
  rcases (ir_seval hc hp ht hl hs id).2 tr _ hse with he | ⟨_, _, ho, -⟩
  · exact he
  · cases ho

/-! ## Behaviours -/

/-- **A behaviour of the IR model over the labels, within a guard**: an initial state the guard
keeps, then steps of the labels' actions that the guard keeps, or stutters. -/
def IRBehaviorG (c : Ctx) (fuel : Nat) (labels : List Label) (G : Guard) (e : Nat → Val) : Prop :=
  (IRInit c fuel (e 0) ∧ G.init (e 0) = true) ∧
    ∀ k, (∃ l ∈ labels, IRStep c fuel l (e k) (e (k + 1)) ∧ G.step (e k) (e (k + 1)) = true) ∨
      e (k + 1) = e k

/-- **The states the IR model reaches by steps of the labels that the guard keeps.** Under the
guard of a model's constraints these are the states the engine expands. -/
inductive IRReachG (c : Ctx) (fuel : Nat) (labels : List Label) (G : Guard) : Val → Prop
  | init {s : Val} : IRInit c fuel s → G.init s = true → IRReachG c fuel labels G s
  | step {s s' : Val} {l : Label} : IRReachG c fuel labels G s → l ∈ labels →
      IRStep c fuel l s s' → G.step s s' = true → IRReachG c fuel labels G s'

/-- No label has a failing run from a state the IR reaches within the guard. -/
def SafeG (c : Ctx) (fuel : Nat) (labels : List Label) (G : Guard) : Prop :=
  ∀ s, IRReachG c fuel labels G s → ∀ l ∈ labels, ¬ IRErrs c fuel l s

/-- A behaviour of the IR model over the labels: an initial state, then steps of the labels'
actions or stutters (`irBehavior_iff`). -/
abbrev IRBehavior (c : Ctx) (fuel : Nat) (labels : List Label) : (Nat → Val) → Prop :=
  IRBehaviorG c fuel labels .top

/-- The states the IR model reaches by steps of the labels. -/
abbrev IRReach (c : Ctx) (fuel : Nat) (labels : List Label) : Val → Prop :=
  IRReachG c fuel labels .top

/-- No label has a failing run from a state the IR reaches. -/
abbrev Safe (c : Ctx) (fuel : Nat) (labels : List Label) : Prop := SafeG c fuel labels .top

/-- The unguarded behaviours, without the guard's clauses. -/
theorem irBehavior_iff {labels : List Label} {e : Nat → Val} :
    IRBehavior c fuel labels e ↔ IRInit c fuel (e 0) ∧
      ∀ k, (∃ l ∈ labels, IRStep c fuel l (e k) (e (k + 1))) ∨ e (k + 1) = e k := by
  simp [IRBehaviorG, Guard.top]

/-- **The model is one the bridge covers.** -/
structure Emitted (L : Layout) (c : Ctx) (fuel : Nat) (labels : List Label) (t₀ : Val) : Prop where
  prog : c.prog = L.prog
  pair : OpsPair (L.den c fuel)
  labels : ∀ l ∈ labels, labelB L l = true
  init : ∀ s, IRInit c fuel s → carrierL L.cf s = some t₀

variable {labels : List Label} {t₀ : Val} {G : Guard}

/-- A state reached within a guard is reached. -/
theorem IRReachG.reach {s : Val} (hr : IRReachG c fuel labels G s) : IRReach c fuel labels s := by
  induction hr with
  | init h _ => exact .init h rfl
  | step _ hl hst _ ih => exact .step ih hl hst rfl

/-- Every state the IR reaches has a carrier. -/
theorem Emitted.carrier_reach (E : Emitted L c fuel labels t₀) {s : Val}
    (hr : IRReachG c fuel labels G s) : ∃ t, carrierL L.cf s = some t := by
  induction hr with
  | init h _ => exact ⟨t₀, E.init _ h⟩
  | step _ hl hst _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact (ofIR_step_of_ir E.prog E.pair labels (E.labels _ hl) ht hst).2

/-- A world related to the world of a reachable state: the same data state, and a handler state
related to the state's carrier. -/
theorem Emitted.world_reach (E : Emitted L c fuel labels t₀) {τ₁ : Type} {R : τ₁ → Val → Prop}
    {s : Val} (hr : IRReachG c fuel labels G s) {w : Val × τ₁}
    (hW : Prog.World R w (split L.cf s)) :
    w.1 = plugL L.cf s P ∧ ∃ t, carrierL L.cf s = some t ∧ R w.2 t := by
  obtain ⟨t, ht⟩ := E.carrier_reach hr
  exact ⟨hW.1, t, ht, by simpa [split, ht] using hW.2⟩

theorem IRBehaviorG.reach {e : Nat → Val} (he : IRBehaviorG c fuel labels G e) (k : Nat) :
    IRReachG c fuel labels G (e k) := by
  induction k with
  | zero => exact .init he.1.1 he.1.2
  | succ k ih =>
    rcases he.2 k with ⟨l, hl, hst, hg⟩ | heq
    · exact .step ih hl hst hg
    · rw [heq]; exact ih

/-- The bound model, with the model's handler from the handle `t₀`. -/
abbrev irSpec (L : Layout) (c : Ctx) (fuel : Nat) (labels : List Label) (t₀ : Val) :
    Spec (Val × Val) Err :=
  (EModel.ofIR L c fuel labels).toSpec (hd (L.den c fuel)) (· = t₀)

/-- **The bound model within a guard**: the guard read on the IR state a world stands for. An
action has no step the guard excludes. -/
def irSpecG (L : Layout) (c : Ctx) (fuel : Nat) (labels : List Label) (t₀ : Val) (G : Guard) :
    Spec (Val × Val) Err :=
  (irSpec L c fuel labels t₀).guard (fun w => G.init (join L.cf w) = true)
    fun w w' => G.step (join L.cf w) (join L.cf w') = true

/-- The unguarded bound model has the behaviours of the bound model. -/
theorem irSpecG_top (b : Behavior (Val × Val)) :
    (irSpecG L c fuel labels t₀ .top).IsBehavior b ↔ (irSpec L c fuel labels t₀).IsBehavior b :=
  Spec.guard_trivial _ (fun _ => rfl) (fun _ _ => rfl) b

/-- **Every IR behaviour within the guard is a behaviour of the guarded bound model**, state by
state. -/
theorem ofIR_behaviour_of_irG (E : Emitted L c fuel labels t₀) {e : Nat → Val}
    (he : IRBehaviorG c fuel labels G e) :
    (irSpecG L c fuel labels t₀ G).IsBehavior fun k => split L.cf (e k) := by
  have hjoin : ∀ k, join L.cf (split L.cf (e k)) = e k := fun k =>
    let ⟨_, ht⟩ := E.carrier_reach (he.reach k); join_split ht
  refine ⟨⟨⟨⟨e 0, he.1.1, rfl⟩, by simp [split, E.init _ he.1.1]⟩, ?_⟩, fun k => ?_⟩
  · show G.init (join L.cf (split L.cf (e 0))) = true
    rw [hjoin]; exact he.1.2
  rcases he.2 k with ⟨l, hl, hst, hg⟩ | heq
  · obtain ⟨t, ht⟩ := E.carrier_reach (he.reach k)
    refine Or.inl ((Spec.guard_next _ _ _ _ _).2 ⟨(EModel.toSpec_next _ _ _ _ _).2
      ⟨l, hl, (ofIR_step_of_ir E.prog E.pair labels (E.labels _ hl) ht hst).1⟩, ?_⟩)
    show G.step (join L.cf (split L.cf (e k))) (join L.cf (split L.cf (e (k + 1)))) = true
    rw [hjoin, hjoin]; exact hg
  · exact Or.inr (congrArg (split L.cf) heq)

/-- **Every behaviour of the guarded bound model is an IR behaviour within the guard**, state
by state, where the IR model has no failing run at a state it reaches within the guard. -/
theorem ir_of_ofIR_behaviourG (E : Emitted L c fuel labels t₀) (S : SafeG c fuel labels G)
    {b : Behavior (Val × Val)} (hb : (irSpecG L c fuel labels t₀ G).IsBehavior b) :
    ∃ e, IRBehaviorG c fuel labels G e ∧ b = fun k => split L.cf (e k) := by
  obtain ⟨⟨⟨⟨s₀, hi₀, hd₀⟩, ht₀⟩, hg₀⟩, hnext⟩ := hb
  have hcar₀ := E.init _ hi₀
  have h0 : b 0 = split L.cf s₀ := by
    rw [split_fst hcar₀]
    exact Prod.ext hd₀ ht₀
  have hr₀ : IRReachG c fuel labels G s₀ := .init hi₀ (by rw [← join_split hcar₀, ← h0]; exact hg₀)
  have hstep : ∀ k s, IRReachG c fuel labels G s → b k = split L.cf s →
      ∃ s', IRReachG c fuel labels G s' ∧ b (k + 1) = split L.cf s' ∧
        ((∃ l ∈ labels, IRStep c fuel l s s' ∧ G.step s s' = true) ∨ s' = s) := by
    intro k s hr hk
    rcases hnext k with hn | heq
    · obtain ⟨hn, hg⟩ := (Spec.guard_next _ _ _ _ _).1 hn
      obtain ⟨l, hl, hst⟩ := (EModel.toSpec_next _ _ _ _ _).1 hn
      obtain ⟨t, ht⟩ := E.carrier_reach hr
      rw [hk] at hst
      obtain ⟨s', hst', he, t', ht'⟩ := ir_of_ofIR_step E.prog E.pair ht (S s hr l hl) hst
      have hg' : G.step s s' = true := by
        rw [← join_split ht, ← join_split ht', ← hk, ← he]; exact hg
      exact ⟨s', .step hr hl hst' hg', he, Or.inl ⟨l, hl, hst', hg'⟩⟩
    · exact ⟨s, hr, heq.trans hk, Or.inr rfl⟩
  have hall : ∀ k, ∃ s, IRReachG c fuel labels G s ∧ b k = split L.cf s := by
    intro k
    induction k with
    | zero => exact ⟨s₀, hr₀, h0⟩
    | succ k ih =>
      obtain ⟨s, hr, hk⟩ := ih
      obtain ⟨s', hr', hk', -⟩ := hstep k s hr hk
      exact ⟨s', hr', hk'⟩
  have hjoin : ∀ k s, IRReachG c fuel labels G s → b k = split L.cf s → join L.cf (b k) = s := by
    intro k s hr hk
    obtain ⟨t, ht⟩ := E.carrier_reach hr
    rw [hk, join_split ht]
  refine ⟨fun k => join L.cf (b k), ⟨?_, fun k => ?_⟩, funext fun k => ?_⟩
  · show IRInit c fuel (join L.cf (b 0)) ∧ G.init (join L.cf (b 0)) = true
    exact ⟨by rw [hjoin 0 s₀ hr₀ h0]; exact hi₀, hg₀⟩
  · obtain ⟨s, hr, hk⟩ := hall k
    obtain ⟨s', hr', hk', hcase⟩ := hstep k s hr hk
    show (∃ l ∈ labels, IRStep c fuel l (join L.cf (b k)) (join L.cf (b (k + 1))) ∧
        G.step (join L.cf (b k)) (join L.cf (b (k + 1))) = true) ∨
      join L.cf (b (k + 1)) = join L.cf (b k)
    rw [hjoin k s hr hk, hjoin (k + 1) s' hr' hk']
    exact hcase
  · obtain ⟨s, hr, hk⟩ := hall k
    show b k = split L.cf (join L.cf (b k))
    rw [hjoin k s hr hk]
    exact hk

/-- **The behaviours of the guarded bound model are the IR's behaviours within the guard**,
read state by state as worlds: the data state with the placeholder, and the carrier. -/
theorem ofIR_behaviourG_iff (E : Emitted L c fuel labels t₀) (S : SafeG c fuel labels G)
    (b : Behavior (Val × Val)) :
    (irSpecG L c fuel labels t₀ G).IsBehavior b ↔
      ∃ e, IRBehaviorG c fuel labels G e ∧ b = fun k => split L.cf (e k) :=
  ⟨ir_of_ofIR_behaviourG E S, fun ⟨_, he, hb⟩ => hb ▸ ofIR_behaviour_of_irG E he⟩

/-- **Every behaviour of the bound model is an IR behaviour**, state by state, where the IR
model has no failing run. -/
theorem ir_of_ofIR_behaviour (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels)
    {b : Behavior (Val × Val)} (hb : (irSpec L c fuel labels t₀).IsBehavior b) :
    ∃ e, IRBehavior c fuel labels e ∧ b = fun k => split L.cf (e k) :=
  ir_of_ofIR_behaviourG E S ((irSpecG_top b).2 hb)

/-- **The behaviours of the bound model are the IR's behaviours**: `ofIR_behaviourG_iff` at
the guard that keeps everything. -/
theorem ofIR_behaviour_iff (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels)
    (b : Behavior (Val × Val)) :
    (irSpec L c fuel labels t₀).IsBehavior b ↔
      ∃ e, IRBehavior c fuel labels e ∧ b = fun k => split L.cf (e k) :=
  (irSpecG_top b).symm.trans (ofIR_behaviourG_iff E S b)

/-- **The bound model cannot fail where the IR cannot**: at a state reached within the guard,
guarded or not (`Spec.guard_errFree`). -/
theorem ofIR_errFree (E : Emitted L c fuel labels t₀) (S : SafeG c fuel labels G) {s : Val}
    (hr : IRReachG c fuel labels G s) : (irSpec L c fuel labels t₀).ErrFree (split L.cf s) := by
  obtain ⟨t, ht⟩ := E.carrier_reach hr
  intro a ha herr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  exact S s hr l hl (ir_errs_of_ofIR E.prog E.pair ht herr)

/-! ## The shape the certificates use -/

/-- **`IRBehavior` for the single action `next` is `Init ∧ □[Next]` with steps that change the
state.** The right side was, with `fuel := maxDepth`, the body of `formal/Cert`'s
`World.RunBehavior` (`World.RunInit`, `World.RunNext`) for a world whose context is `c`, by
reading the two definitions: `Discipline` does not import `Cert`. That definition was deleted
with the checker of spock's certificates (F0018 M12). A step that leaves the state is a stutter. -/
theorem irBehavior_next_iff (e : Nat → Val) :
    IRBehavior c fuel [(c.prog.model.next, [])] e ↔
      (actionProg c fuel c.prog.model.init []).Run default (.ok () (e 0)) ∧
        ∀ t, (e (t + 1) ≠ e t ∧
            (actionProg c fuel c.prog.model.next [e t]).Run default (.ok () (e (t + 1)))) ∨
          e t = e (t + 1) := by
  rw [irBehavior_iff]
  refine and_congr Iff.rfl (forall_congr' fun t => ?_)
  constructor
  · rintro (⟨l, hl, hst⟩ | heq)
    · cases List.mem_singleton.1 hl
      exact (Classical.em (e (t + 1) = e t)).elim (fun h => Or.inr h.symm) fun h => Or.inl ⟨h, hst⟩
    · exact Or.inr heq.symm
  · rintro (⟨-, hst⟩ | heq)
    · exact Or.inl ⟨_, List.mem_singleton.2 rfl, hst⟩
    · exact Or.inr heq.symm

end Discipline
