import Discipline.BridgeMutants
import Discipline.BridgeConstraint
import Discipline.BridgeSubst
import Discipline.TokenRingSlot

/-!
# The bridge, on the token ring

The hypotheses of `Discipline.BridgeStep`, decided on the IR the emitter prints for the token
ring (`Discipline.TokenRing`, the snapshot of `examples/token-ring-bag`), with the behaviours and
the mutants of `handle` at that instance. Every check is by kernel evaluation of the Boolean
checkers of `Discipline.BridgeCheck`, at the engine's depth bound (`fuel = maxDepth`). The
driver theorems on the ring are in `Discipline.BridgeTokenRingSlot`.

Two label sets. `nextLabels` is the single action `next`, the model as the engine and the
certificates read it: prefer the statements over it. `ringLabels` is `pass(0)`, `pass(1)`,
`pass(2)` and `deliver`, the actions a harness logs; the argument domain of `pass` is listed
by hand, and nothing here proves that these labels' steps are the steps of `next`.

* `ring_emitted`, `ring_safe`; `next_emitted`, `next_safe`: the two hypotheses.
* `ring_behaviours`, `next_behaviours`: the behaviours of the model with effects are the IR's.
  `next_behaviours_cert`: the same as `Init ∧ □[Next]` with steps that change the state
  (`irBehavior_next_iff`).
* `ring_unconstrained`, `next_behavioursC`: the ring has no constraints, and the bridge within
  the constraints (`Discipline.BridgeConstraint`) is `next_behaviours` there.
* `ring_behaviour`: there is one, and it takes two steps that change the state.
* `next_fair_subst_self`: `ir_fair_subst` with the IR's own handler as the driver, where
  `Reflects` holds (`reflects_self`); `next_fair_behaviour`: a fair behaviour that steps at
  every index exists. `SlotFair.lean` gives `Reflects` for a driver other than the IR's
  handler (the one-slot network, `slot_fair_subst`) and a fair behaviour of it that delivers
  infinitely often (`slotCycle_fair`).
* `handle2_refuted`, `handleSpurious_refuted`: the two clauses of `IRConservative` each refute
  a wrong binding on `deliver`. `ring_unrefuted`: the three they do not.
-/

namespace Discipline.TokenRingBag

open SpockIR Discipline Composed
open Composed.Prog (inWorld handle)
open Composed.Source (trans worldH)
open Composed.Examples.ConservativeMutants (handle2 handleJunk handleShape)
open TypedTLA (Behavior WeakFair StrongFair)

/-! ## The hypotheses on the IR model -/

/-- The labels of the ring: `pass` at each node, and `deliver`. -/
def ringLabels : List Label := [(pass, [.int 0]), (pass, [.int 1]), (pass, [.int 2]), (deliver, [])]

set_option maxRecDepth 100000 in
theorem ring_emitted_check : emittedB L c fuel ringLabels t₀ = true := by decide +kernel

theorem ring_invariant_check : invariantB c fuel ringLabels (upTo c fuel K) = true := by
  decide +kernel

/-- The token ring is a model the bridge covers: every label passes the discipline checker,
and every initial state carries the handle `t₀`. -/
theorem ring_emitted : Emitted L c fuel ringLabels t₀ := emitted_of_check rfl ring_emitted_check

/-- No action of the ring fails from a state it reaches. -/
theorem ring_safe : Safe c fuel ringLabels := safe_of_check ring_invariant_check

/-! ## The behaviours -/

/-- **The behaviours of the token ring's model with effects, bound to the IR's handler, are
the behaviours of the IR.** -/
theorem ring_behaviours (b : Behavior (Val × Val)) :
    (irSpec L c fuel ringLabels t₀).IsBehavior b ↔
      ∃ e, IRBehavior c fuel ringLabels e ∧ b = fun k => split L.cf (e k) :=
  ofIR_behaviour_iff ring_emitted ring_safe b

theorem ring_init : IRInit c fuel s₀ := by
  have h : ((succs c fuel init []).any fun y => valEq y s₀) = true := by decide +kernel
  obtain ⟨y, hy, he⟩ := List.any_eq_true.1 h
  have hy' : s₀ ∈ succs c fuel init [] := valEq_sound he ▸ hy
  have h := run_of_mem_succs hy'
  rw [← init_is] at h
  exact h

theorem ring_pass : IRStep c fuel (pass, [.int 0]) s₀ s₁ := run_of_mem_succs s₁_mem

theorem ring_deliver : IRStep c fuel (deliver, []) s₁ s₂ := run_of_mem_succs s₂_mem

theorem ring_moves : (valEq s₀ s₁ || valEq s₁ s₂) = false := by decide +kernel

/-- **The equation is not between empty sets**: the IR has a behaviour that passes the token
and delivers it, and its world is a behaviour of the model with effects. -/
theorem ring_behaviour : ∃ e, IRBehavior c fuel ringLabels e ∧ e 0 = s₀ ∧ e 1 = s₁ ∧ e 2 = s₂ ∧
    (irSpec L c fuel ringLabels t₀).IsBehavior fun k => split L.cf (e k) := by
  let e : Nat → Val := fun k => match k with
    | 0 => s₀
    | 1 => s₁
    | _ => s₂
  have he : IRBehavior c fuel ringLabels e := by
    refine irBehavior_iff.2 ⟨ring_init, fun k => ?_⟩
    match k with
    | 0 => exact Or.inl ⟨_, List.mem_cons_self, ring_pass⟩
    | 1 => exact Or.inl ⟨_, by simp [ringLabels], ring_deliver⟩
    | _ + 2 => exact Or.inr rfl
  exact ⟨e, he, rfl, rfl, rfl, (ring_behaviours _).2 ⟨e, he, rfl⟩⟩

/-! ## `next` -/

/-- The single label `next`: the model as the engine and the certificates read it, one action
that binds every node. -/
def nextLabels : List Label := [(L.prog.model.next, [])]

theorem next_emitted_check : emittedB L c fuel nextLabels t₀ = true := by decide +kernel

theorem next_invariant_check : invariantB c fuel nextLabels (upTo c fuel K) = true := by
  decide +kernel

/-- `next` is a label the bridge covers. -/
theorem next_emitted : Emitted L c fuel nextLabels t₀ := emitted_of_check rfl next_emitted_check

/-- `next` has no failing run from a state the model reaches. -/
theorem next_safe : Safe c fuel nextLabels := safe_of_check next_invariant_check

/-- **The same equation for `next`**: the translator accepts the whole `next` action, and the
behaviours of its model with effects are the IR's `Init ∧ □[Next]`. -/
theorem next_behaviours (b : Behavior (Val × Val)) :
    (irSpec L c fuel nextLabels t₀).IsBehavior b ↔
      ∃ e, IRBehavior c fuel nextLabels e ∧ b = fun k => split L.cf (e k) :=
  ofIR_behaviour_checked rfl next_emitted_check next_invariant_check b

/-- The token ring has no constraints. -/
theorem ring_unconstrained :
    c.prog.model.constraints = [] ∧ c.prog.model.stepConstraints = [] := by decide +kernel

/-- **On the token ring the bridge within the constraints is the unconstrained bridge**: the
guard of its constraints keeps everything (`conGuard_top`), so the statement over `irSpecC` and
`IRBehaviorC` is `next_behaviours`. -/
theorem next_behavioursC (b : Behavior (Val × Val)) :
    (irSpecC L c fuel nextLabels t₀).IsBehavior b ↔
      ∃ e, IRBehaviorC c fuel nextLabels e ∧ b = fun k => split L.cf (e k) := by
  rw [irSpecC_isBehavior_iff ring_unconstrained.1 ring_unconstrained.2,
    irBehaviorC_eq ring_unconstrained.1 ring_unconstrained.2]
  exact next_behaviours b

/-- **The behaviours of `next` in the shape the certificates use** (`irBehavior_next_iff`), at
the engine's depth bound `maxDepth`: `Init ∧ □[Next]` over runs of `actionProg`, a step
changing the state. -/
theorem next_behaviours_cert (b : Behavior (Val × Val)) :
    (irSpec L c maxDepth nextLabels t₀).IsBehavior b ↔
      ∃ e : Nat → Val, ((actionProg c maxDepth c.prog.model.init []).Run default (.ok () (e 0)) ∧
          ∀ t, (e (t + 1) ≠ e t ∧
              (actionProg c maxDepth c.prog.model.next [e t]).Run default (.ok () (e (t + 1)))) ∨
            e t = e (t + 1)) ∧ b = fun k => split L.cf (e k) :=
  (next_behaviours b).trans (exists_congr fun e => and_congr_left fun _ => irBehavior_next_iff e)

/-! ## Fairness -/

/-- **Fairness, with `Reflects` met**: `ir_fair_subst` at `next`, with the IR's own handler as
the driver and `Eq` as the relation. Every fair behaviour of the model with effects is matched
by a behaviour of the IR model with the same fairness on `next`'s own steps. -/
theorem next_fair_subst_self {V : Type} {v : Val × Val → V} {wf sf : Label → Prop}
    (hl : ∀ l, wf l ∨ sf l → l ∈ nextLabels) {b₁ : Behavior (Val × Val)}
    (hb : (EModel.ofIR L c fuel nextLabels).Fair (hd (L.den c fuel)) (· = t₀) v wf sf b₁) :
    ∃ e, IRBehavior c fuel nextLabels e ∧
      (∀ l, wf l → WeakFair (Lentil.angle (fun s => v (split L.cf s)) (IRStep c fuel l)) e) ∧
      (∀ l, sf l → StrongFair (Lentil.angle (fun s => v (split L.cf s)) (IRStep c fuel l)) e) ∧
      ∀ k, (b₁ k).1 = plugL L.cf (e k) P ∧ ∃ t, carrierL L.cf (e k) = some t ∧ (b₁ k).2 = t :=
  ir_fair_subst next_emitted next_safe (R := Eq)
    (fun _ _ _ _ _ s₁' hR ho => ⟨s₁', hR ▸ ho, rfl⟩) (fun _ h => h) hl
    (fun _ _ hW => congrArg v (Prod.ext hW.1 hW.2)) (fun l _ => reflects_self v l) hb
    (Inv := fun _ => True) fun _ => trivial

/-- The first successor of `next`. -/
def after (s : Val) : Val := (succs c fuel L.prog.model.next [s]).headD s

/-- The run that takes the first successor of `next` at every step. -/
def run : Nat → Val
  | 0 => s₀
  | k + 1 => after (run k)

theorem moves_check : ((upTo c fuel K).all fun s =>
    match succs c fuel L.prog.model.next [s] with
    | y :: _ => !valEq y s
    | [] => false) = true := by decide +kernel

/-- From a state the model reaches, `after` is a step of the IR's `next` that changes the
state. -/
theorem after_step {s : Val} (hr : IRReach c fuel nextLabels s) :
    IRStep c fuel (L.prog.model.next, []) s (after s) ∧ after s ≠ s := by
  have hm := List.all_eq_true.1 moves_check _ (reach_of_check next_invariant_check hr)
  have ha : after s = (succs c fuel L.prog.model.next [s]).headD s := rfl
  split at hm
  · next y ys heq =>
    rw [heq] at ha
    have hy : after s = y := ha
    rw [hy]
    exact ⟨run_of_mem_succs (by rw [heq]; exact List.mem_cons_self),
      ne_of_valEq (by simpa using hm)⟩
  · cases hm

/-- Every step of `run` is a step of the IR's `next` that changes the state. -/
theorem run_step (k : Nat) : IRReach c fuel nextLabels (run k) ∧
    IRStep c fuel (L.prog.model.next, []) (run k) (run (k + 1)) ∧ run (k + 1) ≠ run k := by
  have hr : IRReach c fuel nextLabels (run k) := by
    induction k with
    | zero => exact .init ring_init rfl
    | succ k ih => exact .step ih List.mem_cons_self (after_step ih).1 rfl
  exact ⟨hr, after_step hr⟩

/-- **A fair behaviour exists**: the hypothesis of `next_fair_subst_self` is met by a behaviour
of the model with effects that is weakly fair for `next` on the whole world and takes a step
that changes the state at every index. -/
theorem next_fair_behaviour : ∃ b : Behavior (Val × Val),
    (EModel.ofIR L c fuel nextLabels).Fair (hd (L.den c fuel)) (· = t₀) id (· ∈ nextLabels)
      (fun _ => False) b ∧ ∀ k, b (k + 1) ≠ b k := by
  have he : IRBehavior c fuel nextLabels run :=
    irBehavior_iff.2 ⟨ring_init, fun k => Or.inl ⟨_, List.mem_cons_self, (run_step k).2.1⟩⟩
  have hne : ∀ k, split L.cf (run (k + 1)) ≠ split L.cf (run k) := fun k h => by
    obtain ⟨t, ht⟩ := next_emitted.carrier_reach (run_step k).1
    obtain ⟨t', ht'⟩ := next_emitted.carrier_reach (run_step (k + 1)).1
    exact (run_step k).2.2 (split_inj ht' ht h)
  refine ⟨fun k => split L.cf (run k), ⟨(next_behaviours _).2 ⟨run, he, rfl⟩, fun l hl => ?_,
    fun _ h => h.elim⟩, hne⟩
  cases List.mem_singleton.1 hl
  refine Or.inr fun k => ⟨k, Nat.le_refl _, ⟨?_, hne k⟩, hne k⟩
  obtain ⟨t, ht⟩ := next_emitted.carrier_reach (run_step k).1
  exact (ofIR_step_of_ir rfl next_emitted.pair nextLabels (next_emitted.labels _ List.mem_cons_self)
    ht (run_step k).2.1).1

/-! ## The mutant -/

/-- `deliver`. -/
def deliverLabel : Label := (deliver, [])

theorem deliver_label : labelB L deliverLabel = true := by decide +kernel

/-- The IR's `deliver` has no failing run from `s₁`. -/
theorem deliver_safe : ¬ IRErrs c fuel deliverLabel s₁ :=
  fun ⟨e, s', he⟩ => hIR_of_runAction deliver_runs e s' he

/-- `deliver` from `s₁`, bound by the mutant `handle2`, which answers an operation with the
handler's result but keeps the state of a second run of it. -/
def mutant : Act (Unit × Val) Err Val :=
  handle2 (worldH Unit (hd (L.den c fuel)))
    (inWorld Val (trans (Td.term.toTm (L.den c fuel)) fun _ => frame0 L deliver s₁ []))

/-- Are all the outcomes failures? -/
def onlyErrs (os : List (Option (Out (Unit × Val) Err Val))) : Bool :=
  os.all fun o => match o with
    | some (.err _ _) => true
    | _ => false

/-- Under the mutant, `deliver` from `s₁` has no good run: the second `recv` finds the bag
empty. -/
theorem mutant_no_good : onlyErrs (Act.eval 0 mutant ((), t₁)) = true := by decide +kernel

/-- **`handle2` is refuted on an action the emitter prints.** The IR's `deliver` has the
successor `s₂` from `s₁`; under `handle2` the translated term has no good run. So
`IRConservative` separates bindings: `Prog.handle` has it (`irConservative_handle`), this one
does not. `pass` would not separate them: the bag's flight is a set, and a second `send` of
the same message leaves it as it was. -/
theorem handle2_refuted :
    ¬ IRConservative L c fuel (handle2 (worldH Unit (hd (L.den c fuel)))) := by
  intro h
  obtain ⟨d, t', hr, -⟩ := ((h deliverLabel Td s₁ t₁ translateD_ok deliver_label
    carrier_s₁).1 deliver_safe s₂).1 ring_deliver
  have hall := mutant_no_good
  simp only [onlyErrs, List.all_eq_true] at hall
  have hnone : none ∉ Act.eval 0 mutant ((), t₁) := fun hm => by simpa using hall _ hm
  have hm := (Act.eval_exact hnone _).2 hr
  simpa using hall _ hm

/-- **`handleSpurious` is refuted on an action the emitter prints**, by the failures clause:
it has a failing run of `deliver` from `s₁`, where the IR's `deliver` has none. The outcomes
clause alone does not refute it (`handleSpurious_outcomes`). -/
theorem handleSpurious_refuted (e₀ : Err) :
    ¬ IRConservative L c fuel (handleSpurious e₀ (worldH Unit (hd (L.den c fuel)))) :=
  handleSpurious_refuted_at e₀ translateD_ok deliver_label carrier_s₁ deliver_safe

/-- **The mutants the statement does not refute, on the ring**: `handleA2` (a workload step
run twice), `handleJunk` (the handler's state overwritten on failure) and `handleShape` (wrong
on a loop) all meet `IRConservative` on the token ring, as on every IR model. The reasons are
in `Discipline.BridgeConservative`. -/
theorem ring_unrefuted (g : Unit × Val → Unit × Val) :
    IRConservative L c fuel (handleA2 (worldH Unit (hd (L.den c fuel)))) ∧
      IRConservative L c fuel (handleJunk g (worldH Unit (hd (L.den c fuel)))) ∧
      IRConservative L c fuel (handleShape (worldH Unit (hd (L.den c fuel)))) :=
  ⟨handleA2_irConservative rfl ring_emitted.pair, handleJunk_irConservative rfl ring_emitted.pair g,
    handleShape_irConservative rfl ring_emitted.pair⟩

end Discipline.TokenRingBag
