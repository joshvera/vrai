import Discipline.BridgeStep
import Discipline.BridgeShape
import Composed.EffectFrontier

/-!
# The driver theorems, for a model that comes from IR

The driver theorems of `formal/Composed` (`Prog.driver_commit`, `Prog.acheck_attempts`,
`Prog.safeF_iff_never_rejected`) are about a labelled family of programs and a model handler.
Here the family is `EModel.ofIR`'s (`irActs`) and the handler is the IR model's (`irH`), and
each conclusion that names a run of the model is read as a run of the IR action
(`SpockIR.actionProg`) through `Discipline.BridgeStep`.

What is asked of the IR model is `Emitted` and `Safe`, both decided by
`Discipline.BridgeCheck`, or less. What is asked of the driver is what the theorems of
`formal/Composed` ask: it simulates the model's handler on good outcomes (`HSim`), and for the
theorems over attempts its failed operations leave it related (`FSim`).

* `ir_driver_commit` (`Prog.driver_commit`): a total driver without loops that simulates the
  IR's handler, running an action of an IR model from a state with a carrier where the IR
  action cannot fail: from every prefix its run goes on to an end, and a good end is a
  successor of the IR action with a related handle. The commit rule is not a hypothesis: the
  discipline checker decided it (`committed_irAct`).
* `ir_attempts_path` (`Prog.attempts_sim`, read on the IR): for every execution of a harness
  over such a driver that ends in a state, the lines it wrote are a path of the IR model, action
  by action and observation by observation, to a state related to the driver's.
* `ir_attempts_answered` (`Prog.acheck_attempts` with `Prog.acheck_answers_id`): the validator
  over the IR-derived model answers on the log of every execution, with any fuel, does not
  reject it, and allows an end that stands where the driver does. No hypothesis on the model.
* `ir_safeF_iff_never_rejected` (`Prog.safeF_iff_never_rejected_id`): for the IR-derived model,
  the model explains every log of the driver from a frontier exactly if the validator answers
  on every log and rejects none. No hypothesis on the model: every IR model is searchable
  (`searchable_ofIR`).

The last two do not name a run of the IR: they are about the model the translator builds, for
any `c`. `Discipline.BridgeValidator` reads the validator's answers on the IR
(`ir_acheck_sound`, `ir_never_rejected_path`).

`IRLine` drops a line's operations: the IR denotation has no log, since the operations are
already lowered to `bind`s. The operations are compared on the term (`Source.SEval`'s log,
`step_seval`).
-/

set_option linter.unusedSectionVars false

namespace Discipline

open SpockIR
open Composed
open Composed.Prog
open Composed.Source (worldH)

variable {L : Layout} {c : Ctx} {fuel : Nat} {labels : List Label} {t₀ : Val}
variable {W : Type} [DecidableEq W] {Ob : Type} [DecidableEq Ob] {A : Type} [DecidableEq A]

/-- The actions of an IR model in the world of a handler state `τ`. -/
abbrev irActs (L : Layout) (c : Ctx) (fuel : Nat) (τ : Type) :
    Label → Prog OpE (Val × τ) Err Unit :=
  fun l => inWorld τ (irAct L (L.den c fuel) l)

/-- The IR model's handler in the world. -/
abbrev irH (L : Layout) (c : Ctx) (fuel : Nat) : Handler OpE (Val × Val) Err :=
  worldH Val (hd (L.den c fuel))

/-! ## Commit -/

/-- **Commit, for a driver of an IR model.** -/
theorem ir_driver_commit (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel)) {l : Label}
    {s t₀ : Val} (hs : carrier L.cf s = some t₀) (hsafe : ¬ IRErrs c fuel l s) {τ₁ : Type}
    {R : τ₁ → Val → Prop} {h₁ : Handler OpE τ₁ Err} (hh : HSim R h₁ (hd (L.den c fuel)))
    (htot : Total h₁) (hnl : ∀ β (cmd : OpE β), (h₁ β cmd).NoLoop) {t₁ : τ₁} (hR : R t₁ t₀)
    {tr : List (Event OpE)} {w₁ : Val × τ₁} {y₁ : Prog OpE (Val × τ₁) Err Unit}
    (hpre : PrefixL (worldH Val h₁) (irActs L c fuel τ₁ l) (plug L.cf s P, t₁) tr w₁ y₁) :
    ∃ tr' o₁, RunL (worldH Val h₁) y₁ w₁ tr' o₁ ∧
      RunL (worldH Val h₁) (irActs L c fuel τ₁ l) (plug L.cf s P, t₁) (tr ++ tr') o₁ ∧
      ∀ w₁', o₁ = .ok () w₁' → ∃ s' t', IRStep c fuel l s s' ∧ carrier L.cf s' = some t' ∧
        w₁'.1 = plug L.cf s' P ∧ R w₁'.2 t' := by
  have hhalt : (handle (worldH Val h₁) (irActs L c fuel τ₁ l)).Halts (plug L.cf s P, t₁) :=
    Act.NoLoop.halts (noLoop_handle (fun β cmd => Act.noLoop_zoom _ _ (hnl β cmd)) _
      (noLoop_lift _ _ (noLoop_irAct L _ l))) _
  obtain ⟨tr', o₁, hy, hx, hgood⟩ := driver_commit (hsim_world hh) (total_at _ htot)
    (psim_world R (irAct L (L.den c fuel) l)) (committed_lift _ _ (committed_irAct L _ l))
    (show World R (plug L.cf s P, t₁) (split L.cf s) from ⟨rfl, by simpa [split, hs] using hR⟩)
    hhalt hpre
  refine ⟨tr', o₁, hy, hx, fun w₁' ho => ?_⟩
  subst ho
  obtain ⟨o₂, ho₂, he, hW⟩ := hgood trivial
  cases o₂ with
  | err _ _ => cases he
  | ok u w₂' =>
    obtain ⟨s', hst, rfl, t', hc'⟩ := ir_of_ofIR_step (labels := []) hc hp hs hsafe
      ((toTransition_handle _ _ _ _).2 ⟨u, _, ho₂⟩)
    have hW' : World R w₁' (split L.cf s') := hW
    exact ⟨s', t', hst, hc', hW'.1, by simpa [split, hc'] using hW'.2⟩

/-! ## Lines of the IR -/

/-- A line, read on the IR: a step of the line's action to a state whose data state the line's
observation agrees with. -/
def IRLine (L : Layout) (c : Ctx) (fuel : Nat) (view : Val → Ob) (s : Val)
    (ln : Line Label W Ob) (s' : Val) : Prop :=
  IRStep c fuel ln.lab s s' ∧ ln.accepts (fun s => view (plug L.cf s P)) s' = true

/-- **Lines the bound model accepts are a path of the IR model.** -/
theorem ir_lines (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels) (M : Matcher OpE W)
    (view : Val → Ob) {v v' : Val × Val} {lines : List (Line Label W Ob)}
    (hst : Steps (WStep (irH L c fuel) M (irActs L c fuel Val) (fun v => view v.1)) v lines v') :
    ∀ s, IRReach c fuel labels s → v = split L.cf s → (∀ ln ∈ lines, ln.lab ∈ labels) →
      ∃ s', Steps (IRLine L c fuel view) s lines s' ∧ v' = split L.cf s' ∧
        IRReach c fuel labels s' := by
  induction hst with
  | refl v => intro s hr hv _; exact ⟨s, .refl _, hv, hr⟩
  | @step v u v' ln lns h₁ _ ih =>
    intro s hr hv hlab
    subst hv
    obtain ⟨tr, a, -, hrun, hacc⟩ := h₁
    have hl := hlab ln List.mem_cons_self
    obtain ⟨t, ht⟩ := E.carrier_reach hr
    obtain ⟨s₁, hst₁, rfl, -⟩ := ir_of_ofIR_step (labels := labels) E.prog E.pair ht
      (S s hr _ hl) ((toTransition_handle _ _ _ _).2 ⟨a, tr, hrun⟩)
    obtain ⟨s', hs', hv', hr'⟩ := ih s₁ (.step hr hl hst₁) rfl
      fun ln' h => hlab ln' (List.mem_cons_of_mem _ h)
    exact ⟨s', .step ⟨hst₁, hacc⟩ hs', hv', hr'⟩

section Attempts

variable {τ₁ : Type} {R : τ₁ → Val → Prop} {h₁ : Handler OpE τ₁ Err}
  (hh : HSim R h₁ (hd (L.den c fuel))) {keep : Err → Bool} (hf : FSim keep R Eq h₁)
  (M : Matcher OpE W) (N : Prog.OpName OpE A) (view : Val → Ob)
  {atts : List (Attempt Label W Ob A)}

include hh hf

/-- **The driver theorem over attempts, read on the IR.** A harness runs the actions of an IR
model over a driver that simulates the IR's handler and whose failed operations leave it
related; it goes on after failed attempts and puts the workload's state back. For every
execution that ends in a state, the lines of its log are a path of the IR model from the state
it started in, and the driver ends in the data state of the path's end, with a related
handle. -/
theorem ir_attempts_path (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels) {s₀ t : Val}
    (hr₀ : IRReach c fuel labels s₀) (hcar : carrier L.cf s₀ = some t) {t₁ : τ₁} (hR : R t₁ t)
    {w' : Val × τ₁}
    (hs : Steps (AttStep (Recover.world keep) (worldH Val h₁) M N (irActs L c fuel τ₁)
      (fun w => view w.1)) (.live (plug L.cf s₀ P, t₁)) atts (.live w'))
    (hlab : ∀ ln ∈ linesOf atts, ln.lab ∈ labels) :
    ∃ s' t', Steps (IRLine L c fuel view) s₀ (linesOf atts) s' ∧ carrier L.cf s' = some t' ∧
      w'.1 = plug L.cf s' P ∧ R w'.2 t' := by
  obtain ⟨v', hst, hW⟩ := hsteps_sim (hsim_world hh) M
    (fun l => psim_world R (irAct L (L.den c fuel) l)) (fun _ _ hR => congrArg view hR.1)
    (Pre.eq.gapSim_reach (skip_world_eq hf _)) (attempts_live hs) (split L.cf s₀)
    (show World R (plug L.cf s₀ P, t₁) (split L.cf s₀) from
      ⟨rfl, by simpa [split, hcar] using hR⟩)
  obtain ⟨s', hpath, rfl, hr'⟩ := ir_lines E S M view (hsteps_eq.1 hst) s₀ hr₀ rfl hlab
  obtain ⟨hd', t', ht', hR'⟩ := E.world_reach hr' hW
  exact ⟨s', t', hpath, ht', hd', hR'⟩

/-- **The validator answers on the log of every execution and does not reject it**, for the
model of an IR model, with any fuel; its answer allows an end that stands where the driver
does. Partial lines included. Nothing is asked of the IR model. -/
theorem ir_attempts_answered {w : Val × τ₁} {v : Val × Val} (hR : World R w v)
    {o₁ : AState (Val × τ₁)}
    (hs : Steps (AttStep (Recover.world keep) (worldH Val h₁) M N (irActs L c fuel τ₁)
      (fun w => view w.1)) (.live w) atts o₁) (n : Nat) :
    ∃ res, acheck Closer.id n (irH L c fuel) M N (irActs L c fuel Val) (fun v => view v.1) [v]
        (logOf atts) = some res ∧ res.isRejected = false ∧
      ∃ o₂, res.Has o₂ ∧ aGap (World R) o₁ o₂ := by
  obtain ⟨res, hres⟩ := acheck_answers_id (n := n) (M := M) (N := N)
    (view := fun v : Val × Val => view v.1) (searchable_ofIR L (L.den c fuel)) (logOf atts) [v]
  obtain ⟨o₂, hhas, hgap⟩ := acheck_attempts_world_eq hh M N _ view hf hR hs hres
  exact ⟨res, hres, Bool.eq_false_iff.2 fun hrej => AEnd.isRejected_iff.1 hrej o₂ hhas,
    o₂, hhas, hgap⟩

end Attempts

/-- **Never rejected, exactly, for the model of an IR model.** A driver (any handler, any
harness policy) is safe for a frontier of the IR-derived model exactly when the validator
answers on the log of every execution and rejects none. `Prog.safeF_iff` then gives the
relation that every attempt keeps. No hypothesis on the IR model. -/
theorem ir_safeF_iff_never_rejected {σ₁ : Type} {rc : Recover OpE σ₁ Err}
    {h₁ : Handler OpE σ₁ Err} {M : Matcher OpE W} {N : Prog.OpName OpE A}
    {acts₁ : Label → Prog OpE σ₁ Err Unit} {view₁ : σ₁ → Ob} {view : Val → Ob} {s₁ : σ₁}
    {front : List (Val × Val)} :
    SafeF (AttStep rc h₁ M N acts₁ view₁)
        (Explains Eq (irH L c fuel) M N (irActs L c fuel Val) fun v => view v.1) s₁ (· ∈ front) ↔
      ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
        ∀ n, ∃ res, acheck Closer.id n (irH L c fuel) M N (irActs L c fuel Val)
          (fun v => view v.1) front (logOf atts) = some res ∧ res.isRejected = false :=
  safeF_iff_never_rejected_id (searchable_ofIR L (L.den c fuel))

end Discipline
