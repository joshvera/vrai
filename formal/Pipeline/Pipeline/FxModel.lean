import Pipeline.FxLink
import Pipeline.Refine
import Pipeline.Live
import Pipeline.Temp

/-!
# Models with effects, their handler-substituted model, and what a verdict transfers to

An `FxModel` is a workload (`init`, `next` and fairness actions as `FAct`s, invariants over
the workload's state) and a handler (`ops`). It has two readings.

* `F.subst : Model`, **the handler-substituted model**: an ordinary Typed TLA model whose
  state is the pair of the workload's state and the handler's. The checkers of this package
  run on it, and a verdict is `Safe F.subst` or `ClosedRefines F.subst A f`.
* `F.emodel : EModel FxOp Val Unit FxLab`, the model with effects of `formal/Composed`: the
  workload alone. `F.Behavior h t₀ b` are its behaviours with the interface bound to any
  handler `h` over any state type, from the handler state `t₀`.

Proved here, for every `FxModel` that passes the syntactic check `F.wfB`:

* `step_next_iff`, `init_iff`, `behavior_iff`, `subst_behavior_split` (**conservativity**):
  the behaviours of `F.subst` are exactly the behaviours of `F.emodel` under the model's own
  handler `hdOf F.ops`, world for pair.
* `behavior_subst` (**substitution**, an instance of `Composed.EModel.step_sim`): a behaviour
  under a handler `h` that the model's handler simulates on good outcomes
  (`Prog.HSim R h (hdOf F.cfg F.ops)`) has a behaviour under the model's handler with the same
  workload states.
* `safe_subst`: so `Safe F.subst` gives every invariant of the workload on every behaviour
  under every such `h`; `errFree_subst`: and no failing step, if `h` fails only where the
  model's handler does (`Prog.ESimW`).
* `refines_subst`: `ClosedRefines F.subst A (fxMap f)` gives, on every behaviour under every
  such `h` and for every `n`, a fair behaviour of `A` whose first `n` states are the images
  of the workload's states. `refines_subst_fair`: the whole image is a fair behaviour of `A`
  when the matched behaviour of the model is fair.

* `step_fair_iff`, `fair_iff`, `fairOn_iff` (**fairness**, needs `F.fwfB` too): the label
  `fair i` of `F.emodel` is the `i`-th fairness action, and `WF`/`SF` of it under the model's
  handler is the `i`-th fairness condition of `F.subst`.

That the matched behaviour is fair when the driver serves the fairness actions is
`Pipeline/FxLive.lean` (`FxModel.served_subst`, `FxRefines.transfers_fair`,
`FxProps.transfers`). Not proved: deadlock freedom under another handler, which needs
coverage, not simulation.
-/

namespace Pipeline

open TypedTLA Composed

variable {cf : Cfg}

/-- A model with effects: a workload over an interface, and the model's handler. -/
structure FxModel where
  ops : Ops
  assumes : List Expr := []
  init : FAct
  next : FAct
  /-- Invariants of the workload's state, over `self`. -/
  invs : List Expr
  /-- Invariants of the handler's state, over `hV`: its declared types. -/
  hinvs : List Expr := []
  deadlock : Bool := true
  fairness : List (Bool × FAct) := []
  /-- Temporal properties of the workload's state, over `self` (and `next`): what
  `Pipeline/FxLive.lean` states of the model's fair behaviours and of a served driver's. -/
  props : List Temp := []
  /-- The evaluation mode (`Model.cfg`), of the workload and of the handler's actions. -/
  cfg : Cfg := {}

/-- The handler's state before `init`, and what stands for a handle in the workload. -/
def pre : Val := .bool false
def preE : Expr := .boolLit false

/-- A substituted action over the paired state: the handler's state in `hV`, the workload's
in `self`. -/
def fxWrap (a : Action) : Action :=
  .letAct hV (.snd (.var "self")) (.letAct "self" (.fst (.var "self")) a)

/-- A function of the workload's state, read on the paired state. -/
def fxMap (f : Expr) : Expr := .letIn "self" (.fst (.var "self")) f

/-- A function of the handler's state, read on the paired state. -/
def fxMapH (f : Expr) : Expr := .letIn hV (.snd (.var "self")) f

namespace FxModel

/-- **The handler-substituted model.** -/
def subst (F : FxModel) : Model where
  assumes := F.assumes
  init := .letAct hV preE (F.init.inline F.ops)
  next := fxWrap (F.next.inline F.ops)
  invs := F.invs.map fxMap ++ F.hinvs.map fxMapH
  deadlock := F.deadlock
  fairness := F.fairness.map fun p => ⟨p.1, fxWrap (p.2.inline F.ops)⟩
  cfg := F.cfg

/-- The decided hypotheses of the link theorems. -/
def wfB (F : FxModel) : Bool :=
  F.ops.okB && F.init.wf F.ops.hidden && F.next.wf F.ops.hidden

/-- The link's hypothesis on the fairness actions, which `wfB` does not ask: only the
theorems about fairness (`step_fair_iff`, `fair_iff`, `Pipeline/FxLive.lean`) need it. -/
def fwfB (F : FxModel) : Bool := F.fairness.all fun p => p.2.wf F.ops.hidden

/-- The labels of the model with effects. -/
inductive _root_.Pipeline.FxLab where
  | init
  | next
  /-- The `i`-th fairness action of the model. -/
  | fair (i : Nat)
  deriving DecidableEq

/-- The `i`-th fairness action; where the model has none, an action without steps. -/
def fairAct (F : FxModel) (i : Nat) : FAct := (F.fairness[i]?.map (·.2)).getD (.any [])

/-- An action of the workload over `self`, as a program. -/
def stepProg (F : FxModel) (a : FAct) : FProg :=
  .bind (.act Act.get) fun d => a.den F.cfg (Model.env d)

/-- The workload's programs. `init` runs from the empty environment, `next` and the fairness
actions over `self`. -/
def prog (F : FxModel) : FxLab → FProg
  | .init => F.init.den F.cfg (fun _ => none)
  | .next => F.stepProg F.next
  | .fair i => F.stepProg (F.fairAct i)

/-- The labels of the fairness actions. -/
def fairLabels (F : FxModel) : List FxLab := (List.range F.fairness.length).map .fair

/-- **The model with effects**, in `formal/Composed`'s terms: no handler is part of it. Its
labels are `next` and one per fairness action; `init` is a program, not a label of a step. -/
def emodel (F : FxModel) : EModel FxOp Val Unit FxLab where
  init := fun d => d = pre
  labels := .next :: F.fairLabels
  acts := F.prog

/-- The behaviours of the model with its interface bound to `h`, from the handler state
`t₀`: a step of `init` from the world `(pre, t₀)`, then steps of `next` or stutters. -/
def Behavior (F : FxModel) {τ : Type} (h : Handler FxOp τ Unit) (t₀ : τ)
    (b : TypedTLA.Behavior (Val × τ)) : Prop :=
  F.emodel.step h .init (pre, t₀) (b 0) ∧
    ∀ k, F.emodel.step h .next (b k) (b (k + 1)) ∨ b (k + 1) = b k

/-- A world as a state of the substituted model. -/
def _root_.Pipeline.pairOf (w : Val × Val) : Val := .pair w.1 w.2

theorem step_def (F : FxModel) {τ : Type} (h : Handler FxOp τ Unit) (l : FxLab) (w w' : Val × τ) :
    F.emodel.step h l w w' ↔ ∃ a, (wrld h (F.prog l)).Run w (.ok a w') := Iff.rfl

theorem run_get_w {τ : Type} {f : Val → Act (Val × τ) Unit Unit} {w : Val × τ}
    {o : Out (Val × τ) Unit Unit} :
    (Act.bind (Act.zoom (Lens.fst Val τ) Act.get) f).Run w o ↔ (f w.1).Run w o := by
  rw [Act.run_bind]
  constructor
  · rintro (⟨a, s', hx, hf⟩ | ⟨e, s', hx, -⟩)
    · obtain ⟨o', ho, he⟩ := (Act.run_zoom _ _ _ _).1 hx
      cases Act.run_get.1 ho
      cases he
      exact hf
    · obtain ⟨o', ho, he⟩ := (Act.run_zoom _ _ _ _).1 hx
      cases Act.run_get.1 ho
      cases he
  · intro hf
    exact .inl ⟨w.1, w, (Act.run_zoom _ _ _ _).2 ⟨_, Act.run_get.2 rfl, rfl⟩, hf⟩

theorem wrap_eval (a : Action) (d c : Val) :
    evalActionM cf (Model.env (.pair d c)) (fxWrap a) =
      evalActionM cf (((Model.env (.pair d c)).extend hV c).extend "self" d) a := by
  simp [fxWrap, evalActionM, evalM, Model.env, ValEnv.extend, hV]

/-- A substituted action over `self`, from a paired state, agrees with the workload's action
under the model's handler. -/
theorem act_sim (F : FxModel) (hH : F.ops.okB = true) (a : FAct)
    (ha : a.wf F.ops.hidden = true) (d c : Val) :
    Sim (wrld (hdOf F.cfg F.ops) (a.den F.cfg (Model.env d))) (d, c)
      (evalActionM F.cfg (Model.env (.pair d c)) (fxWrap (a.inline F.ops))) := by
  rw [wrap_eval]
  refine inline_sim F.ops hH a ha _ _ d c (fun y hy => ?_) ?_
  · have h1 : y ≠ hV := fun h => hy (h ▸ by simp [Ops.hidden])
    simp only [ValEnv.extend, Model.env, h1, ite_false]
    by_cases hs : y = "self" <;> simp [hs]
  · simp [ValEnv.extend, hV]

/-- The substituted `next`, from a paired state, agrees with the workload's `next` under the
model's handler. -/
theorem next_sim (F : FxModel) (hw : F.wfB = true) (d c : Val) :
    Sim (wrld (hdOf F.cfg F.ops) (F.next.den F.cfg (Model.env d))) (d, c)
      (evalActionM F.cfg (Model.env (.pair d c)) F.subst.next) := by
  simp only [wfB, Bool.and_eq_true] at hw
  exact F.act_sim hw.1.1 F.next hw.2 d c

/-- The substituted `init` agrees with the workload's `init` under the model's handler, from
the handler state `pre`. -/
theorem init_sim (F : FxModel) (hw : F.wfB = true) (d : Val) :
    Sim (wrld (hdOf F.cfg F.ops) (F.init.den F.cfg (fun _ => none))) (d, pre)
      (evalActionM F.cfg (fun _ => none) F.subst.init) := by
  simp only [wfB, Bool.and_eq_true] at hw
  have : evalActionM F.cfg (fun _ => none) F.subst.init =
      evalActionM F.cfg (ValEnv.extend (fun _ => none) hV pre) (F.init.inline F.ops) := by
    simp [subst, evalActionM, evalM, preE, pre]
  rw [this]
  refine inline_sim F.ops hw.1.1 F.init hw.1.2 _ _ d pre (fun y hy => ?_) ?_
  · have h1 : y ≠ hV := fun h => hy (h ▸ by simp [Ops.hidden])
    simp only [ValEnv.extend, h1, ite_false]
  · simp [ValEnv.extend]

/-! ## Conservativity -/

theorem stepProg_run (F : FxModel) (a : FAct) {τ : Type} (h : Handler FxOp τ Unit)
    (w : Val × τ) (o : Out (Val × τ) Unit Unit) :
    (wrld h (F.stepProg a)).Run w o ↔ (wrld h (a.den F.cfg (Model.env w.1))).Run w o :=
  run_get_w

theorem next_run (F : FxModel) {τ : Type} (h : Handler FxOp τ Unit) (w : Val × τ)
    (o : Out (Val × τ) Unit Unit) :
    (wrld h (F.prog .next)).Run w o ↔ (wrld h (F.next.den F.cfg (Model.env w.1))).Run w o :=
  F.stepProg_run F.next h w o

/-- **A step of the substituted model is a step of the model with effects** under its own
handler. -/
theorem step_next_iff (F : FxModel) (hw : F.wfB = true) (d c d' c' : Val) :
    F.emodel.step (hdOf F.cfg F.ops) .next (d, c) (d', c') ↔ F.subst.Next (.pair d c) (.pair d' c') := by
  rw [step_def]
  show _ ↔ Val.pair d' c' ∈ (evalActionM F.cfg (Model.env (.pair d c)) F.subst.next).1
  rw [← (F.next_sim hw d c).ok d' c']
  exact ⟨fun ⟨_, h⟩ => (next_run F _ _ _).1 h, fun h => ⟨(), (next_run F _ _ _).2 h⟩⟩

/-- Every successor of a paired state is a pair. -/
theorem next_pair (F : FxModel) (hw : F.wfB = true) {d c s' : Val}
    (h : F.subst.Next (.pair d c) s') : ∃ d' c', s' = .pair d' c' :=
  (F.next_sim hw d c).pairs s' h

theorem init_iff (F : FxModel) (hw : F.wfB = true) (d c : Val) :
    F.emodel.step (hdOf F.cfg F.ops) .init (pre, pre) (d, c) ↔ F.subst.Init (.pair d c) := by
  rw [step_def]
  show (∃ a, (wrld _ (F.init.den F.cfg _)).Run _ _) ↔
    Val.pair d c ∈ (evalActionM F.cfg (fun _ => none) F.subst.init).1
  rw [← (F.init_sim hw pre).ok d c]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem init_pair (F : FxModel) (hw : F.wfB = true) {s : Val} (h : F.subst.Init s) :
    ∃ d c, s = .pair d c :=
  (F.init_sim hw pre).pairs s h

/-- The substituted `next` errs exactly where a run of the workload's `next` under the
model's handler fails. -/
theorem errs_iff (F : FxModel) (hw : F.wfB = true) (d c : Val) :
    (F.emodel.bound (hdOf F.cfg F.ops) .next).Errs (d, c) ↔
      (evalActionM F.cfg (Model.env (.pair d c)) F.subst.next).2 = true := by
  rw [← (F.next_sim hw d c).err]
  exact exists_congr fun e => exists_congr fun w' => next_run F _ _ _

/-- **Conservativity, on behaviours**: a behaviour of the model with effects under its own
handler, world for pair, is a behaviour of the substituted model. -/
theorem behavior_iff (F : FxModel) (hw : F.wfB = true) (b : TypedTLA.Behavior (Val × Val)) :
    F.Behavior (hdOf F.cfg F.ops) pre b ↔
      F.subst.Init (pairOf (b 0)) ∧ NextOrStutter F.subst.Next fun k => pairOf (b k) := by
  refine and_congr (F.init_iff hw _ _) (forall_congr' fun k => or_congr (F.step_next_iff hw _ _ _ _) ?_)
  constructor
  · intro h; show pairOf (b (k + 1)) = pairOf (b k); rw [h]
  · intro h
    have h' : Val.pair (b (k + 1)).1 (b (k + 1)).2 = Val.pair (b k).1 (b k).2 := h
    injection h' with h1 h2
    exact Prod.ext h1 h2

/-- And every behaviour of the substituted model is one, so the two have the same
behaviours. -/
theorem subst_behavior_split (F : FxModel) (hw : F.wfB = true) {σ : TypedTLA.Behavior Val}
    (h0 : F.subst.Init (σ 0)) (hN : NextOrStutter F.subst.Next σ) :
    ∃ b, F.Behavior (hdOf F.cfg F.ops) pre b ∧ ∀ k, σ k = pairOf (b k) := by
  have hp : ∀ k, ∃ d c, σ k = .pair d c := by
    intro k
    induction k with
    | zero => exact F.init_pair hw h0
    | succ k ih =>
      obtain ⟨d, c, hk⟩ := ih
      rcases hN k with h | h
      · rw [hk] at h; exact F.next_pair hw h
      · exact ⟨d, c, h ▸ hk⟩
  let b : TypedTLA.Behavior (Val × Val) := fun k =>
    match σ k with
    | .pair d c => (d, c)
    | _ => (pre, pre)
  have hb : ∀ k, σ k = pairOf (b k) := by
    intro k
    obtain ⟨d, c, hk⟩ := hp k
    simp only [b, hk, pairOf]
  refine ⟨b, (F.behavior_iff hw b).2 ⟨hb 0 ▸ h0, fun k => ?_⟩, hb⟩
  show F.subst.Next (pairOf (b k)) (pairOf (b (k + 1))) ∨ pairOf (b (k + 1)) = pairOf (b k)
  rw [← hb k, ← hb (k + 1)]
  exact hN k

/-! ## Fairness: the labels `fair i` and the substituted model's conditions -/

theorem fairAct_wf (F : FxModel) (hf : F.fwfB = true) (i : Nat) :
    (F.fairAct i).wf F.ops.hidden = true := by
  unfold fairAct
  cases hi : F.fairness[i]? with
  | none => rfl
  | some p => exact List.all_eq_true.1 hf p (List.mem_of_getElem? hi)

/-- The substituted `i`-th fairness action. -/
def fairSubst (F : FxModel) (i : Nat) : Action := fxWrap ((F.fairAct i).inline F.ops)

/-- The `i`-th fairness condition of the substituted model is on the substituted `i`-th
fairness action. -/
theorem subst_fairness_get (F : FxModel) {i : Nat} {p : Bool × FAct}
    (hp : F.fairness[i]? = some p) :
    F.subst.Fairness[i]? = some ⟨p.1, F.subst.Act (F.fairSubst i)⟩ := by
  simp [Model.Fairness, subst, hp, Fair.on, fairSubst, fairAct]

/-- **A step of a substituted fairness action is a step of the label `fair i`** under the
model's handler. -/
theorem step_fair_iff (F : FxModel) (hw : F.wfB = true) (hf : F.fwfB = true) (i : Nat)
    (d c d' c' : Val) :
    F.emodel.step (hdOf F.cfg F.ops) (.fair i) (d, c) (d', c') ↔
      F.subst.Act (F.fairSubst i) (.pair d c) (.pair d' c') := by
  simp only [wfB, Bool.and_eq_true] at hw
  rw [step_def]
  show _ ↔ Val.pair d' c' ∈
    (evalActionM F.cfg (Model.env (.pair d c)) (fxWrap ((F.fairAct i).inline F.ops))).1
  rw [← (F.act_sim hw.1.1 _ (F.fairAct_wf hf i) d c).ok d' c']
  exact ⟨fun ⟨_, h⟩ => (F.stepProg_run _ _ _ _).1 h, fun h => ⟨(), (F.stepProg_run _ _ _ _).2 h⟩⟩

/-- Every successor of a paired state by a substituted fairness action is a pair. -/
theorem fair_pair (F : FxModel) (hw : F.wfB = true) (hf : F.fwfB = true) (i : Nat)
    {d c s' : Val} (h : F.subst.Act (F.fairSubst i) (.pair d c) s') :
    ∃ d' c', s' = .pair d' c' := by
  simp only [wfB, Bool.and_eq_true] at hw
  exact (F.act_sim hw.1.1 _ (F.fairAct_wf hf i) d c).pairs s' h

/-- Enabledness of an action is enabledness of its image under an injection whose range the
image's steps do not leave. -/
theorem _root_.Pipeline.enabled_map {X Y : Type} {A : X → X → Prop} {B : Y → Y → Prop}
    {g : X → Y} (hns : ∀ w w', NonStutterStep A w w' ↔ NonStutterStep B (g w) (g w'))
    (hcl : ∀ w s', B (g w) s' → ∃ w', s' = g w') (w : X) : Enabled A w ↔ Enabled B (g w) :=
  ⟨fun ⟨w', h⟩ => ⟨g w', (hns w w').1 h⟩, fun ⟨s', h⟩ => by
    obtain ⟨w', rfl⟩ := hcl w s' h.1
    exact ⟨w', (hns w w').2 h⟩⟩

/-- And so is its fairness. -/
theorem _root_.Pipeline.fair_map {X Y : Type} {A : X → X → Prop} {B : Y → Y → Prop} {g : X → Y}
    (hns : ∀ w w', NonStutterStep A w w' ↔ NonStutterStep B (g w) (g w'))
    (hcl : ∀ w s', B (g w) s' → ∃ w', s' = g w') (b : TypedTLA.Behavior X) :
    (WeakFair A b ↔ WeakFair B fun k => g (b k)) ∧
      (StrongFair A b ↔ StrongFair B fun k => g (b k)) := by
  constructor <;> simp only [WeakFair, StrongFair, enabled_map hns hcl, hns]

theorem pairOf_ne {w w' : Val × Val} : pairOf w' ≠ pairOf w ↔ w' ≠ w := by
  refine not_congr ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' : Val.pair w'.1 w'.2 = Val.pair w.1 w.2 := h
  injection h' with h1 h2
  exact Prod.ext h1 h2

/-- A step of `fair i` that changes the world is a state-changing step of the substituted
action. -/
theorem fair_nonStutter (F : FxModel) (hw : F.wfB = true) (hf : F.fwfB = true) (i : Nat)
    (w w' : Val × Val) :
    NonStutterStep (Lentil.angle id (F.emodel.step (hdOf F.cfg F.ops) (.fair i))) w w' ↔
      NonStutterStep (F.subst.Act (F.fairSubst i)) (pairOf w) (pairOf w') := by
  simp only [NonStutterStep, Lentil.angle, id, pairOf_ne]
  rw [F.step_fair_iff hw hf i w.1 w.2 w'.1 w'.2]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.2⟩⟩

theorem fair_closed (F : FxModel) (hw : F.wfB = true) (hf : F.fwfB = true) (i : Nat)
    (w : Val × Val) (s' : Val) (h : F.subst.Act (F.fairSubst i) (pairOf w) s') :
    ∃ w', s' = pairOf w' := by
  obtain ⟨d', c', rfl⟩ := F.fair_pair hw hf i (d := w.1) (c := w.2) h
  exact ⟨(d', c'), rfl⟩

/-- The label `fair i` is enabled, by a step that changes the world, where the substituted
action is. -/
theorem fair_enabled_iff (F : FxModel) (hw : F.wfB = true) (hf : F.fwfB = true) (i : Nat)
    (w : Val × Val) :
    Enabled (Lentil.angle id (F.emodel.step (hdOf F.cfg F.ops) (.fair i))) w ↔
      Enabled (F.subst.Act (F.fairSubst i)) (pairOf w) :=
  enabled_map (F.fair_nonStutter hw hf i) (F.fair_closed hw hf i) w

/-- **Fairness of the label `fair i` is the substituted model's `i`-th fairness condition**:
`WF` and `SF` of `fair i` (a step that changes the world) on a behaviour of worlds under the
model's own handler are `WeakFair` and `StrongFair` of the substituted action on the paired
states, as `behavior_iff` says of `next`. -/
theorem fair_iff (F : FxModel) (hw : F.wfB = true) (hf : F.fwfB = true) (i : Nat)
    (b : TypedTLA.Behavior (Val × Val)) :
    (F.emodel.WF (hdOf F.cfg F.ops) id (.fair i) b ↔
        WeakFair (F.subst.Act (F.fairSubst i)) fun k => pairOf (b k)) ∧
      (F.emodel.SF (hdOf F.cfg F.ops) id (.fair i) b ↔
        StrongFair (F.subst.Act (F.fairSubst i)) fun k => pairOf (b k)) :=
  fair_map (F.fair_nonStutter hw hf i) (F.fair_closed hw hf i) b

/-- The same, per fairness condition of the model: weak or strong as it is declared. -/
theorem fairOn_iff (F : FxModel) (hw : F.wfB = true) (hf : F.fwfB = true) {i : Nat}
    {p : Bool × FAct} (hp : F.fairness[i]? = some p) (b : TypedTLA.Behavior (Val × Val)) :
    ∃ a, F.subst.Fairness[i]? = some a ∧
      (a.Holds (fun k => pairOf (b k)) ↔
        if p.1 = true then F.emodel.SF (hdOf F.cfg F.ops) id (.fair i) b
        else F.emodel.WF (hdOf F.cfg F.ops) id (.fair i) b) := by
  refine ⟨_, F.subst_fairness_get hp, ?_⟩
  obtain ⟨h1, h2⟩ := F.fair_iff hw hf i b
  unfold FairOn.Holds
  by_cases hs : p.1 = true
  · simp only [hs, ↓reduceIte]; exact h2.symm
  · simp only [hs]; exact h1.symm

/-! ## Substitution -/

/-- **Handler substitution** (`Composed.EModel.step_sim`, on `init` and on `next`): under a
handler `h₁` that `h₂` simulates on good outcomes, every behaviour has a behaviour under `h₂`
with the same workload states and related handler states. -/
theorem behavior_subst (F : FxModel) {τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop}
    {h₁ : Handler FxOp τ₁ Unit} {h₂ : Handler FxOp τ₂ Unit} (hh : Prog.HSim R h₁ h₂)
    {t₁ : τ₁} {t₂ : τ₂} (hR : R t₁ t₂) {b₁ : TypedTLA.Behavior (Val × τ₁)}
    (hb : F.Behavior h₁ t₁ b₁) :
    ∃ b₂, F.Behavior h₂ t₂ b₂ ∧ ∀ k, Prog.World R (b₁ k) (b₂ k) := by
  obtain ⟨w0, hs0, hR0⟩ :=
    EModel.step_sim F.emodel hh .init (w₂ := (pre, t₂)) ⟨rfl, hR⟩ hb.1
  obtain ⟨b₂, hP, hQ⟩ := Leslie.dep_choice
    (P := fun k w₂ => Prog.World R (b₁ k) w₂ ∧ (k = 0 → w₂ = w0))
    (Q := fun _ w₂ w₂' => F.emodel.step h₂ .next w₂ w₂' ∨ w₂' = w₂)
    ⟨w0, hR0, fun _ => rfl⟩
    (fun k w₂ ⟨hRk, _⟩ => by
      rcases hb.2 k with hn | heq
      · obtain ⟨w₂', hs₂, hR'⟩ := EModel.step_sim F.emodel hh .next hRk hn
        exact ⟨w₂', .inl hs₂, hR', fun h => absurd h (Nat.succ_ne_zero k)⟩
      · exact ⟨w₂, .inr rfl, heq ▸ hRk, fun h => absurd h (Nat.succ_ne_zero k)⟩)
  exact ⟨b₂, ⟨(hP 0).2 rfl ▸ hs0, hQ⟩, fun k => (hP k).1⟩

/-- A handler that conforms to the model's: the model's handler simulates it on good
outcomes, through `R`, from the handler state `t₀`. -/
structure Conforms (F : FxModel) {τ : Type} (R : τ → Val → Prop) (h : Handler FxOp τ Unit)
    (t₀ : τ) : Prop where
  sim : Prog.HSim R h (hdOf F.cfg F.ops)
  init : R t₀ pre

/-- The model's handler conforms to itself. -/
theorem conforms_self (F : FxModel) : F.Conforms Eq (hdOf F.cfg F.ops) pre :=
  ⟨fun _ _ _ _ _ _ h hr => ⟨_, h ▸ hr, rfl⟩, rfl⟩

/-- A behaviour under a conforming handler has the workload states of a behaviour of the
substituted model. -/
theorem subst_behavior (F : FxModel) (hw : F.wfB = true) {τ : Type} {R : τ → Val → Prop}
    {h : Handler FxOp τ Unit} {t₀ : τ} (hc : F.Conforms R h t₀)
    {b : TypedTLA.Behavior (Val × τ)} (hb : F.Behavior h t₀ b) :
    ∃ σ : TypedTLA.Behavior Val, F.subst.Init (σ 0) ∧ NextOrStutter F.subst.Next σ ∧
      ∀ k, ∃ c, σ k = .pair (b k).1 c ∧ R (b k).2 c := by
  obtain ⟨b₂, hb₂, hW⟩ := F.behavior_subst hc.sim hc.init hb
  obtain ⟨h0, hN⟩ := (F.behavior_iff hw b₂).1 hb₂
  exact ⟨fun k => pairOf (b₂ k), h0, hN, fun k => ⟨(b₂ k).2, by rw [(hW k).1]; rfl, (hW k).2⟩⟩

theorem fxMap_eval (f : Expr) (d c : Val) :
    evalM cf .empty (Model.env (.pair d c)) (fxMap f) = evalM cf .empty (Model.env d) f := by
  have : ((Model.env (.pair d c)).extend "self" d) = Model.env d := by
    funext y; simp only [ValEnv.extend, Model.env]; split <;> rfl
  simp [fxMap, evalM, Model.env, ValEnv.extend] 
  exact congrArg (fun ρ => evalM cf .empty ρ f) this

/-- **A safety verdict transfers to every conforming handler.** If the substituted model is
safe, every invariant of the workload holds at every state of every behaviour of the model
with its interface bound to a handler that conforms. -/
theorem safe_subst (F : FxModel) (hw : F.wfB = true) (hs : Safe F.subst) {τ : Type}
    {R : τ → Val → Prop} {h : Handler FxOp τ Unit} {t₀ : τ} (hc : F.Conforms R h t₀)
    {b : TypedTLA.Behavior (Val × τ)} (hb : F.Behavior h t₀ b) :
    ∀ k, ∀ φ ∈ F.invs, evalM F.cfg .empty (Model.env (b k).1) φ = .ok (.bool true) := by
  obtain ⟨σ, h0, hN, hσ⟩ := F.subst_behavior hw hc hb
  intro k φ hφ
  obtain ⟨c, hk, -⟩ := hσ k
  have hl := (hs.2 _ (reachable_of_behavior h0 hN k)).2.1 (fxMap φ)
    (List.mem_append_left _ (List.mem_map_of_mem hφ))
  rw [hk] at hl
  exact (fxMap_eval φ _ c).symm.trans hl

/-- **Freedom from errors transfers** when the handler fails only where the model's can
(`Prog.ESimW`): no step of the workload under it fails, on any of its behaviours. -/
theorem errFree_subst (F : FxModel) (hw : F.wfB = true) (hs : Safe F.subst) {τ : Type}
    {R : τ → Val → Prop} {h : Handler FxOp τ Unit} {t₀ : τ} (hc : F.Conforms R h t₀)
    (hE : Prog.ESimW R h (hdOf F.cfg F.ops)) {b : TypedTLA.Behavior (Val × τ)}
    (hb : F.Behavior h t₀ b) : ∀ k, ¬ (F.emodel.bound h .next).Errs (b k) := by
  obtain ⟨b₂, hb₂, hW⟩ := F.behavior_subst hc.sim hc.init hb
  obtain ⟨h0, hN⟩ := (F.behavior_iff hw b₂).1 hb₂
  intro k herr
  have h2 := EModel.errs_sim F.emodel hc.sim hE .next (hW k) herr
  have h3 : (evalActionM F.cfg (Model.env (pairOf (b₂ k))) F.subst.next).2 = true :=
    (F.errs_iff hw (b₂ k).1 (b₂ k).2).1 h2
  have h4 : (evalActionM F.cfg (Model.env (pairOf (b₂ k))) F.subst.next).2 = false :=
    (hs.2 _ (reachable_of_behavior h0 hN k)).1
  rw [h4] at h3
  cases h3

/-- A closed refinement, read on finite prefixes: every behaviour of the model, fair or not,
has for every `n` a fair behaviour of the spec that starts with the images of its first `n`
states. -/
theorem _root_.Pipeline.ClosedRefines.prefix {M A : Model} {f : Expr} (h : ClosedRefines M A f)
    {σ : TypedTLA.Behavior Val} (h0 : M.Init (σ 0)) (hN : NextOrStutter M.Next σ) (n : Nat) :
    ∃ τ : TypedTLA.Behavior Val, A.FairBehavior τ ∧
      ∀ k, k ≤ n → M.ev (Model.env (σ k)) f = .ok (τ k) := by
  obtain ⟨σ', hpre, hfair⟩ := h.2.1 σ h0 hN n
  obtain ⟨τ, hτ, hA⟩ := h.2.2 σ' hfair
  exact ⟨τ, hA, fun k hk => by rw [← hpre k hk]; exact hτ k⟩

/-- **The safety part of a refinement verdict transfers to every conforming handler**: every
finite prefix of a behaviour under it maps, through the mapping of the workload's state, to a
prefix of a fair behaviour of the spec. -/
theorem refines_subst (F : FxModel) (hw : F.wfB = true) {A : Model} {f : Expr}
    (hr : ClosedRefines F.subst A (fxMap f)) {τ : Type} {R : τ → Val → Prop}
    {h : Handler FxOp τ Unit} {t₀ : τ} (hc : F.Conforms R h t₀)
    {b : TypedTLA.Behavior (Val × τ)} (hb : F.Behavior h t₀ b) (n : Nat) :
    ∃ α : TypedTLA.Behavior Val, A.FairBehavior α ∧
      ∀ k, k ≤ n → evalM F.cfg .empty (Model.env (b k).1) f = .ok (α k) := by
  obtain ⟨σ, h0, hN, hσ⟩ := F.subst_behavior hw hc hb
  obtain ⟨α, hA, hα⟩ := hr.prefix h0 hN n
  refine ⟨α, hA, fun k hk => ?_⟩
  obtain ⟨c, hk', -⟩ := hσ k
  rw [← hα k hk, hk']
  exact (fxMap_eval f _ c).symm

/-- **The liveness part, conditionally**: if a behaviour of the substituted model with the
same workload states is fair, the whole image is a fair behaviour of the spec.
`FxRefines.transfers_fair` (`Pipeline/FxLive.lean`) gives such a behaviour, up to stuttering,
for a driver that serves the fairness actions. -/
theorem refines_subst_fair (F : FxModel) {A : Model} {f : Expr}
    (hr : ClosedRefines F.subst A (fxMap f)) {τ : Type} {b : TypedTLA.Behavior (Val × τ)}
    {σ : TypedTLA.Behavior Val} (hσ : F.subst.FairBehavior σ)
    (hm : ∀ k, ∃ c, σ k = .pair (b k).1 c) :
    ∃ α : TypedTLA.Behavior Val, A.FairBehavior α ∧
      ∀ k, evalM F.cfg .empty (Model.env (b k).1) f = .ok (α k) := by
  obtain ⟨α, hα, hA⟩ := hr.2.2 σ hσ
  refine ⟨α, hA, fun k => ?_⟩
  obtain ⟨c, hk⟩ := hm k
  rw [← hα k, hk]
  exact (fxMap_eval f _ c).symm

end FxModel

end Pipeline
