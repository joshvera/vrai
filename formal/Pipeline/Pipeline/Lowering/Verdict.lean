import Pipeline.Lowering.LiftS
import Pipeline.Lowering.Types
import Pipeline.Constrained
import SpockIR.Constraint
import Pipeline.IR.Model
import Pipeline.Rep

/-!
# The lifted model and its verdict (F0020, L6)

`liftModel` reads a whole IR program as a Typed TLA model: its `init` and `next` actions by
`liftS`, its invariants and assumptions by `liftP`, in `elabModel`'s mode (`elabCfg`). `next`
and the invariants read the state as `self`.

`IRSafe c` is the safety verdict of the IR program in the IR's own semantics (`SpockIR.Eval`):
the assumptions hold, `init` lists a nonempty set of states without error, and every state
reachable through `successors` steps without error, satisfies each invariant and, where
deadlock is checked, has a successor. It is what spock's `ok` on a model without constraints,
step properties or a terminal predicate claims about the IR it lowered.

`lifted_safe`: **when the lift answers, the IR's verdict is the lifted model's.** The proof is
`rep_sound` with an IR state `x` representing the Typed TLA state `bk x`.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var ValEnv evalM evalActionM Action)
open SpockIR (Ctx Env LocalId evalF TyId Program FnId Step stepD semAt actionD collect outs)
open Pipeline.IR (NoErr closedPred bind_ok pure_ok)

/-! ### Typed constants -/

/-- Each loaded constant has its declared type. -/
def constsOkB (c : Ctx) : Bool :=
  (List.range c.consts.size).all fun k => match c.consts[k]?, c.prog.consts[k]? with
    | some v, some k' => vtB c.prog k'.ty v
    | _, _ => true

theorem constsOk_of {c : Ctx} (h : constsOkB c = true) :
    ∀ (k : Nat) (v : IVal) (k' : SpockIR.Const), c.consts[k]? = some v →
      c.prog.consts[k]? = some k' → VT c.prog k'.ty v := by
  intro k v k' hv hk
  have hlt : k < c.consts.size := (Array.getElem?_eq_some_iff.1 hv).1
  have := List.all_eq_true.1 h k (List.mem_range.2 hlt)
  rw [hv, hk] at this
  exact vt_of v this

/-- The lift's context for a loaded program, when its constants are typed. -/
def mkCx (c : Ctx) : Option Cx :=
  if h : constsOkB c = true then some { c := c, consts := constsOk_of h } else none

/-! ### The lifted model -/

/-- The state's variable, as `Model.env` binds it. -/
def selfVar : Var := "self"

/-- A function of the model over `sc`, lifted. -/
def liftFnP (C : Cx) (f : Nat) (sc : Scope) (g : FnId) : Option TypedTLA.Expr := do
  let fn ← C.c.prog.fns[g]?
  liftP C f 0 fn.locals.length sc fn.body

/-- Function `g` exists and has a local for each of its `k` arguments. -/
def hasFrame (C : Cx) (k : Nat) (g : FnId) : Bool :=
  match C.c.prog.fns[g]? with
  | some fn => decide (k ≤ fn.locals.length)
  | none => false

/-- The type of the state: the type expression naming the state's definition. -/
def stateTy (P : SpockIR.Program) : TyId :=
  (P.tys.toList.findIdx? fun t => match t with
    | .defn d => d == P.state
    | _ => false).getD 0

/-- The successor's variable, as `Model.env2` binds it. -/
def nextVar : Var := "next"

/-- The scope of a function of the state, and of a function of a step. -/
def stateScope (sty : TyId) : Scope := [(0, selfVar, sty)]
def stepScope (sty : TyId) : Scope := [(0, selfVar, sty), (1, nextVar, sty)]

/-- **The lift of an IR program**; `f` bounds the lift's recursion. The first invariant, if
any, is the state's declared types (`tyOkT`). Constraints, step properties and the terminal
predicate are lifted as the invariants are. -/
def liftModel (C : Cx) (f : Nat) : Option Model := do
  let m := C.c.prog.model
  let sty := stateTy C.c.prog
  let types ← tyOkT C f sty (.var selfVar)
  let ia ← C.c.prog.actions[m.init]?
  let na ← C.c.prog.actions[m.next]?
  let init ← liftS C f 0 ia.locals [] [] .ret sty ia.body
  let next ← liftS C f 0 na.locals (stateScope sty) [] .ret sty na.body
  let invs ← m.invariants.mapM (liftFnP C f (stateScope sty))
  let assumes ← m.assumptions.mapM (liftFnP C f [])
  let constraints ← m.constraints.mapM (liftFnP C f (stateScope sty))
  let stepConstraints ← m.stepConstraints.mapM (liftFnP C f (stepScope sty))
  let stepProps ← C.c.prog.ownStepProps.mapM (liftFnP C f (stepScope sty))
  let terminal ← m.terminal.toList.mapM (liftFnP C f (stateScope sty))
  if ia.params == 0 && na.params == 1 && decide (0 < na.locals.length) &&
      (m.invariants ++ m.constraints ++ m.terminal.toList).all (hasFrame C 1) &&
      (m.stepConstraints ++ C.c.prog.ownStepProps).all (hasFrame C 2) then
    some { assumes, init, next, invs := types.toList ++ invs, deadlock := m.deadlock,
           cfg := cfgE, constraints, stepConstraints, stepProps, terminal := terminal.head? }
  else none

/-! ### The IR's verdict -/

section ir
variable (c : Ctx)

/-- What spock checks of every state it meets: its declared types and the invariants. -/
def IRHolds (x : IVal) : Prop :=
  InTy c (stateTy c.prog) x ∧ ∀ f ∈ c.prog.model.invariants, c.predicate f x = .ok true

/-- The states of the IR program: from `init`, by `successors`, through the constraints. -/
inductive IRReach : IVal → Prop
  | init {l : List IVal} {x : IVal} : c.initStates = .ok l → x ∈ l → c.stateIn x = .ok true →
      IRReach x
  | step {x y : IVal} {l : List IVal} : IRReach x → c.successors x = .ok l → y ∈ l →
      c.inModel x y = .ok true → IRReach y

/-- What spock checks at a state `x` of the model with successors `l`. -/
structure IRLocal (x : IVal) (l : List IVal) : Prop where
  holds : IRHolds c x
  quiet : c.prog.model.deadlock = true → l = [] →
    ∃ g, c.prog.model.terminal = some g ∧ c.predicate g x = .ok true
  steps : ∀ y ∈ l, (∃ b, c.inModel x y = .ok b) ∧ (c.inModel x y = .ok false → IRHolds c y) ∧
    (y ≠ x → ∀ g ∈ c.prog.ownStepProps, c.stepPredicate g x y = .ok true)

/-- **The IR program's safety verdict**, in the IR's semantics, as spock's engine decides it
(RFD0001): the assumptions hold; `init` gives states without error, each within the
constraints or else checked; at every state of the model the step does not err, the state is
within its declared types and holds the invariants, a state without successors is terminal
(when deadlock is checked), and every successor is checked as `IRLocal` says. -/
structure IRSafe : Prop where
  assumes : ∀ f ∈ c.prog.model.assumptions, closedPred c f = .ok true
  init : ∃ l, c.initStates = .ok l ∧ l ≠ [] ∧
    ∀ x ∈ l, (∃ b, c.stateIn x = .ok b) ∧ (c.stateIn x = .ok false → IRHolds c x)
  local_ : ∀ x, IRReach c x → ∃ l, c.successors x = .ok l ∧ IRLocal c x l

end ir

/-! ### Soundness -/

variable {C : Cx}

/-- The top continuation: the yielded value is the successor. -/
theorem kspec_ret {Φ : ValEnv → Prop} {KE : IVal → Prop} {ty : TyId} :
    KSpec C Φ KE (fun w u => u = w) .ret ty ty := by
  intro ρ t w _ ht hw _
  simp only [Kont.ap]
  have : evalActionM cfgE ρ (.ret t) = ([bk C.c.prog w], false) := by
    simp [evalActionM, ht]
  rw [this]
  refine ⟨rfl, fun s hs => ⟨w, rfl, (List.mem_singleton.1 hs).symm⟩, fun u hu => ?_⟩
  subst hu
  exact ⟨hw, List.mem_singleton_self _⟩

/-- spock's depth of recursion is `elab`'s. -/
theorem maxDepth_le : SpockIR.maxDepth ≤ Pipeline.Surface.recDepth := by decide

/-- An action's successors, read through its lift: `ls` is its frame and `sc` its arguments'
scope. -/
theorem agree_action {a : SpockIR.ActionId} {act : SpockIR.Action} {args : List IVal}
    {sc : Scope} {sty : TyId} {f : Nat} {ta : Action} {ρ : ValEnv} {l : List IVal}
    (hC : C.recs = [])
    (hact : C.c.prog.actions[a]? = some act)
    (hl : liftS C f 0 act.locals sc [] .ret sty act.body = some ta)
    (hR : args.length = act.params → act.params ≤ act.locals.length →
      Rel C act.locals.length sc ρ (Env.ofArgs args act.locals.length))
    (h : SpockIR.runAction C.c SpockIR.maxDepth a args = .ok l) :
    AgreeV C (· ∈ l) (evalActionM cfgE ρ ta) sty := by
  obtain ⟨-, hne, hmem⟩ := SpockIR.collect_outs_ok (SpockIR.img_actionD _ _ _ _) h
  have hp : actionD (SpockIR.sem C.c SpockIR.maxDepth) C.c a args =
      stepD (SpockIR.sem C.c SpockIR.maxDepth) (Env.ofArgs args act.locals.length) act.body ∧
      args.length = act.params ∧ act.params ≤ act.locals.length := by
    have hc := hne
    unfold actionD at hc ⊢
    rw [hact] at hc ⊢
    simp only at hc ⊢
    split at hc
    · exact absurd (Composed.Act.run_fail.2 rfl) (hc _ default)
    · next hcond =>
      simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or,
        Decidable.not_not, Nat.not_lt] at hcond
      rw [if_neg (by simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]; omega)]
      exact ⟨rfl, hcond.1, hcond.2⟩
  obtain ⟨hp, h1, h2⟩ := hp
  rw [hp] at hne hmem
  have := liftS_sound _ _ _ _ _ _ _ sty _ _ hl (fun _ => True) (fun _ => True) (fun w u => u = w)
    _ _ ρ _ (good_empty hC maxDepth_le) (fun _ _ _ _ _ => trivial) (hR h1 h2) trivial kspec_ret hne (fun _ _ => trivial)
  refine this.congr fun u => ?_
  constructor
  · rintro ⟨w, hw, e⟩; subst e; exact (hmem _).2 hw
  · intro hu; exact ⟨u, (hmem u).1 hu, rfl⟩

/-- The frame of one state argument, related to `Model.env`. -/
theorem rel_self {sty : TyId} {x : IVal} {n : Nat} (hx : VT C.c.prog sty x)
    {env : Env} (hs : env.size = n) (h0 : env[0]? = some x) :
    Rel C n [(0, selfVar, sty)] (Model.env (bk C.c.prog x)) env := by
  refine ⟨hs, fun l y t hl => ?_⟩
  by_cases e : l = 0
  · subst e
    simp only [List.lookup_cons_self, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨x, h0, by simp [Model.env, TypedTLA.ValEnv.extend, selfVar], hx⟩
  · have : (l == 0) = false := by simpa using e
    simp [List.lookup, this] at hl

/-- The frame of a step's two states, related to `Model.env2`. -/
theorem rel_step {sty : TyId} {x y : IVal} {n : Nat} (hx : VT C.c.prog sty x)
    (hy : VT C.c.prog sty y) (hn : 2 ≤ n) :
    Rel C n (stepScope sty) (Model.env2 (bk C.c.prog x) (bk C.c.prog y))
      (((Env.new n).put 0 x).put 1 y) := by
  refine ⟨by simp [SpockIR.Env.put, SpockIR.Env.new], fun l z t hl => ?_⟩
  simp only [stepScope] at hl
  by_cases e0 : l = 0
  · subst e0
    simp only [List.lookup_cons_self, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    refine ⟨x, ?_, by simp [Model.env2, Model.env, TypedTLA.ValEnv.extend, selfVar], hx⟩
    simp [SpockIR.Env.put, SpockIR.Env.new, Array.set!, Array.getElem?_setIfInBounds]
    omega
  · by_cases e1 : l = 1
    · subst e1
      simp [List.lookup] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨y, ?_, by simp [Model.env2, TypedTLA.ValEnv.extend, nextVar], hy⟩
      simp [SpockIR.Env.put, SpockIR.Env.new, Array.set!, Array.getElem?_setIfInBounds]
      omega
    · have h0 : (l == 0) = false := by simpa using e0
      have h1 : (l == 1) = false := by simpa using e1
      simp [List.lookup, h0, h1] at hl

/-- A function of one state, read through its lift. -/
theorem pred_lift (hC : C.recs = []) {sty : TyId} {f : Nat} {g : FnId} {t : TypedTLA.Expr} {x : IVal} {b : Bool}
    (hl : liftFnP C f (stateScope sty) g = some t) (hx : VT C.c.prog sty x)
    (hn : hasFrame C 1 g = true)
    (h : C.c.predicate g x = .ok b) :
    evalM cfgE .empty (Model.env (bk C.c.prog x)) t = .ok (.bool b) := by
  simp only [liftFnP, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨fn, hfn, hl⟩ := hl
  simp only [hasFrame, hfn, decide_eq_true_eq] at hn
  simp only [SpockIR.Ctx.predicate, hfn, bind_ok] at h
  obtain ⟨w, hw, hb⟩ := h
  have hR : Rel C fn.locals.length (stateScope sty) (Model.env (bk C.c.prog x))
      ((Env.new fn.locals.length).put 0 x) :=
    rel_self hx (by simp [SpockIR.Env.put, SpockIR.Env.new])
      (by have : 0 < fn.locals.length := hn
          simp [SpockIR.Env.put, SpockIR.Env.new, Array.set!, this])
  obtain ⟨e1, -⟩ := liftP_sound _ _ _ _ _ _ hl _ _ (GEnv.empty hC maxDepth_le) _ _ w hR hw
  rw [show evalM cfgE .empty _ t = _ from e1, Pipeline.IR.asBool_ok.1 hb]
  rfl

/-- A function of a step, read through its lift. -/
theorem step_lift (hC : C.recs = []) {sty : TyId} {f : Nat} {g : FnId} {t : TypedTLA.Expr} {x y : IVal} {b : Bool}
    (hl : liftFnP C f (stepScope sty) g = some t) (hx : VT C.c.prog sty x)
    (hy : VT C.c.prog sty y) (hn : hasFrame C 2 g = true)
    (h : C.c.stepPredicate g x y = .ok b) :
    evalM cfgE .empty (Model.env2 (bk C.c.prog x) (bk C.c.prog y)) t = .ok (.bool b) := by
  simp only [liftFnP, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨fn, hfn, hl⟩ := hl
  simp only [hasFrame, hfn, decide_eq_true_eq] at hn
  simp only [SpockIR.Ctx.stepPredicate, hfn, bind_ok] at h
  obtain ⟨w, hw, hb⟩ := h
  obtain ⟨e1, -⟩ := liftP_sound _ _ _ _ _ _ hl _ _ (GEnv.empty hC maxDepth_le) _ _ w (rel_step hx hy hn) hw
  rw [show evalM cfgE .empty _ t = _ from e1, Pipeline.IR.asBool_ok.1 hb]
  rfl

/-- A closed function, read through its lift. -/
theorem closed_lift (hC : C.recs = []) {f : Nat} {g : FnId} {t : TypedTLA.Expr}
    (hl : liftFnP C f [] g = some t) (h : closedPred C.c g = .ok true) :
    evalM cfgE .empty (fun _ => none) t = .ok (.bool true) := by
  simp only [liftFnP, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨fn, hfn, hl⟩ := hl
  simp only [closedPred, hfn, bind_ok] at h
  obtain ⟨w, hw, hb⟩ := h
  have hR : Rel C fn.locals.length [] (fun _ => none) (Env.new fn.locals.length) :=
    ⟨by simp [SpockIR.Env.new], fun _ _ _ h => by simp at h⟩
  obtain ⟨e1, -⟩ := liftP_sound _ _ _ _ _ _ hl _ _ (GEnv.empty hC maxDepth_le) _ _ w hR hw
  rw [show evalM cfgE .empty _ t = _ from e1, Pipeline.IR.asBool_ok.1 hb]
  rfl

/-- A list of checks, evaluated in order (`holdAll`), read through their lifts. -/
theorem allOf_lift {M : Model} (hM : M.cfg = cfgE) {ρ : ValEnv} {P : FnId → SpockIR.M Bool}
    {sc : Scope} {f : Nat} :
    ∀ {fs : List FnId} {φs : List TypedTLA.Expr} {b : Bool},
      (∀ g ∈ fs, ∀ t b, liftFnP C f sc g = some t → P g = .ok b →
        evalM cfgE .empty ρ t = .ok (.bool b)) →
      fs.mapM (liftFnP C f sc) = some φs →
      SpockIR.holdAll P fs = .ok b → M.allOf ρ φs = some b
  | [], φs, b, _, hl, h => by
    simp at hl; subst hl
    simp only [SpockIR.holdAll] at h; cases h; rfl
  | g :: gs, φs, b, hp, hl, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨t, ht, ts, hts, rfl⟩ := hl
    simp only [SpockIR.holdAll, bind_ok] at h
    obtain ⟨b0, hb0, h⟩ := h
    have e := hp g List.mem_cons_self t b0 ht hb0
    simp only [Model.allOf, Model.ev, hM, e]
    cases b0 with
    | true => exact allOf_lift hM (fun g' hg' => hp g' (List.mem_cons_of_mem _ hg')) hts h
    | false => cases pure_ok.1 h; rfl

/-- **When the lift answers, the IR program's verdict is the lifted model's**, constraints,
step properties and terminal predicate included. -/
theorem lifted_safe (hC : C.recs = []) {f : Nat} {M : Model} (hM : liftModel C f = some M)
    (hS : IRSafe C.c) : SafeC M := by
  simp only [liftModel, Option.bind_eq_bind, Option.bind_eq_some_iff] at hM
  obtain ⟨types, htypes, ia, hia, na, hna, init, hinit, next, hnext, invs, hinvs, assumes,
    hassumes, cons, hcons, scons, hscons, sprops, hsprops, term, hterm, hM⟩ := hM
  generalize hsty : stateTy C.c.prog = sty at *
  split at hM
  · next hc =>
    have hMe := Option.some.inj hM
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_append] at hc
    obtain ⟨⟨⟨⟨hi0, hn1⟩, hnl⟩, hf1⟩, hf2⟩ := hc
    have hcfg : M.cfg = cfgE := by rw [← hMe]
    have hev : ∀ ρ e, M.ev ρ e = evalM cfgE .empty ρ e := fun ρ e => by simp [Model.ev, hcfg]
    have heva : ∀ ρ a, M.evA ρ a = evalActionM cfgE ρ a := fun ρ a => by simp [Model.evA, hcfg]
    have hMinit : M.init = init := by rw [← hMe]
    have hMnext : M.next = next := by rw [← hMe]
    -- `init` and `next`, through their lifts.
    have hI : ∀ {l}, C.c.initStates = .ok l →
        AgreeV C (· ∈ l) (M.evA (fun _ => none) M.init) sty := fun h => by
      rw [heva, hMinit]
      exact agree_action hC hia hinit (fun h1 _ => ⟨by
        simp [(ofArgs_rel (vals := ([] : List IVal)) (n := ia.locals.length) (by simp)).1],
        fun _ _ _ h => by simp at h⟩) h
    have hN : ∀ {x l}, VT C.c.prog sty x → C.c.successors x = .ok l →
        AgreeV C (· ∈ l) (M.evA (Model.env (bk C.c.prog x)) M.next) sty := by
      intro x l hx h
      rw [heva, hMnext]
      refine agree_action hC hna hnext (fun _ _ => ?_) h
      obtain ⟨h1, h2⟩ := ofArgs_rel (vals := [x]) (n := na.locals.length) (by simp; omega)
      exact rel_self hx h1 (by simpa using h2 0 (by simp))
    -- The constraints.
    have hStateIn : ∀ {x b}, VT C.c.prog sty x → C.c.stateIn x = .ok b →
        M.stateIn (bk C.c.prog x) = some b := fun hx h => by
      simp only [Model.stateIn, show M.constraints = cons by rw [← hMe]]
      exact allOf_lift hcfg (fun g hg t b ht hb =>
        pred_lift hC ht hx (hf1 g (Or.inl (Or.inr hg))) hb) hcons h
    have hStepIn : ∀ {x y b}, VT C.c.prog sty x → VT C.c.prog sty y →
        C.c.stepIn x y = .ok b → M.stepIn (bk C.c.prog x) (bk C.c.prog y) = some b :=
      fun hx hy h => by
        simp only [Model.stepIn, show M.stepConstraints = scons by rw [← hMe]]
        exact allOf_lift hcfg (fun g hg t b ht hb =>
          step_lift hC ht hx hy (hf2 g (Or.inl hg)) hb) hscons h
    have hInModel : ∀ {x y b}, VT C.c.prog sty x → VT C.c.prog sty y →
        C.c.inModel x y = .ok b → M.inModel (bk C.c.prog x) (bk C.c.prog y) = some b :=
      fun hx hy h => by
        simp only [SpockIR.Ctx.inModel, bind_ok] at h
        obtain ⟨b0, hb0, h⟩ := h
        simp only [Model.inModel, hStateIn hy hb0]
        cases b0 with
        | true => exact hStepIn hx hy h
        | false => cases pure_ok.1 h; rfl
    -- The invariants, the declared types first.
    have hHolds : ∀ {x}, VT C.c.prog sty x → IRHolds C.c x → M.Holds (bk C.c.prog x) := by
      intro x hx ⟨hty, hinv⟩ φ hφ
      rw [show M.invs = types.toList ++ invs by rw [← hMe]] at hφ
      rw [hev]
      rcases List.mem_append.1 hφ with hφ | hφ
      · cases types with
        | none => simp at hφ
        | some τ =>
          simp only [Option.toList_some, List.mem_singleton] at hφ; subst hφ
          exact tyOkT_sound f htypes hx (hsty ▸ hty)
            (by simp [evalM, Model.env, TypedTLA.ValEnv.extend, selfVar])
      · obtain ⟨g, hg, e⟩ := mapM_get hinvs φ hφ
        exact pred_lift hC e hx (hf1 g (Or.inl (Or.inl hg))) (hinv g hg)
    -- The terminal predicate and the step properties.
    have hTerm : ∀ {x g}, VT C.c.prog sty x → C.c.prog.model.terminal = some g →
        C.c.predicate g x = .ok true →
        ∃ t, M.terminal = some t ∧ M.ev (Model.env (bk C.c.prog x)) t = .ok (.bool true) := by
      intro x g hx hg h
      rw [hg] at hterm hf1
      simp only [Option.toList_some, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hterm
      obtain ⟨t, ht, _, rfl, rfl⟩ := hterm
      refine ⟨t, by rw [← hMe]; rfl, ?_⟩
      rw [hev]
      exact pred_lift hC ht hx (hf1 g (Or.inr (by simp))) h
    have hProps : ∀ {x y}, VT C.c.prog sty x → VT C.c.prog sty y →
        (∀ g ∈ C.c.prog.ownStepProps, C.c.stepPredicate g x y = .ok true) →
        M.StepHolds (bk C.c.prog x) (bk C.c.prog y) := by
      intro x y hx hy h φ hφ
      rw [show M.stepProps = sprops by rw [← hMe]] at hφ
      obtain ⟨g, hg, e⟩ := mapM_get hsprops φ hφ
      rw [hev]
      exact step_lift hC e hx hy (hf2 g (Or.inr hg)) (h g hg)
    -- The states of the lifted model are images of the IR program's.
    obtain ⟨l0, hl0, hne0, hinit0⟩ := hS.init
    have hA0 := hI hl0
    have hR : ∀ s, TypedTLA.Reachable M.InitC M.NextC s →
        ∃ x, VT C.c.prog sty x ∧ bk C.c.prog x = s ∧ IRReach C.c x := by
      intro s hs
      induction hs with
      | init h =>
        obtain ⟨hI', hin⟩ := h
        obtain ⟨x, hx, rfl⟩ := hA0.2.1 _ hI'
        have hvx := (hA0.2.2 x hx).1
        obtain ⟨⟨b, hb⟩, -⟩ := hinit0 x hx
        have e := hStateIn hvx hb
        rw [hin] at e; cases e
        exact ⟨x, hvx, rfl, IRReach.init hl0 hx hb⟩
      | step _ h ih =>
        obtain ⟨x, hvx, rfl, hrx⟩ := ih
        rcases h with ⟨hn, hin⟩ | e
        · obtain ⟨l, hl, loc⟩ := hS.local_ x hrx
          have hA := hN hvx hl
          obtain ⟨y, hy, rfl⟩ := hA.2.1 _ hn
          have hvy := (hA.2.2 y hy).1
          obtain ⟨⟨b, hb⟩, -, -⟩ := loc.steps y hy
          have e := hInModel hvx hvy hb
          rw [hin] at e; cases e
          exact ⟨y, hvy, rfl, IRReach.step hrx hl hy hb⟩
        · exact ⟨x, hvx, e.symm, hrx⟩
    refine ⟨⟨⟨fun φ hφ => ?_, hA0.1, ?_⟩, fun s hs => ?_⟩, fun s hs => ?_⟩
    · rw [show M.assumes = assumes by rw [← hMe]] at hφ
      obtain ⟨g, hg, e⟩ := mapM_get hassumes φ hφ
      rw [hev]
      exact closed_lift hC e (hS.assumes g hg)
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne0
      exact ⟨_, (hA0.2.2 x hx).2⟩
    · obtain ⟨x, hx, rfl⟩ := hA0.2.1 _ hs
      have hvx := (hA0.2.2 x hx).1
      obtain ⟨⟨b, hb⟩, hex⟩ := hinit0 x hx
      refine ⟨by rw [hStateIn hvx hb]; simp, fun h => ?_⟩
      rw [hStateIn hvx hb] at h; cases h
      exact hHolds hvx (hex hb)
    · obtain ⟨x, hvx, rfl, hrx⟩ := hR s hs
      obtain ⟨l, hl, loc⟩ := hS.local_ x hrx
      have hA := hN hvx hl
      refine ⟨hA.1, hHolds hvx loc.holds, fun hd he => ?_, fun s' hs' => ?_⟩
      · have hl0' : l = [] := by
          cases l with
          | nil => rfl
          | cons y ys =>
            have := (hA.2.2 y List.mem_cons_self).2
            rw [he] at this; cases this
        obtain ⟨g, hg, hp⟩ := loc.quiet (by rw [← hd, ← hMe]) hl0'
        exact hTerm hvx hg hp
      · obtain ⟨y, hy, rfl⟩ := hA.2.1 _ hs'
        have hvy := (hA.2.2 y hy).1
        obtain ⟨⟨b, hb⟩, hex, hprops⟩ := loc.steps y hy
        refine ⟨by rw [hInModel hvx hvy hb]; simp, fun h => ?_, fun hne => ?_⟩
        · rw [hInModel hvx hvy hb] at h; cases h
          exact hHolds hvy (hex hb)
        · exact hProps hvx hvy (hprops fun e => hne (by rw [e]))
  · cases hM
