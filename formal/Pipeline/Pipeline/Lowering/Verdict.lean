import Pipeline.Lowering.LiftS
import Pipeline.Lowering.Types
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
  if h : constsOkB c = true then some ⟨c, constsOk_of h⟩ else none

/-! ### The lifted model -/

/-- The state's variable, as `Model.env` binds it. -/
def selfVar : Var := "self"

/-- A function of the model over `sc`, lifted. -/
def liftFnP (C : Cx) (f : Nat) (sc : Scope) (g : FnId) : Option TypedTLA.Expr := do
  let fn ← C.c.prog.fns[g]?
  liftP C f 0 fn.locals.length sc fn.body

/-- Function `g` exists and has a local for its argument. -/
def hasFrame (C : Cx) (g : FnId) : Bool :=
  match C.c.prog.fns[g]? with
  | some fn => decide (0 < fn.locals.length)
  | none => false

/-- The type of the state: the type expression naming the state's definition. -/
def stateTy (P : SpockIR.Program) : TyId :=
  (P.tys.toList.findIdx? fun t => match t with
    | .defn d => d == P.state
    | _ => false).getD 0

/-- **The lift of an IR program**; `f` bounds the lift's recursion. The first invariant, if
any, is the state's declared types (`tyOkT`). -/
def liftModel (C : Cx) (f : Nat) : Option Model := do
  let m := C.c.prog.model
  let sty := stateTy C.c.prog
  let types ← tyOkT C f sty (.var selfVar)
  let ia ← C.c.prog.actions[m.init]?
  let na ← C.c.prog.actions[m.next]?
  let init ← liftS C f 0 ia.locals [] [] .ret sty ia.body
  let next ← liftS C f 0 na.locals [(0, selfVar, sty)] [] .ret sty na.body
  let invs ← m.invariants.mapM (liftFnP C f [(0, selfVar, sty)])
  let assumes ← m.assumptions.mapM (liftFnP C f [])
  if ia.params == 0 && na.params == 1 && decide (0 < na.locals.length) &&
      m.invariants.all (hasFrame C) then
    some { assumes, init, next, invs := types.toList ++ invs, deadlock := m.deadlock, cfg := cfgE }
  else none

/-! ### The IR's verdict -/

/-- The states the IR program reaches. -/
inductive IRReach (c : Ctx) : IVal → Prop
  | init {l : List IVal} {x : IVal} : c.initStates = .ok l → x ∈ l → IRReach c x
  | step {x y : IVal} {l : List IVal} : IRReach c x → c.successors x = .ok l → y ∈ l →
      IRReach c y

/-- **The IR program's safety verdict**, in the IR's semantics, with spock's check of the
declared types (RFD0001) at every reachable state. -/
structure IRSafe (c : Ctx) : Prop where
  types : ∀ x, IRReach c x → InTy c (stateTy c.prog) x
  assumes : ∀ f ∈ c.prog.model.assumptions, closedPred c f = .ok true
  init : ∃ l, c.initStates = .ok l ∧ l ≠ []
  local_ : ∀ x, IRReach c x → ∃ l, c.successors x = .ok l ∧
    (∀ f ∈ c.prog.model.invariants, c.predicate f x = .ok true) ∧
    (c.prog.model.deadlock = true → l ≠ [])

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

/-- An action's successors, read through its lift: `ls` is its frame and `sc` its arguments'
scope. -/
theorem agree_action {a : SpockIR.ActionId} {act : SpockIR.Action} {args : List IVal}
    {sc : Scope} {sty : TyId} {f : Nat} {ta : Action} {ρ : ValEnv} {l : List IVal}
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
    _ _ ρ _ (fun _ _ _ _ _ => trivial) (hR h1 h2) trivial kspec_ret hne (fun _ _ => trivial)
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

/-- A function of one state, read through its lift. -/
theorem pred_lift {sty : TyId} {f : Nat} {g : FnId} {t : TypedTLA.Expr} {x : IVal}
    (hl : liftFnP C f [(0, selfVar, sty)] g = some t) (hx : VT C.c.prog sty x)
    (hn : hasFrame C g = true)
    (h : C.c.predicate g x = .ok true) :
    evalM cfgE .empty (Model.env (bk C.c.prog x)) t = .ok (.bool true) := by
  simp only [liftFnP, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨fn, hfn, hl⟩ := hl
  simp only [hasFrame, hfn, decide_eq_true_eq] at hn
  simp only [SpockIR.Ctx.predicate, hfn, bind_ok] at h
  obtain ⟨w, hw, hb⟩ := h
  have hR : Rel C fn.locals.length [(0, selfVar, sty)] (Model.env (bk C.c.prog x))
      ((Env.new fn.locals.length).put 0 x) :=
    rel_self hx (by simp [SpockIR.Env.put, SpockIR.Env.new])
      (by simp [SpockIR.Env.put, SpockIR.Env.new, Array.set!, hn])
  obtain ⟨e1, -⟩ := liftP_sound _ _ _ _ _ _ hl _ _ .empty _ _ w hR hw
  rw [e1, Pipeline.IR.asBool_ok.1 hb]
  rfl

/-- A closed function, read through its lift. -/
theorem closed_lift {f : Nat} {g : FnId} {t : TypedTLA.Expr}
    (hl : liftFnP C f [] g = some t) (h : closedPred C.c g = .ok true) :
    evalM cfgE .empty (fun _ => none) t = .ok (.bool true) := by
  simp only [liftFnP, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨fn, hfn, hl⟩ := hl
  simp only [closedPred, hfn, bind_ok] at h
  obtain ⟨w, hw, hb⟩ := h
  have hR : Rel C fn.locals.length [] (fun _ => none) (Env.new fn.locals.length) :=
    ⟨by simp [SpockIR.Env.new], fun _ _ _ h => by simp at h⟩
  obtain ⟨e1, -⟩ := liftP_sound _ _ _ _ _ _ hl _ _ .empty _ _ w hR hw
  rw [e1, Pipeline.IR.asBool_ok.1 hb]
  rfl

/-- **When the lift answers, the IR program's verdict is the lifted model's.** -/
theorem lifted_safe {f : Nat} {M : Model} (hM : liftModel C f = some M)
    (hS : IRSafe C.c) : Safe M := by
  simp only [liftModel, Option.bind_eq_bind, Option.bind_eq_some_iff] at hM
  obtain ⟨types, htypes, ia, hia, na, hna, init, hinit, next, hnext, invs, hinvs, assumes,
    hassumes, hM⟩ := hM
  generalize hsty : stateTy C.c.prog = sty at *
  split at hM
  · next hc =>
    cases hM
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hi0, hn1⟩, hnl⟩, hfl⟩ := hc
    -- `init`, through its lift.
    have hI : ∀ {l}, C.c.initStates = .ok l → AgreeV C (· ∈ l) (evalActionM cfgE (fun _ => none) init) sty :=
      fun h => agree_action hia hinit (fun h1 _ => ⟨by
        simp [(ofArgs_rel (vals := ([] : List IVal)) (n := ia.locals.length) (by simp)).1],
        fun _ _ _ h => by simp at h⟩) h
    -- `next`, through its lift, at a state `x`.
    have hN : ∀ {x l}, VT C.c.prog sty x → C.c.successors x = .ok l →
        AgreeV C (· ∈ l) (evalActionM cfgE (Model.env (bk C.c.prog x)) next) sty := by
      intro x l hx h
      refine agree_action hna hnext (fun _ _ => ?_) h
      obtain ⟨h1, h2⟩ := ofArgs_rel (vals := [x]) (n := na.locals.length) (by simp; omega)
      exact rel_self hx h1 (by simpa using h2 0 (by simp))
    let r : Rep { assumes, init, next, invs := types.toList ++ invs, deadlock := C.c.prog.model.deadlock, cfg := cfgE }
        IVal :=
      { R := fun s x => VT C.c.prog sty x ∧ bk C.c.prog x = s
        T := IRReach C.c
        checks := fun _ => True
        global := by
          obtain ⟨l, hl, hne⟩ := hS.init
          have ha := hI hl
          refine ⟨fun φ hφ => ?_, ha.1, ?_⟩
          · obtain ⟨g, hg, e⟩ := mapM_get hassumes φ hφ
            exact closed_lift e (hS.assumes g hg)
          · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
            exact ⟨_, (ha.2.2 x hx).2⟩
        init := fun s hs => by
          obtain ⟨l, hl, -⟩ := hS.init
          obtain ⟨x, hx, rfl⟩ := (hI hl).2.1 s hs
          exact ⟨x, ⟨((hI hl).2.2 x hx).1, rfl⟩, IRReach.init hl hx⟩
        local_ := fun s x ⟨hx, hs⟩ hT _ => by
          subst hs
          obtain ⟨l, hl, hinv, hdead⟩ := hS.local_ x hT
          have hn := hN hx hl
          refine ⟨hn.1, fun φ hφ => ?_, fun hd => ?_⟩
          · rcases List.mem_append.1 hφ with hφ | hφ
            · cases types with
              | none => simp at hφ
              | some τ =>
                simp only [Option.toList_some, List.mem_singleton] at hφ; subst hφ
                exact tyOkT_sound f htypes hx (hsty ▸ hS.types x hT)
                  (by simp [evalM, Model.env, TypedTLA.ValEnv.extend, selfVar])
            · obtain ⟨g, hg, e⟩ := mapM_get hinvs φ hφ
              exact pred_lift e hx (hfl g hg) (hinv g hg)
          · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hdead hd)
            exact List.ne_nil_of_mem (hn.2.2 y hy).2
        step := fun s x s' ⟨hx, hs⟩ hT _ hst => by
          subst hs
          obtain ⟨l, hl, -⟩ := hS.local_ x hT
          obtain ⟨y, hy, rfl⟩ := (hN hx hl).2.1 s' hst
          exact ⟨y, ⟨((hN hx hl).2.2 y hy).1, rfl⟩, IRReach.step hT hl hy⟩ }
    exact rep_sound r fun _ _ => trivial
  · cases hM

end Pipeline.Lowering
