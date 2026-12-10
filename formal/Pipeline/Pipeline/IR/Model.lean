import Pipeline.IR.SimA
import Cert.Spock

/-!
# The lowered model

`lowerModel M N` is a `spock_ir` program for the Typed TLA model `M`, with frames of `N` locals:

* actions 0 and 1 are `init` (no parameter) and `next` (the state in local 0, `self`);
* action `j + 2` is the action of the model's fairness condition `j`, and the program's
  `model.fair` lists the conditions in order, each weak or strong;
* function 0 is the conjunction of the assumptions (closed), function 1 the conjunction of the
  invariants (of the state in local 0). `and` stops at the first `false`, so a conjunction that
  the IR evaluates to `true` evaluated every conjunct to `true`;
* function `j + 2` is the `j`-th of the expressions over `self` given with the model: a
  refinement mapping, or the state predicates of a temporal property.

It is `none` when `lowerE` or `lowerA` rejects a part of the model.

`Lowers M c` is what the checker needs of a context `c` for `M`: the reference evaluator's
`initStates`, `successors` and `predicate` on `c`, when they answer, answer as Typed TLA does on
`M`. `LowersFair M c` adds the fairness actions, read with `runAction`, and `LowersFn f c i` is
the same for a function of the state, read with `callFn` as the certificates read a refinement
mapping. `lowerModel_fair` and `lowerModel_fn` prove them for the lowered program, from `sim_e`
and `sim_a`, once, for every model.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Program Ctx Env Step FnId evalF stepD collect outs runAction maxDepth)
open SpockCert (callFn)

/-- The conjunction of a list of IR expressions, left to right. -/
def conj : List SpockIR.Expr → SpockIR.Expr
  | [] => mk (.bool true)
  | x :: xs => mk (.binary .and x (conj xs))

/-- Lower every expression of a list. -/
def lowerAll (N : Nat) (σ : Scope) : List Expr → Option (List SpockIR.Expr)
  | [] => some []
  | e :: es => do pure ((← lowerE N σ e) :: (← lowerAll N σ es))

/-- A lowered conjunction that the IR finds `true`: every conjunct is `true` in Typed TLA. -/
theorem conj_true {N : Nat} {σ : Scope} {ρ : ValEnv} {env : Env} {c : Ctx} {fuel : Nat}
    (hR : EnvRel N σ ρ env) : ∀ {es : List Expr} {xs : List SpockIR.Expr} {n : Nat},
    lowerAll N σ es = some xs → evalF n c fuel env (conj xs) = .ok (.bool true) →
    ∀ φ ∈ es, eval ρ φ = .ok (.bool true)
  | [], _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | e :: es, xs, n, hl, h => by
    simp only [lowerAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨x, hx, xs', hxs, rfl⟩ := hl
    obtain ⟨m, b, h1, h2⟩ := inv_and h
    cases b with
    | false => cases h2
    | true =>
      obtain ⟨y, h3, hy⟩ := h2
      cases hy
      intro φ hφ
      rcases List.mem_cons.1 hφ with rfl | hφ
      · exact (sim_e _ hx).bool hR h1
      · exact conj_true hR hxs h3 φ hφ

/-- A frame of `N` locals. -/
def frameLocals (N : Nat) : List SpockIR.Local := List.replicate N { name := "", ty := 0 }

/-- The program of a lowered model, with the atom types `sym` permuted, the fairness actions
`fair` (strong or not) and the functions `fns` of the state. Types are not written: the
evaluator reads none here. -/
def program (N : Nat) (assumes : SpockIR.Expr) (init next : Step) (invs : SpockIR.Expr)
    (deadlock : Bool) (sym : List SpockIR.TypeId := []) (fair : List (Bool × Step) := [])
    (fns : List SpockIR.Expr := []) : Program where
  tys := #[]
  types := #[]
  consts := #[]
  fns := (
    { name := "assumptions", params := 0, locals := frameLocals N, ret := 0, body := assumes,
      recursive := false } ::
    { name := "invariants", params := 1, locals := frameLocals N, ret := 0, body := invs,
      recursive := false } ::
    fns.map fun body =>
      { name := "", params := 1, locals := frameLocals N, ret := 0, body, recursive := false }).toArray
  actions := (
    { name := "init", params := 0, locals := frameLocals N, body := init } ::
    { name := "next", params := 1, locals := frameLocals N, body := next } ::
    fair.map fun a => { name := "", params := 1, locals := frameLocals N, body := a.2 }).toArray
  state := 0
  model := {
    name := "lowered", init := 0, next := 1, hidden := [], log := none, assumptions := [0],
    invariants := [1], inductive_ := [], stepProperties := [], constraints := [],
    stepConstraints := [], properties := .null, fairness := .null, symmetry := sym, view := none,
    deadlock := deadlock, terminal := none,
    fair := fair.zipIdx.map fun (a, j) =>
      { action := j + 2, args := [], binders := [], locals := N, strong := a.1, changes := none },
    refinements := [] }

/-- The name Typed TLA models give the state. -/
def selfScope : Scope := [some "self"]

/-- Lower the action of every fairness condition, over `self`. -/
def lowerFair (N : Nat) : List Fair → Option (List (Bool × Step))
  | [] => some []
  | a :: as => do pure ((a.strong, ← lowerA N selfScope a.act) :: (← lowerFair N as))

/-- **The lowering of a model**, with frames of `N` locals, and of the expressions `fns` over
`self`. -/
def lowerModel (M : Model) (N : Nat) (fns : List Expr := []) : Option Program := do
  let as ← lowerAll N [] M.assumes
  let i ← lowerA N [] M.init
  let nx ← lowerA N selfScope M.next
  let is ← lowerAll N selfScope M.invs
  let fs ← lowerFair N M.fairness
  let gs ← lowerAll N selfScope fns
  if 0 < N then pure (program N (conj as) i nx (conj is) M.deadlock [] fs gs) else none

/-- The default bound on the nodes of a model that a verifier lowers. -/
def lowerCap : Nat := 1 <<< 20

/-- The model and the expressions `fns` have at most `cap` nodes, as the trees the lowering
visits (`spendE`). -/
def fitsCap (M : Model) (fns : List Expr) (cap : Nat) : Bool :=
  ((((((spendEs M.assumes cap).bind (spendA M.init)).bind (spendA M.next)).bind
    (spendEs M.invs)).bind (spendAs (M.fairness.map (·.act)))).bind (spendEs fns)).isSome

/-- `lowerModel` on a model of at most `cap` nodes. A larger one is rejected before it is
visited: an elaborated model that unrolls a recursive function shares subterms, and its tree
can be too large to lower. -/
def lowerWithin (M : Model) (N : Nat) (fns : List Expr := []) (cap : Nat := lowerCap) :
    Option Program :=
  if fitsCap M fns cap then lowerModel M N fns else none

theorem lowerWithin_some {M : Model} {N cap : Nat} {fns : List Expr} {P : Program}
    (h : lowerWithin M N fns cap = some P) : lowerModel M N fns = some P := by
  unfold lowerWithin at h
  split at h
  · exact h
  · cases h

/-- The context of a program without constants. -/
def ctxOf (P : Program) : Ctx := { prog := P, consts := #[] }

/-- The value of the closed function `f` (an assumption). -/
def closedPred (c : Ctx) (f : FnId) : SpockIR.M Bool := do
  let some fn := c.prog.fns[f]? | SpockIR.unsup s!"no function {f}"
  (← SpockIR.eval c SpockIR.maxDepth (Env.new fn.locals.length) fn.body).asBool

/-- **What the checker needs of a context `c` for the model `M`.** -/
structure Lowers (M : Model) (c : Ctx) : Prop where
  assumes : (∀ f ∈ c.prog.model.assumptions, closedPred c f = .ok true) →
    ∀ φ ∈ M.assumes, eval (fun _ => none) φ = .ok (.bool true)
  init : ∀ {l}, c.initStates = .ok l → Listed (evalAction (fun _ => none) M.init) l
  next : ∀ {s l}, Canon s → c.successors (enc s) = .ok l →
    Listed (evalAction (Model.env s) M.next) l
  invs : ∀ {s}, Canon s → (∀ f ∈ c.prog.model.invariants, c.predicate f (enc s) = .ok true) →
    M.Holds s
  deadlock : c.prog.model.deadlock = M.deadlock

/-- **What the liveness and refinement checks need of a context `c` for `M`**, besides `Lowers`:
the program's fairness entries are the model's conditions, in order, and the action of each,
when it answers, answers as the model's does. -/
structure LowersFair (M : Model) (c : Ctx) : Prop where
  lowers : Lowers M c
  length : c.prog.model.fair.length = M.fairness.length
  fair : ∀ (j : Nat) (a : Fair) (o : SpockIR.Fairness), M.fairness[j]? = some a →
    c.prog.model.fair[j]? = some o → o.strong = a.strong ∧
      ∀ {s l}, Canon s → runAction c maxDepth o.action [enc s] = .ok l →
        Listed (evalAction (Model.env s) a.act) l

/-- Function `i` of `c`, when it answers, answers as the expression `f` over `self` does. -/
def LowersFn (f : Expr) (c : Ctx) (i : FnId) : Prop :=
  ∀ {s w}, Canon s → callFn c i [enc s] = .ok w →
    ∃ v, eval (Model.env s) f = .ok v ∧ Canon v ∧ enc v = w

theorem lowerAll_get {N : Nat} {σ : Scope} : ∀ {es : List Expr} {xs : List SpockIR.Expr},
    lowerAll N σ es = some xs → ∀ (j : Nat) e, es[j]? = some e →
      ∃ x, xs[j]? = some x ∧ lowerE N σ e = some x
  | [], _, _ => fun j e h => by simp at h
  | e :: es, xs, hl => by
    simp only [lowerAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨x, hx, xs', hxs, rfl⟩ := hl
    intro j e' h
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact ⟨x, rfl, h ▸ hx⟩
    | succ j => simpa using lowerAll_get hxs j e' (by simpa using h)

theorem lowerFair_get {N : Nat} : ∀ {as : List Fair} {fs : List (Bool × Step)},
    lowerFair N as = some fs → fs.length = as.length ∧ ∀ (j : Nat) a, as[j]? = some a →
      ∃ st, fs[j]? = some (a.strong, st) ∧ lowerA N selfScope a.act = some st
  | [], _, h => by cases h; exact ⟨rfl, fun j a h => by simp at h⟩
  | a :: as, fs, hl => by
    simp only [lowerFair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨st, hst, fs', hfs, rfl⟩ := hl
    obtain ⟨h1, h2⟩ := lowerFair_get hfs
    refine ⟨by simp [h1], fun j a' h => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; exact ⟨st, rfl, hst⟩
    | succ j => simpa using h2 j a' (by simpa using h)

section program
variable {N : Nat} {as is : SpockIR.Expr} {i nx : Step} {d : Bool} {sym : List SpockIR.TypeId}
  {ks : Array SpockIR.Val} {fair : List (Bool × Step)} {fns : List SpockIR.Expr}

/-- A context of a lowered program, with constants `ks`. -/
local notation "cP" => Ctx.mk (program N as i nx is d sym fair fns) ks

theorem initStates_program :
    Ctx.initStates cP = collect (outs (stepD (SpockIR.sem cP SpockIR.maxDepth) (Env.new N) i)) := by
  simp [Ctx.initStates, SpockIR.runAction, SpockIR.actionProg, SpockIR.actionD, program,
    frameLocals, Env.ofArgs]

theorem successors_program (hN : 0 < N) (x : SpockIR.Val) :
    Ctx.successors cP x =
      collect (outs (stepD (SpockIR.sem cP SpockIR.maxDepth) ((Env.new N).put 0 x) nx)) := by
  have : ¬ 1 > N := by omega
  simp [Ctx.successors, SpockIR.runAction, SpockIR.actionProg, SpockIR.actionD, program,
    frameLocals, Env.ofArgs, this]

theorem predicate_program (x : SpockIR.Val) :
    Ctx.predicate cP 1 x =
      (evalF SpockIR.budget cP SpockIR.maxDepth ((Env.new N).put 0 x) is >>=
        SpockIR.Val.asBool) := by
  simp [Ctx.predicate, SpockIR.eval, program, frameLocals]

theorem closedPred_program :
    closedPred cP 0 =
      (evalF SpockIR.budget cP SpockIR.maxDepth (Env.new N) as >>= SpockIR.Val.asBool) := by
  simp [closedPred, SpockIR.eval, program, frameLocals]

/-- The successors by the action of fairness condition `j`. -/
theorem runAction_program (hN : 0 < N) {j : Nat} {a : Bool × Step} (h : fair[j]? = some a)
    (x : SpockIR.Val) :
    runAction cP maxDepth (j + 2) [x] =
      collect (outs (stepD (SpockIR.sem cP maxDepth) ((Env.new N).put 0 x) a.2)) := by
  have : ¬ 1 > N := by omega
  simp [runAction, SpockIR.actionProg, SpockIR.actionD, program, frameLocals, Env.ofArgs, h, this]

/-- The value of function `j + 2` of a state. -/
theorem callFn_program (hN : 0 < N) {j : Nat} {e : SpockIR.Expr} (h : fns[j]? = some e)
    (x : SpockIR.Val) :
    callFn cP (j + 2) [x] = evalF SpockIR.budget cP maxDepth ((Env.new N).put 0 x) e := by
  have : ¬ 1 > N := by omega
  simp [callFn, SpockIR.eval, program, frameLocals, h, this]

theorem fair_program : (program N as i nx is d sym fair fns).model.fair.length = fair.length := by
  simp [program]

theorem fair_program_get {j : Nat} {o : SpockIR.Fairness}
    (h : (program N as i nx is d sym fair fns).model.fair[j]? = some o) :
    ∃ a, fair[j]? = some a ∧ o.strong = a.1 ∧ o.action = j + 2 := by
  simp only [program, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := h
  exact ⟨a, ha, rfl, by simp⟩

end program

/-- A state, bound to `self`, in a fresh frame. -/
theorem envRel_self {N : Nat} (hN : 0 < N) {s : Val} (hs : Canon s) :
    EnvRel N selfScope (Model.env s) ((Env.new N).put 0 (enc s)) :=
  (EnvRel.empty N).put_fresh hN "self" hs

/-- **The lowered program answers as the model does**, its fairness actions included. -/
theorem lowerModel_fair {M : Model} {N : Nat} {fns : List Expr} {P : Program}
    (h : lowerModel M N fns = some P) : LowersFair M (ctxOf P) := by
  simp only [lowerModel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨as, has, i, hi, nx, hnx, is, his, fs, hfs, gs, hgs, h⟩ := h
  split at h
  · next hN =>
    cases h
    unfold ctxOf
    refine ⟨⟨fun h => ?_, fun {l} h => ?_, fun {s l} hs h => ?_, fun {s} hs h => ?_, rfl⟩,
      by rw [fair_program, (lowerFair_get hfs).1], fun j a o ha ho => ?_⟩
    · have h0 := h 0 (by simp [program])
      rw [closedPred_program] at h0
      obtain ⟨w, hw, hb⟩ := bind_ok.1 h0
      cases asBool_ok.1 hb
      exact conj_true (EnvRel.empty N) has hw
    · rw [initStates_program] at h
      exact sim_a hi (EnvRel.empty N) h
    · rw [successors_program hN] at h
      exact sim_a hnx (envRel_self hN hs) h
    · have h1 := h 1 (by simp [program])
      rw [predicate_program] at h1
      obtain ⟨w, hw, hb⟩ := bind_ok.1 h1
      cases asBool_ok.1 hb
      exact conj_true (envRel_self hN hs) his hw
    · obtain ⟨b, hb, hstr, hact⟩ := fair_program_get ho
      obtain ⟨st, hst, hl⟩ := (lowerFair_get hfs).2 j a ha
      cases hb.symm.trans hst
      refine ⟨hstr, fun {s l} hs h => ?_⟩
      rw [hact, runAction_program hN hst] at h
      exact sim_a hl (envRel_self hN hs) h
  · cases h

/-- **The lowered program answers as the model does.** -/
theorem lowerModel_lowers {M : Model} {N : Nat} {fns : List Expr} {P : Program}
    (h : lowerModel M N fns = some P) : Lowers M (ctxOf P) := (lowerModel_fair h).lowers

/-- **Function `j + 2` of the lowered program answers as the `j`-th expression does.** -/
theorem lowerModel_fn {M : Model} {N : Nat} {fns : List Expr} {P : Program}
    (h : lowerModel M N fns = some P) {j : Nat} {f : Expr} (hj : fns[j]? = some f) :
    LowersFn f (ctxOf P) (j + 2) := by
  simp only [lowerModel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨as, -, i, -, nx, -, is, -, fs, -, gs, hgs, h⟩ := h
  split at h
  · next hN =>
    cases h
    obtain ⟨x, hx, hl⟩ := lowerAll_get hgs j f hj
    intro s w hs hw
    unfold ctxOf at hw
    rw [callFn_program hN hx] at hw
    exact sim_e f hl _ _ _ _ _ _ (envRel_self hN hs) hw
  · cases h

end Pipeline.IR
