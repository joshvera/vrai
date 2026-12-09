import Pipeline.IR.SimA

/-!
# The lowered model

`lowerModel M N` is a `spock_ir` program for the Typed TLA model `M`, with frames of `N` locals:

* actions 0 and 1 are `init` (no parameter) and `next` (the state in local 0, `self`);
* function 0 is the conjunction of the assumptions (closed), function 1 the conjunction of the
  invariants (of the state in local 0). `and` stops at the first `false`, so a conjunction that
  the IR evaluates to `true` evaluated every conjunct to `true`.

It is `none` when `lowerE` or `lowerA` rejects a part of the model.

`Lowers M c` is what the checker needs of a context `c` for `M`: the reference evaluator's
`initStates`, `successors` and `predicate` on `c`, when they answer, answer as Typed TLA does on
`M`. `lowerModel_lowers` proves it for the lowered program, from `sim_e` and `sim_a`. It is
proved once, for every model.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Program Ctx Env Step FnId evalF stepD collect outs)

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

/-- The program of a lowered model. Types are not written: the evaluator reads none here. -/
def program (N : Nat) (assumes : SpockIR.Expr) (init next : Step) (invs : SpockIR.Expr)
    (deadlock : Bool) : Program where
  tys := #[]
  types := #[]
  consts := #[]
  fns := #[
    { name := "assumptions", params := 0, locals := frameLocals N, ret := 0, body := assumes,
      recursive := false },
    { name := "invariants", params := 1, locals := frameLocals N, ret := 0, body := invs,
      recursive := false }]
  actions := #[
    { name := "init", params := 0, locals := frameLocals N, body := init },
    { name := "next", params := 1, locals := frameLocals N, body := next }]
  state := 0
  model := {
    name := "lowered", init := 0, next := 1, hidden := [], log := none, assumptions := [0],
    invariants := [1], inductive_ := [], stepProperties := [], constraints := [],
    stepConstraints := [], properties := .null, fairness := .null, symmetry := [], view := none,
    deadlock := deadlock, terminal := none, fair := [], refinements := [] }

/-- The name Typed TLA models give the state. -/
def selfScope : Scope := [some "self"]

/-- **The lowering of a model**, with frames of `N` locals. -/
def lowerModel (M : Model) (N : Nat) : Option Program := do
  let as ← lowerAll N [] M.assumes
  let i ← lowerA N [] M.init
  let nx ← lowerA N selfScope M.next
  let is ← lowerAll N selfScope M.invs
  if 0 < N then pure (program N (conj as) i nx (conj is) M.deadlock) else none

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

section program
variable {N : Nat} {as is : SpockIR.Expr} {i nx : Step} {d : Bool}

theorem initStates_program :
    (ctxOf (program N as i nx is d)).initStates =
      collect (outs (stepD (SpockIR.sem (ctxOf (program N as i nx is d)) SpockIR.maxDepth)
        (Env.new N) i)) := by
  simp [Ctx.initStates, SpockIR.runAction, SpockIR.actionProg, SpockIR.actionD, ctxOf, program,
    frameLocals, Env.ofArgs]

theorem successors_program (hN : 0 < N) (x : SpockIR.Val) :
    (ctxOf (program N as i nx is d)).successors x =
      collect (outs (stepD (SpockIR.sem (ctxOf (program N as i nx is d)) SpockIR.maxDepth)
        ((Env.new N).put 0 x) nx)) := by
  have : ¬ 1 > N := by omega
  simp [Ctx.successors, SpockIR.runAction, SpockIR.actionProg, SpockIR.actionD, ctxOf, program,
    frameLocals, Env.ofArgs, this]

theorem predicate_program (x : SpockIR.Val) :
    (ctxOf (program N as i nx is d)).predicate 1 x =
      (evalF SpockIR.budget (ctxOf (program N as i nx is d)) SpockIR.maxDepth
        ((Env.new N).put 0 x) is >>= SpockIR.Val.asBool) := by
  simp [Ctx.predicate, SpockIR.eval, ctxOf, program, frameLocals]

theorem closedPred_program :
    closedPred (ctxOf (program N as i nx is d)) 0 =
      (evalF SpockIR.budget (ctxOf (program N as i nx is d)) SpockIR.maxDepth (Env.new N) as >>=
        SpockIR.Val.asBool) := by
  simp [closedPred, SpockIR.eval, ctxOf, program, frameLocals]

end program

/-- A state, bound to `self`, in a fresh frame. -/
theorem envRel_self {N : Nat} (hN : 0 < N) {s : Val} (hs : Canon s) :
    EnvRel N selfScope (Model.env s) ((Env.new N).put 0 (enc s)) :=
  (EnvRel.empty N).put_fresh hN "self" hs

/-- **The lowered program answers as the model does.** -/
theorem lowerModel_lowers {M : Model} {N : Nat} {P : Program} (h : lowerModel M N = some P) :
    Lowers M (ctxOf P) := by
  simp only [lowerModel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨as, has, i, hi, nx, hnx, is, his, h⟩ := h
  split at h
  · next hN =>
    cases h
    refine ⟨fun h => ?_, fun {l} h => ?_, fun {s l} hs h => ?_, fun {s} hs h => ?_, rfl⟩
    · have h0 := h 0 (by simp [ctxOf, program])
      rw [closedPred_program] at h0
      obtain ⟨w, hw, hb⟩ := bind_ok.1 h0
      cases asBool_ok.1 hb
      exact conj_true (EnvRel.empty N) has hw
    · rw [initStates_program] at h
      exact sim_a hi (EnvRel.empty N) h
    · rw [successors_program hN] at h
      exact sim_a hnx (envRel_self hN hs) h
    · have h1 := h 1 (by simp [ctxOf, program])
      rw [predicate_program] at h1
      obtain ⟨w, hw, hb⟩ := bind_ok.1 h1
      cases asBool_ok.1 hb
      exact conj_true (envRel_self hN hs) his hw
  · cases h

end Pipeline.IR
