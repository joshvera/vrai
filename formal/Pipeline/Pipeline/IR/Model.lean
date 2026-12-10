import Pipeline.IR.SimA

/-!
# The lowered model

`lowerModel M N` is a `spock_ir` program for the Typed TLA model `M`, with frames of `N` locals:

* actions 0 and 1 are `init` (no parameter) and `next` (the state in local 0, `self`);
* function 0 is the conjunction of the assumptions (closed), function 1 the conjunction of the
  invariants (of the state in local 0). `and` stops at the first `false`, so a conjunction that
  the IR evaluates to `true` evaluated every conjunct to `true`.

It is `none` when `lowerE` or `lowerA` rejects a part of the model, and when the model is not
`Model.plain`: constraints, step properties and a terminal predicate are not lowered (M10), so
the IR route gives no verdict about a model that has them.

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
def lowerAll (N : Nat) (T : RecTable) (σ : Scope) : List Expr → Option (List SpockIR.Expr)
  | [] => some []
  | e :: es => do pure ((← lowerE N T [] σ e) :: (← lowerAll N T σ es))

/-- A lowered conjunction that the IR finds `true`: every conjunct is `true` in Typed TLA. -/
theorem conj_true {cfg : Cfg} {T : RecTable} {N : Nat} {σ : Scope} {ρ : ValEnv} {env : Env}
    {c : Ctx} {fuel : Nat} (hR : Rel cfg T [] N σ c fuel .empty ρ env) :
    ∀ {es : List Expr} {xs : List SpockIR.Expr} {n : Nat},
    lowerAll N T σ es = some xs → evalF n c fuel env (conj xs) = .ok (.bool true) →
    ∀ φ ∈ es, evalM cfg .empty ρ φ = .ok (.bool true)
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

/-- The IR functions of the table's entries from `k` on: each body lowered with the function
itself and its parameter in scope. -/
def lowerFns (N : Nat) (T : RecTable) : Nat → RecTable → Option (List SpockIR.Function)
  | _, [] => some []
  | k, (f, x, body) :: rest => do
    let fb ← lowerE N T [(f, fnBase + k)] [some x] body
    pure ({ name := f, params := 1, locals := frameLocals N, ret := 0, body := fb,
            recursive := true } :: (← lowerFns N T (k + 1) rest))

theorem lowerFns_get {N : Nat} {T : RecTable} : ∀ {rest : RecTable} {k : Nat}
    {fs : List SpockIR.Function}, lowerFns N T k rest = some fs →
    ∀ (i : Nat) (f x : Var) (body : Expr), rest[i]? = some (f, x, body) →
      ∃ fn fb, fs[i]? = some fn ∧ fn.recursive = true ∧ fn.locals.length = N ∧ fn.body = fb ∧
        lowerE N T [(f, fnBase + (k + i))] [some x] body = some fb
  | [], _, _, _, i, _, _, _, h => by simp at h
  | (g, y, b) :: rest, k, fs, hl, i, f, x, body, h => by
    simp only [lowerFns, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨fb, hfb, fs', hfs, rfl⟩ := hl
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, fb, rfl, rfl, by simp [frameLocals], rfl, hfb⟩
    | succ i =>
      obtain ⟨fn, fb', h1, h2, h3, h4, h5⟩ := lowerFns_get hfs i f x body (by simpa using h)
      exact ⟨fn, fb', by simpa using h1, h2, h3, h4, by rw [← h5]; congr 4; omega⟩

/-- The program of a lowered model, with the atom types `sym` permuted and the recursive
functions `recs` from function `fnBase` on. Types are not written: the evaluator reads none
here. -/
def program (N : Nat) (assumes : SpockIR.Expr) (init next : Step) (invs : SpockIR.Expr)
    (deadlock : Bool) (sym : List SpockIR.TypeId := []) (recs : List SpockIR.Function := []) :
    Program where
  tys := #[]
  types := #[]
  consts := #[]
  fns := #[
    { name := "assumptions", params := 0, locals := frameLocals N, ret := 0, body := assumes,
      recursive := false },
    { name := "invariants", params := 1, locals := frameLocals N, ret := 0, body := invs,
      recursive := false }] ++ recs.toArray
  actions := #[
    { name := "init", params := 0, locals := frameLocals N, body := init },
    { name := "next", params := 1, locals := frameLocals N, body := next }]
  state := 0
  model := {
    name := "lowered", init := 0, next := 1, hidden := [], log := none, assumptions := [0],
    invariants := [1], inductive_ := [], stepProperties := [], constraints := [],
    stepConstraints := [], properties := .null, fairness := .null, symmetry := sym, view := none,
    deadlock := deadlock, terminal := none, fair := [], refinements := [] }

/-- The name Typed TLA models give the state. -/
def selfScope : Scope := [some "self"]

/-- The recursive functions of a model, each once. -/
def tableOf (M : Model) : RecTable :=
  ((M.assumes ++ M.invs).flatMap recsE ++ recsA M.init ++ recsA M.next).eraseDups

/-- **The lowering of a model**, with frames of `N` locals. -/
def lowerModel (M : Model) (N : Nat) : Option Program := do
  let T := tableOf M
  let recs ← lowerFns N T 0 T
  let as ← lowerAll N T [] M.assumes
  let i ← lowerA N T [] M.init
  let nx ← lowerA N T selfScope M.next
  let is ← lowerAll N T selfScope M.invs
  if 0 < N ∧ M.plain = true ∧ (T = [] ∨ SpockIR.maxDepth ≤ M.cfg.fuel) then
    pure (program N (conj as) i nx (conj is) M.deadlock [] recs)
  else none

/-- The context of a program without constants. -/
def ctxOf (P : Program) : Ctx := { prog := P, consts := #[] }

/-- The value of the closed function `f` (an assumption). -/
def closedPred (c : Ctx) (f : FnId) : SpockIR.M Bool := do
  let some fn := c.prog.fns[f]? | SpockIR.unsup s!"no function {f}"
  (← SpockIR.eval c SpockIR.maxDepth (Env.new fn.locals.length) fn.body).asBool

/-- **What the checker needs of a context `c` for the model `M`.** -/
structure Lowers (M : Model) (c : Ctx) : Prop where
  assumes : (∀ f ∈ c.prog.model.assumptions, closedPred c f = .ok true) →
    ∀ φ ∈ M.assumes, M.ev (fun _ => none) φ = .ok (.bool true)
  init : ∀ {l}, c.initStates = .ok l → Listed (M.evA (fun _ => none) M.init) l
  next : ∀ {s l}, Canon s → c.successors (enc s) = .ok l →
    Listed (M.evA (Model.env s) M.next) l
  invs : ∀ {s}, Canon s → (∀ f ∈ c.prog.model.invariants, c.predicate f (enc s) = .ok true) →
    M.Holds s
  deadlock : c.prog.model.deadlock = M.deadlock

section program
variable {N : Nat} {as is : SpockIR.Expr} {i nx : Step} {d : Bool} {sym : List SpockIR.TypeId}
  {ks : Array SpockIR.Val} {recs : List SpockIR.Function}

/-- A context of a lowered program, with constants `ks`. -/
local notation "cP" => Ctx.mk (program N as i nx is d sym recs) ks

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

/-- The lowered table is in the program. -/
theorem tableIn_program {T : RecTable} (hN : 0 < N) (h : lowerFns N T 0 T = some recs) :
    TableIn N T cP := by
  intro k f x body hk
  obtain ⟨fn, fb, h1, h2, h3, h4, h5⟩ := lowerFns_get h k f x body hk
  refine ⟨fn, fb, ?_, h2, h3, hN, h4, by simpa using h5⟩
  have e : 2 + k = k + 2 := by omega
  simp [program, fnBase, e, h1]

end program

/-- An empty table is in every context. -/
theorem tableIn_nil {N : Nat} {c : Ctx} : TableIn N [] c := fun _ _ _ _ h => by simp at h

/-- A state, bound to `self`, in a fresh frame. -/
theorem envRel_self {N : Nat} (hN : 0 < N) {s : Val} (hs : Canon s) :
    EnvRel N selfScope (Model.env s) ((Env.new N).put 0 (enc s)) :=
  (EnvRel.empty N).put_fresh hN "self" hs

/-- **The lowered program answers as the model does.** -/
theorem lowerModel_lowers {M : Model} {N : Nat} {P : Program} (h : lowerModel M N = some P) :
    Lowers M (ctxOf P) := by
  simp only [lowerModel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨recs, hrecs, as, has, i, hi, nx, hnx, is, his, h⟩ := h
  split at h
  · next hc =>
    obtain ⟨hN, -, hd⟩ := hc
    cases h
    unfold ctxOf
    have rel : ∀ {σ : Scope} {ρ : ValEnv} {env : Env}, EnvRel N σ ρ env →
        Rel M.cfg (tableOf M) [] N σ
          ⟨program N (conj as) i nx (conj is) M.deadlock [] recs, #[]⟩ SpockIR.maxDepth
          .empty ρ env :=
      fun hR => Rel.ofEnv hR (tableIn_program hN hrecs) hd
    refine ⟨fun h => ?_, fun {l} h => ?_, fun {s l} hs h => ?_, fun {s} hs h => ?_, rfl⟩
    · have h0 := h 0 (by simp [program])
      rw [closedPred_program] at h0
      obtain ⟨w, hw, hb⟩ := bind_ok.1 h0
      cases asBool_ok.1 hb
      exact conj_true (rel (EnvRel.empty N)) has hw
    · rw [initStates_program] at h
      exact sim_a hi (rel (EnvRel.empty N)) h
    · rw [successors_program hN] at h
      exact sim_a hnx (rel (envRel_self hN hs)) h
    · have h1 := h 1 (by simp [program])
      rw [predicate_program] at h1
      obtain ⟨w, hw, hb⟩ := bind_ok.1 h1
      cases asBool_ok.1 hb
      exact conj_true (rel (envRel_self hN hs)) his hw
  · cases h

end Pipeline.IR
