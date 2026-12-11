import Pipeline.Lowering.Back
import Pipeline.Lowering.TyEqv
import Pipeline.Lowering.Quote
import Pipeline.IR.Inv

/-!
# The lift of IR expressions, rule by rule (F0020, L3)

The lowering check reads each IR expression spock wrote as a Typed TLA expression (`liftE`,
`Pipeline/Lowering/Lift.lean`). This file states what the reading must satisfy and proves it
for each rule the lift uses.

`Sim C N sc e t`: whenever the IR evaluates `e` to `w` in a frame related to a Typed TLA
environment, Typed TLA evaluates `t` to `bk w` under `elabCfg`, and `w` has `e`'s declared type.
Only that direction: an IR error is not a verdict, and the IR answering is what a verdict of
spock's rests on.

`Rel` relates a frame of `N` locals to an environment through the scope `sc`: each local in
scope holds a value of its type whose image is its variable's value. The variables of a scope
need not be distinct from other names: the lift checks, where it binds a variable, that no
other local of the scope has it.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg)
open Pipeline.Surface (tupV payloadV injectV)
open SpockIR (Ctx Env LocalId evalF evalsF TyId Program)
open Pipeline.IR (inv_bool inv_int inv_atom inv_const inv_local inv_not inv_and inv_or
  inv_implies inv_binary inv_ite inv_let evalF_zero evalsF_zero bind_ok pure_ok throw_ok
  unsup_ok undef_ok)

/-- The IR's expressions carry their type. -/
def tyOf : SpockIR.Expr → TyId
  | .mk _ t => t

/-- The evaluator reads no type: an expression's value is that of its kind. -/
theorem evalF_ty {n : Nat} {c : Ctx} {fuel : Nat} {env : Env} {k : SpockIR.ExprKind}
    {ty : TyId} : evalF n c fuel env (.mk k ty) = evalF n c fuel env (Pipeline.IR.mk k) := by
  cases n
  · rw [evalF, evalF]
  · rw [evalF.eq_def, evalF.eq_def]

/-- What the lift reads a program with: the program and its loaded constants. -/
structure Cx where
  c : Ctx
  /-- Each constant has the type declared for it. -/
  consts : ∀ (k : Nat) (v : IVal) (k' : SpockIR.Const), c.consts[k]? = some v → c.prog.consts[k]? = some k' →
    VT c.prog k'.ty v
  /-- The recursive functions whose bodies enclose the code being lifted, each with the name
  its `letRec` binds. -/
  recs : List (SpockIR.FnId × String) := []
  /-- The functions whose bodies are being inlined around the code being lifted, as `elab`'s
  stack: a call of one of them is not inlined again. It does not change what a lift means. -/
  stack : List SpockIR.FnId := []

/-- The locals in scope, each with its variable and type; the first entry of a local counts. -/
abbrev Scope := List (LocalId × Var × TyId)

/-- The frame `env` of `N` locals and the environment `ρ` agree on the scope `sc`. -/
structure Rel (C : Cx) (N : Nat) (sc : Scope) (ρ : ValEnv) (env : Env) : Prop where
  size : env.size = N
  get : ∀ l x t, sc.lookup l = some (x, t) →
    ∃ w, env[l]? = some w ∧ ρ x = some (bk C.c.prog w) ∧ VT C.c.prog t w

/-- The types of a function's parameters. -/
def paramTys (fn : SpockIR.Function) : List TyId := (fn.locals.take fn.params).map (·.ty)

/-- `G` reads the recursive function `fn` soundly for IR calls with `fuel` calls left: where the
IR runs the body on `vals`, with one call fewer, `G` takes the tuple of their images to the
image of the IR's value. -/
def SoundAt (C : Cx) (fn : SpockIR.Function) (G : Val → TypedTLA.EvalRes) (fuel : Nat) : Prop :=
  ∀ (fuel' n : Nat) (vals : List IVal) (w : IVal), fuel' ≤ fuel → 0 < fuel' →
    vals.length = fn.params → fn.params ≤ fn.locals.length → VTL C.c.prog (paramTys fn) vals →
    evalF n C.c (fuel' - 1) (SpockIR.Env.ofArgs vals fn.locals.length) fn.body = .ok w →
    G (tupV (bkL C.c.prog vals)) = .ok (bk C.c.prog w) ∧ VT C.c.prog (tyOf fn.body) w

/-- The functions `δ` reads the enclosing recursive functions by, sound at `fuel`, which is at
most `elab`'s depth of recursion. -/
def Good (C : Cx) (δ : FnEnv) (fuel : Nat) : Prop :=
  fuel ≤ Pipeline.Surface.recDepth ∧ ∀ g x, (g, x) ∈ C.recs →
    ∃ fn G, C.c.prog.fns[g]? = some fn ∧ δ x = some G ∧ SoundAt C fn G fuel

/-- A function environment good at `fuel`. -/
def GEnv (C : Cx) (fuel : Nat) : Type := {δ : FnEnv // Good C δ fuel}

instance {C : Cx} {fuel : Nat} : CoeOut (GEnv C fuel) FnEnv := ⟨Subtype.val⟩

theorem SoundAt.anti {C : Cx} {fn : SpockIR.Function} {G : Val → TypedTLA.EvalRes} {a b : Nat}
    (h : SoundAt C fn G b) (hab : a ≤ b) : SoundAt C fn G a :=
  fun f' n vals w hf => h f' n vals w (Nat.le_trans hf hab)

/-- A good environment at fewer calls left. -/
def GEnv.anti {C : Cx} {a b : Nat} (δ : GEnv C b) (hab : a ≤ b) : GEnv C a :=
  ⟨δ.1, Nat.le_trans hab δ.2.1, fun g x hg => by
    obtain ⟨fn, G, hf, hd, hs⟩ := δ.2.2 g x hg
    exact ⟨fn, G, hf, hd, hs.anti hab⟩⟩

theorem good_empty {C : Cx} {fuel : Nat} (hC : C.recs = [])
    (hf : fuel ≤ Pipeline.Surface.recDepth) : Good C .empty fuel :=
  ⟨hf, fun g x hg => by rw [hC] at hg; cases hg⟩

/-- With no recursive function around, the empty environment is good. -/
def GEnv.empty {C : Cx} {fuel : Nat} (hC : C.recs = []) (hf : fuel ≤ Pipeline.Surface.recDepth) :
    GEnv C fuel :=
  ⟨.empty, hf, fun g x hg => by rw [hC] at hg; cases hg⟩

/-- **The lift `t` of `e` is sound.** -/
def Sim (C : Cx) (N : Nat) (sc : Scope) (e : SpockIR.Expr) (t : TypedTLA.Expr) : Prop :=
  ∀ (n fuel : Nat) (δ : GEnv C fuel) (ρ : ValEnv) (env : Env) (w : IVal),
    Rel C N sc ρ env → evalF n C.c fuel env e = .ok w →
    evalM Pipeline.Surface.elabCfg δ ρ t = .ok (bk C.c.prog w) ∧ VT C.c.prog (tyOf e) w

/-- The inline stack does not change what a lift means. -/
theorem Sim.unstack {C : Cx} {s : List SpockIR.FnId} {N : Nat} {sc : Scope} {e : SpockIR.Expr}
    {t : TypedTLA.Expr} (h : Sim { C with stack := s } N sc e t) : Sim C N sc e t :=
  fun n fuel δ ρ env w hR he => h n fuel ⟨δ.1, δ.2⟩ ρ env w ⟨hR.size, hR.get⟩ he

/-- The variable `x` is no other local's in the scope (`l` may have it). -/
def freshFor (sc : Scope) (l : LocalId) (x : Var) : Bool :=
  sc.all fun (l', y, _) => l' == l || y != x

/-- The variable `x` is no local's in the scope. -/
def unused (sc : Scope) (x : Var) : Bool := sc.all fun (_, y, _) => y != x

theorem mem_of_lookup {l : LocalId} {y : Var × TyId} :
    ∀ {sc : Scope}, sc.lookup l = some y → (l, y) ∈ sc
  | [], h => by simp at h
  | (l', y') :: sc, h => by
    by_cases e : l = l'
    · subst e; simp only [List.lookup_cons_self, Option.some.injEq] at h; subst h; simp
    · have he : (l == l') = false := by simpa using e
      have : sc.lookup l = some y := by simpa [List.lookup, he] using h
      exact List.mem_cons_of_mem _ (mem_of_lookup this)

namespace Rel

variable {C : Cx} {N : Nat} {sc : Scope} {ρ : ValEnv} {env : Env}

theorem lookup_ne {l l' : LocalId} {x y : Var} {t' : TyId} (hf : freshFor sc l x = true)
    (hl : sc.lookup l' = some (y, t')) (hne : l' ≠ l) : y ≠ x := by
  have hm : (l', (y, t')) ∈ sc := mem_of_lookup hl
  have := List.all_eq_true.1 hf _ hm
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  exact this.resolve_left hne

/-- A temporary that no local of the scope has. -/
theorem extend (h : Rel C N sc ρ env) {x : Var} (hu : unused sc x = true) (v : Val) :
    Rel C N sc (ρ.extend x v) env := by
  refine ⟨h.size, fun l y t hl => ?_⟩
  obtain ⟨w, hw, hy, ht⟩ := h.get l y t hl
  have hm : (l, (y, t)) ∈ sc := mem_of_lookup hl
  have hne : y ≠ x := by simpa using List.all_eq_true.1 hu _ hm
  exact ⟨w, hw, by simp [ValEnv.extend, hne, hy], ht⟩

/-- Writing local `l < N` and its variable. -/
theorem put (h : Rel C N sc ρ env) {l : LocalId} {x : Var} {t : TyId} (hl : l < N)
    (hf : freshFor sc l x = true) {w : IVal} (hw : VT C.c.prog t w) :
    Rel C N ((l, x, t) :: sc) (ρ.extend x (bk C.c.prog w)) (env.put l w) := by
  refine ⟨by simp [Env.put, h.size], fun l' y t' hl' => ?_⟩
  by_cases e : l' = l
  · subst e
    simp only [List.lookup_cons_self, Option.some.injEq, Prod.mk.injEq] at hl'
    obtain ⟨rfl, rfl⟩ := hl'
    exact ⟨w, by simp [Env.put, Array.set!, h.size, hl], by simp [ValEnv.extend], hw⟩
  · have hl'' : sc.lookup l' = some (y, t') := by
      have : (l' == l) = false := by simpa using e
      simpa [List.lookup, this] using hl'
    obtain ⟨u, hu, hy, ht⟩ := h.get l' y t' hl''
    have hne := lookup_ne hf hl'' e
    refine ⟨u, ?_, by simp [ValEnv.extend, hne, hy], ht⟩
    simp only [Env.put, Array.set!]
    rw [Array.getElem?_setIfInBounds_ne (Ne.symm e)]
    exact hu

end Rel

variable {C : Cx} {N : Nat} {sc : Scope}

/-! ### Locals and literals -/

theorem sim_local {l : LocalId} {x : Var} {ty : TyId} (hl : sc.lookup l = some (x, ty)) :
    Sim C N sc (.mk (.local_ l) ty) (.var x) := by
  intro n fuel δ ρ env w hR h
  rw [evalF_ty] at h
  obtain ⟨u, hu, hx, ht⟩ := hR.get l x ty hl
  rw [inv_local h] at hu; cases hu
  exact ⟨by simp [evalM, hx], ht⟩

theorem sim_bool {b : Bool} {ty : TyId} (ht : C.c.prog.tys[ty]? = some .bool) :
    Sim C N sc (.mk (.bool b) ty) (.boolLit b) := by
  intro n fuel δ ρ env w hR h
  rw [evalF_ty] at h
  cases inv_bool h
  exact ⟨rfl, ht⟩

theorem sim_int {k : Int} {ty : TyId} (ht : isIntB C.c.prog ty = true) :
    Sim C N sc (.mk (.int k) ty) (.intLit k) := by
  intro n fuel δ ρ env w hR h
  rw [evalF_ty] at h
  obtain ⟨rfl, hr⟩ := inv_int h
  exact ⟨by simp [evalM, Pipeline.Surface.elabCfg, TypedTLA.IntMode.chk_of _ hr, bk], isInt_of ht⟩

theorem sim_atom {d : SpockIR.TypeId} {i : Nat} {ty : TyId} (ht : vtB C.c.prog ty (.atom d i) = true) :
    Sim C N sc (.mk (.atom d i) ty) (.atomLit i) := by
  intro n fuel δ ρ env w hR h
  rw [evalF_ty] at h
  cases inv_atom h
  exact ⟨rfl, vt_of _ ht⟩

/-- A constant, written as its value. -/
theorem sim_const {k : Nat} {ty : TyId} {v : IVal} {e : TypedTLA.Expr}
    (hv : C.c.consts[k]? = some v) (ht : vtB C.c.prog ty v = true) (he : qv (bk C.c.prog v) = some e) :
    Sim C N sc (.mk (.const k) ty) e := by
  intro n fuel δ ρ env w hR h
  rw [evalF_ty] at h
  have := inv_const h
  rw [hv] at this; cases this
  have hvt := vt_of _ ht
  exact ⟨eval_qv _ (canon_bk _ hvt) he, hvt⟩

/-! ### Operands -/

/-- An operand the IR evaluated. -/
theorem Sim.ap {e : SpockIR.Expr} {t : TypedTLA.Expr} (h : Sim C N sc e t) {m fuel : Nat}
    {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {w : IVal} (hR : Rel C N sc ρ env)
    (he : evalF m C.c fuel env (Pipeline.IR.mk (match e with | .mk k _ => k)) = .ok w) :
    evalM Pipeline.Surface.elabCfg δ ρ t = .ok (bk C.c.prog w) ∧ VT C.c.prog (tyOf e) w := by
  obtain ⟨k, ty⟩ := e
  exact h m fuel δ ρ env w hR (by rw [evalF_ty]; exact he)

/-- An operand the IR found to be a Boolean. -/
theorem Sim.bool {e : SpockIR.Expr} {t : TypedTLA.Expr} (h : Sim C N sc e t) {m fuel : Nat}
    {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {b : Bool} (hR : Rel C N sc ρ env)
    (he : evalF m C.c fuel env e = .ok (.bool b)) :
    evalM Pipeline.Surface.elabCfg δ ρ t = .ok (.bool b) :=
  (h m fuel δ ρ env _ hR he).1

/-- An integer operand. -/
theorem Sim.int {e : SpockIR.Expr} {t : TypedTLA.Expr} (h : Sim C N sc e t) {m fuel : Nat}
    {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {k : Int} (hR : Rel C N sc ρ env)
    (he : evalF m C.c fuel env e = .ok (.int k)) :
    evalM Pipeline.Surface.elabCfg δ ρ t = .ok (.int k) :=
  (h m fuel δ ρ env _ hR he).1

/-- The IR's checked integer is Typed TLA's under `elabCfg`. -/
theorem chk_elab {k : Int} (h : TypedTLA.inI64 k) :
    Pipeline.Surface.elabCfg.ints.chk k = .ok (.int k) := TypedTLA.IntMode.chk_of _ h

/-- Rewrite the IR side of a rule to the untyped form the inversion lemmas take. -/
macro "untype" h:ident : tactic => `(tactic| rw [evalF_ty] at $h:ident)

section ops
variable {a b d : SpockIR.Expr} {ta tb td : TypedTLA.Expr} {ty : TyId}

/-- A Boolean result typed `ty`. -/
abbrev IsBool (C : Cx) (ty : TyId) : Prop := C.c.prog.tys[ty]? = some .bool

theorem sim_not (ha : Sim C N sc a ta) (ht : IsBool C ty) :
    Sim C N sc (.mk (.unary .not a) ty) (.not ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, r, h1, rfl⟩ := inv_not h
  exact ⟨by simp [evalM, ha.bool hR h1, bk], ht⟩

theorem sim_and (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .and a b) ty) (.and ta tb) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, r, h1, h2⟩ := inv_and h
  cases r with
  | false => cases h2; exact ⟨by simp [evalM, ha.bool hR h1, bk], ht⟩
  | true =>
    obtain ⟨y, hy, rfl⟩ := h2
    exact ⟨by simp [evalM, ha.bool hR h1, hb.bool hR hy, bk], ht⟩

theorem sim_or (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .or a b) ty) (.or ta tb) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, r, h1, h2⟩ := inv_or h
  cases r with
  | true => cases h2; exact ⟨by simp [evalM, ha.bool hR h1, bk], ht⟩
  | false =>
    obtain ⟨y, hy, rfl⟩ := h2
    exact ⟨by simp [evalM, ha.bool hR h1, hb.bool hR hy, bk], ht⟩

theorem sim_implies (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .implies a b) ty) (.imp ta tb) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, r, h1, h2⟩ := inv_implies h
  cases r with
  | false => cases h2; exact ⟨by simp [evalM, ha.bool hR h1, bk], ht⟩
  | true =>
    obtain ⟨y, hy, rfl⟩ := h2
    exact ⟨by simp [evalM, ha.bool hR h1, hb.bool hR hy, bk], ht⟩

/-- A strict binary operator: both operands evaluated. -/
theorem Sim.binary {op : SpockIR.BinOp} (h1 : op ≠ .and) (h2 : op ≠ .or) (h3 : op ≠ .implies)
    {n fuel : Nat} {env : Env} {w : IVal}
    (h : evalF n C.c fuel env (.mk (.binary op a b) ty) = .ok w) :
    ∃ m x y, evalF m C.c fuel env a = .ok x ∧ evalF m C.c fuel env b = .ok y ∧
      SpockIR.binaryVals op x y = .ok w := by
  untype h
  exact inv_binary h1 h2 h3 h

/-- Two operands of one type: the same type, or two integer types. -/
def sameOrInts (C : Cx) (t u : TyId) : Bool := t == u || isIntB C.c.prog t && isIntB C.c.prog u

theorem int_of_isInt {t : TyId} {v : IVal} (ht : IsInt C.c.prog t) (h : VT C.c.prog t v) :
    ∃ k, v = .int k := by
  have := shape_VT h
  cases v <;> simp only [SpockIR.Val.tagRank] at this
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; unfold shapeOf at this; rcases ht with h' | h' | ⟨_, _, h'⟩ <;> simp [h'] at this)

theorem beq_typed {t u : TyId} (hs : sameOrInts C t u = true) {x y : IVal}
    (hx : VT C.c.prog t x) (hy : VT C.c.prog u y) :
    (SpockIR.Val.cmp x y == .eq) = decide (bk C.c.prog x = bk C.c.prog y) := by
  simp only [sameOrInts, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hs
  rcases hs with rfl | ⟨ht, hu⟩
  · exact beq_bk hx hy
  · obtain ⟨i, rfl⟩ := int_of_isInt (isInt_of ht) hx
    obtain ⟨j, rfl⟩ := int_of_isInt (isInt_of hu) hy
    simp only [SpockIR.Val.cmp, bk, Val.int.injEq]
    by_cases e : i = j
    · subst e; simp
    · have : compare i j ≠ .eq := fun h => e (Int.compare_eq_eq.1 h)
      simp [this, e]

theorem sim_eq (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : IsBool C ty)
    (hs : sameOrInts C (tyOf a) (tyOf b) = true) :
    Sim C N sc (.mk (.binary .eq a b) ty) (.eq ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  cases Pipeline.IR.binaryVals_eq h
  obtain ⟨ex, vx⟩ := ha m fuel δ ρ env x hR hx
  obtain ⟨ey, vy⟩ := hb m fuel δ ρ env y hR hy
  refine ⟨?_, ht⟩
  simp only [evalM, ex, ey, bk, beq_typed hs vx vy]

/-- `a != b` as `!(a == b)`. -/
theorem sim_ne (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : IsBool C ty)
    (hs : sameOrInts C (tyOf a) (tyOf b) = true) :
    Sim C N sc (.mk (.binary .ne a b) ty) (.not (.eq ta tb)) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  simp only [SpockIR.binaryVals, pure_ok] at h
  subst h
  obtain ⟨ex, vx⟩ := ha m fuel δ ρ env x hR hx
  obtain ⟨ey, vy⟩ := hb m fuel δ ρ env y hR hy
  refine ⟨?_, ht⟩
  have := beq_typed hs vx vy
  simp only [evalM, ex, ey, bk]
  congr 2
  rw [← this]; cases SpockIR.Val.cmp x y <;> rfl

/-- A comparison of integers: `a < b`, `a <= b`, and `a > b`, `a >= b` with the operands
swapped. -/
theorem sim_lt (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .lt a b) ty) (.lt ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨i, j, rfl, rfl, rfl⟩ := Pipeline.IR.binaryVals_lt h
  exact ⟨by simp [evalM, ha.int hR hx, hb.int hR hy, bk], ht⟩

theorem sim_le (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .le a b) ty) (.le ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨i, j, rfl, rfl, rfl⟩ := Pipeline.IR.binaryVals_le h
  exact ⟨by simp [evalM, ha.int hR hx, hb.int hR hy, bk], ht⟩

theorem sim_gt (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .gt a b) ty) (.lt tb ta) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  simp only [SpockIR.binaryVals] at h
  msimp at h
  obtain ⟨i, rfl, j, rfl, rfl⟩ := h
  exact ⟨by simp [evalM, ha.int hR hx, hb.int hR hy, bk], ht⟩

theorem sim_ge (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .ge a b) ty) (.le tb ta) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  simp only [SpockIR.binaryVals] at h
  msimp at h
  obtain ⟨i, rfl, j, rfl, rfl⟩ := h
  exact ⟨by simp [evalM, ha.int hR hx, hb.int hR hy, bk], ht⟩

theorem sim_add (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : isIntB C.c.prog ty = true) :
    Sim C N sc (.mk (.binary .add a b) ty) (.add ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨i, j, rfl, rfl, rfl, hr⟩ := Pipeline.IR.binaryVals_add h
  exact ⟨by simp [evalM, ha.int hR hx, hb.int hR hy, chk_elab hr, bk], isInt_of ht⟩

theorem sim_sub (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : isIntB C.c.prog ty = true) :
    Sim C N sc (.mk (.binary .sub a b) ty) (.sub ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨i, j, rfl, rfl, rfl, hr⟩ := Pipeline.IR.binaryVals_sub h
  exact ⟨by simp [evalM, ha.int hR hx, hb.int hR hy, chk_elab hr, bk], isInt_of ht⟩

theorem sim_mul (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : isIntB C.c.prog ty = true) :
    Sim C N sc (.mk (.binary .mul a b) ty) (.mul ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨i, j, rfl, rfl, rfl, hr⟩ := Pipeline.IR.binaryVals_mul h
  exact ⟨by simp [evalM, ha.int hR hx, hb.int hR hy, chk_elab hr, bk], isInt_of ht⟩

theorem sim_div (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : isIntB C.c.prog ty = true) :
    Sim C N sc (.mk (.binary .div a b) ty) (.div ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨i, j, rfl, rfl, hj, rfl, hr⟩ := Pipeline.IR.binaryVals_div h
  exact ⟨by simp [evalM, ha.int hR hx, hb.int hR hy, hj, chk_elab hr, bk], isInt_of ht⟩

theorem sim_rem (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (ht : isIntB C.c.prog ty = true) :
    Sim C N sc (.mk (.binary .rem a b) ty) (.mod ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨i, j, rfl, rfl, hj, rfl, hr⟩ := Pipeline.IR.binaryVals_rem h
  exact ⟨by simp [evalM, ha.int hR hx, hb.int hR hy, hj, chk_elab hr, bk], isInt_of ht⟩

/-- `-a` as `0 - a`. -/
theorem sim_neg (ha : Sim C N sc a ta) (ht : isIntB C.c.prog ty = true) :
    Sim C N sc (.mk (.unary .neg a) ty) (.sub (.intLit 0) ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨_, hx, k, rfl, h⟩ := h
    obtain ⟨rfl, hr⟩ := Pipeline.IR.chk_ok h
    have h0 : TypedTLA.inI64 0 := by unfold TypedTLA.inI64; omega
    exact ⟨by simp [evalM, ha.int hR hx, chk_elab hr, chk_elab h0, bk], isInt_of ht⟩

theorem sim_ite {f : Nat} (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (hd : Sim C N sc d td)
    (hb' : tyEqv C.c.prog f (tyOf b) ty = true) (hd' : tyEqv C.c.prog f (tyOf d) ty = true) :
    Sim C N sc (.mk (.ite a b d) ty) (.ite ta tb td) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, r, h1, h2⟩ := inv_ite h
  cases r with
  | true =>
    obtain ⟨e, v⟩ := hb m fuel δ ρ env w hR h2
    exact ⟨by simp [evalM, ha.bool hR h1, e], VT.eqv f hb' v⟩
  | false =>
    obtain ⟨e, v⟩ := hd m fuel δ ρ env w hR h2
    exact ⟨by simp [evalM, ha.bool hR h1, e], VT.eqv f hd' v⟩

/-- `let l = a; b`, the local's variable `x` (fresh for the scope but for `l`). -/
theorem sim_let {l : LocalId} {x : Var} (ha : Sim C N sc a ta) (hl : l < N)
    (hf : freshFor sc l x = true) (hb : Sim C N ((l, x, tyOf a) :: sc) b tb) (hb' : tyOf b = ty) :
    Sim C N sc (.mk (.let_ l a b) ty) (.letIn x ta tb) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, v, h1, h2⟩ := inv_let h
  obtain ⟨e1, v1⟩ := ha m fuel δ ρ env v hR h1
  obtain ⟨e2, v2⟩ := hb m fuel δ _ _ w (hR.put hl hf v1) h2
  exact ⟨by simp [evalM, e1, e2], hb' ▸ v2⟩

end ops

/-! ### Lists of expressions, records and constructors -/

/-- The lifts `ts` of the expressions `es`, in order. -/
def SimL (C : Cx) (N : Nat) (sc : Scope) (es : List SpockIR.Expr) (ts : List TypedTLA.Expr) :
    Prop :=
  ∀ (m fuel : Nat) (δ : GEnv C fuel) (ρ : ValEnv) (env : Env) (ws : List IVal),
    Rel C N sc ρ env → es.mapM (evalF m C.c fuel env) = .ok ws →
    Evals Pipeline.Surface.elabCfg δ ρ ts (bkL C.c.prog ws) ∧ VTL C.c.prog (es.map tyOf) ws

theorem simL_nil : SimL C N sc [] [] := by
  intro m fuel δ ρ env ws hR h
  simp only [List.mapM_nil, pure_ok] at h; subst h
  exact ⟨trivial, trivial⟩

theorem simL_cons {e : SpockIR.Expr} {t : TypedTLA.Expr} {es : List SpockIR.Expr}
    {ts : List TypedTLA.Expr} (he : Sim C N sc e t) (hes : SimL C N sc es ts) :
    SimL C N sc (e :: es) (t :: ts) := by
  intro m fuel δ ρ env ws hR h
  simp only [List.mapM_cons, bind_ok, pure_ok] at h
  obtain ⟨w, hw, ws', hws, rfl⟩ := h
  obtain ⟨e1, v1⟩ := he m fuel δ ρ env w hR hw
  obtain ⟨e2, v2⟩ := hes m fuel δ ρ env ws' hR hws
  exact ⟨⟨e1, e2⟩, ⟨v1, v2⟩⟩

theorem Evals.length : ∀ {cfg : Cfg} {δ : FnEnv} {ρ : ValEnv} {ts : List TypedTLA.Expr}
    {vs : List Val}, Evals cfg δ ρ ts vs → ts.length = vs.length
  | _, _, _, [], [], _ => rfl
  | _, _, _, _ :: _, _ :: _, h => by simp [Evals.length h.2]
  | _, _, _, [], _ :: _, h | _, _, _, _ :: _, [], h => h.elim

theorem eval_tup {cfg : Cfg} {δ : FnEnv} {ρ : ValEnv} : ∀ {ts : List TypedTLA.Expr}
    {vs : List Val}, Evals cfg δ ρ ts vs → evalM cfg δ ρ (Pipeline.tup ts) = .ok (tupV vs)
  | [], [], _ => rfl
  | [t], [v], h => by simpa [Pipeline.tup, tupV] using h.1
  | t :: t' :: ts, v :: v' :: vs, h => by
    simp only [Pipeline.tup, tupV, evalM, h.1, eval_tup (ts := t' :: ts) (vs := v' :: vs) h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | [_], _ :: _ :: _, h => h.2.elim
  | _ :: _ :: _, [_], h => h.2.elim

theorem eval_payloadOf {cfg : Cfg} {δ : FnEnv} {ρ : ValEnv} {ts : List TypedTLA.Expr}
    {vs : List Val} (h : Evals cfg δ ρ ts vs) :
    evalM cfg δ ρ (Pipeline.Surface.payloadOf ts) = .ok (payloadV vs) := by
  cases ts with
  | nil => cases vs with
    | nil => rfl
    | cons => exact h.elim
  | cons t ts => cases vs with
    | nil => exact h.elim
    | cons v vs => simp only [Pipeline.Surface.payloadOf, payloadV]; exact eval_tup h

theorem eval_inject {cfg : Cfg} {δ : FnEnv} {ρ : ValEnv} {t : TypedTLA.Expr} {v : Val}
    (h : evalM cfg δ ρ t = .ok v) :
    ∀ i n, evalM cfg δ ρ (Pipeline.Surface.inject i n t) = .ok (injectV i n v)
  | 0, 1 => by simpa [Pipeline.Surface.inject, injectV] using h
  | 0, 0 | 0, _ + 2 => by simp [Pipeline.Surface.inject, injectV, evalM, h]
  | _ + 1, 0 => by simpa [Pipeline.Surface.inject, injectV] using h
  | i + 1, n + 1 => by simp [Pipeline.Surface.inject, injectV, evalM, eval_inject h i n]

/-- Field `i` of an `n`-tuple. -/
theorem eval_fld {cfg : Cfg} {δ : FnEnv} {ρ : ValEnv} : ∀ (i : Nat) {n : Nat} {t : TypedTLA.Expr}
    {vs : List Val} {v : Val}, evalM cfg δ ρ t = .ok (tupV vs) → vs.length = n →
    vs[i]? = some v → evalM cfg δ ρ (Pipeline.fld i n t) = .ok v
  | 0, n, t, vs, v, h, hn, hv => by
    match vs, hv with
    | [x], hv =>
      simp only [List.length_singleton] at hn; subst hn
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
      simpa [Pipeline.fld, tupV] using h
    | x :: y :: rest, hv =>
      simp only [List.length_cons] at hn; subst hn
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
      simp only [Pipeline.fld, tupV] at h ⊢
      simp [evalM, h]
  | i + 1, n, t, vs, v, h, hn, hv => by
    match vs, hv with
    | x :: y :: rest, hv =>
      simp only [List.length_cons] at hn; subst hn
      simp only [List.getElem?_cons_succ] at hv
      simp only [Pipeline.fld, tupV] at h ⊢
      exact eval_fld i (t := .snd t) (vs := y :: rest) (by simp [evalM, h]) rfl hv
    | [x], hv => simp at hv

theorem VTL.get {p : Program} : ∀ {ts : List TyId} {xs : List IVal} {i : Nat} {t : TyId}
    {x : IVal}, VTL p ts xs → ts[i]? = some t → xs[i]? = some x → VT p t x
  | _ :: _, _ :: _, 0, _, _, h, ht, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hx; subst ht; subst hx; exact h.1
  | _ :: _, _ :: _, i + 1, _, _, h, ht, hx => by
    simp only [List.getElem?_cons_succ] at ht hx; exact VTL.get h.2 ht hx
  | [], _, _, _, _, _, ht, _ => by simp at ht
  | _ :: _, [], _, _, _, h, _, _ => h.elim

/-- The evaluations of a list of expressions at one budget. -/
theorem inv_evalsF {n : Nat} {c : Ctx} {fuel : Nat} {env : Env} {es : List SpockIR.Expr}
    {ws : List IVal} (h : evalsF n c fuel env es = .ok ws) :
    ∃ m, es.mapM (evalF m c fuel env) = .ok ws := by
  cases n with
  | zero => exact (evalsF_zero.1 h).elim
  | succ n => rw [evalsF] at h; exact ⟨n, h⟩

/-- Record `d` typed `ty` with fields typed `ts`. -/
def structTy (C : Cx) (ty : TyId) (d : SpockIR.TypeId) (ts : List TyId) : Bool :=
  match C.c.prog.tys[ty]? with
  | some (.defn d') => d' == d && match kindOf C.c.prog d with
    | some (.struct flds) => tyEqvL C.c.prog tyFuel ts (flds.map (·.ty))
    | _ => false
  | _ => false

theorem structTy_vt {ty : TyId} {d : SpockIR.TypeId} {ts : List TyId} {ws : List IVal}
    (h : structTy C ty d ts = true) (hw : VTL C.c.prog ts ws) : VT C.c.prog ty (.struct d ws) := by
  unfold structTy at h
  split at h
  · next d' hd =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next flds hk => exact ⟨hd, flds, hk, VTL.eqv h hw⟩
    · cases h
  · cases h

theorem sim_struct {d : SpockIR.TypeId} {es : List SpockIR.Expr} {ts : List TypedTLA.Expr}
    {ty : TyId} (hs : SimL C N sc es ts) (ht : structTy C ty d (es.map tyOf) = true) :
    Sim C N sc (.mk (.struct d es) ty) (Pipeline.tup ts) := by
  intro n fuel δ ρ env w hR h
  untype h
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨m, hm⟩ := inv_evalsF hws
    obtain ⟨e1, v1⟩ := hs m fuel δ ρ env ws hR hm
    exact ⟨by rw [eval_tup e1]; rfl, structTy_vt ht v1⟩

/-- A tuple typed `ty` with components typed `ts`. -/
def tupleTy (C : Cx) (ty : TyId) (ts : List TyId) : Bool :=
  match C.c.prog.tys[ty]? with
  | some (.tuple us) => tyEqvL C.c.prog tyFuel ts us
  | _ => false

theorem sim_tuple {es : List SpockIR.Expr} {ts : List TypedTLA.Expr}
    {ty : TyId} (hs : SimL C N sc es ts) (ht : tupleTy C ty (es.map tyOf) = true) :
    Sim C N sc (.mk (.tuple es) ty) (Pipeline.tup ts) := by
  intro n fuel δ ρ env w hR h
  untype h
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨m, hm⟩ := inv_evalsF hws
    obtain ⟨e1, v1⟩ := hs m fuel δ ρ env ws hR hm
    refine ⟨by rw [eval_tup e1]; rfl, ?_⟩
    unfold tupleTy at ht
    split at ht
    · next us hu => exact ⟨us, hu, VTL.eqv ht v1⟩
    · cases ht

/-- Constructor `i` of variant `d` typed `ty`, with fields typed `ts`; `n` constructors. -/
def ctorTy (C : Cx) (ty : TyId) (d : SpockIR.TypeId) (i : Nat) (ts : List TyId) : Bool :=
  match C.c.prog.tys[ty]? with
  | some (.defn d') => d' == d && match kindOf C.c.prog d with
    | some (.variant cs) => match cs[i]? with
      | some c => tyEqvL C.c.prog tyFuel ts (c.fields.map (·.ty))
      | none => false
    | _ => false
  | _ => false

theorem sim_ctor {d : SpockIR.TypeId} {i : Nat} {es : List SpockIR.Expr} {ts : List TypedTLA.Expr}
    {ty : TyId} (hs : SimL C N sc es ts) (ht : ctorTy C ty d i (es.map tyOf) = true) :
    Sim C N sc (.mk (.ctor d i es) ty)
      (Pipeline.Surface.inject i (nCtors C.c.prog d) (Pipeline.Surface.payloadOf ts)) := by
  intro n fuel δ ρ env w hR h
  untype h
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨m, hm⟩ := inv_evalsF hws
    obtain ⟨e1, v1⟩ := hs m fuel δ ρ env ws hR hm
    refine ⟨by rw [eval_inject (eval_payloadOf e1)]; rfl, ?_⟩
    unfold ctorTy at ht
    split at ht
    · next d' hd =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨rfl, ht⟩ := ht
      split at ht
      · next cs hk =>
        split at ht
        · next c hc => exact ⟨hd, cs, c, hk, hc, VTL.eqv ht v1⟩
        · cases ht
      · cases ht
    · cases ht

/-- The field types of the record or tuple type `t`. -/
def fieldTys (C : Cx) (t : TyId) : Option (List TyId) :=
  match C.c.prog.tys[t]? with
  | some (.defn d) => match kindOf C.c.prog d with
    | some (.struct flds) => some (flds.map (·.ty))
    | _ => none
  | some (.tuple ts) => some ts
  | _ => none

theorem fieldTys_struct {t : TyId} {ts : List TyId} {d : SpockIR.TypeId} {fs : List IVal}
    (h : fieldTys C t = some ts) (hv : VT C.c.prog t (.struct d fs)) : VTL C.c.prog ts fs := by
  obtain ⟨hd, flds, hk, hx⟩ := hv
  simp only [fieldTys, hd, hk, Option.some.injEq] at h
  exact h ▸ hx

theorem fieldTys_tuple {t : TyId} {ts : List TyId} {fs : List IVal}
    (h : fieldTys C t = some ts) (hv : VT C.c.prog t (.tuple fs)) : VTL C.c.prog ts fs := by
  obtain ⟨us, hd, hx⟩ := hv
  simp only [fieldTys, hd, Option.some.injEq] at h
  exact h ▸ hx

theorem sim_field {a : SpockIR.Expr} {ta : TypedTLA.Expr} {i : Nat} {ts : List TyId} {ty : TyId}
    (ha : Sim C N sc a ta) (hf : fieldTys C (tyOf a) = some ts) (hi : ts[i]? = some ty) :
    Sim C N sc (.mk (.field a i) ty) (Pipeline.fld i ts.length ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨v, hv, h⟩ := h
    split at h
    · next d fs =>
      split at h
      · next u hu =>
        cases pure_ok.1 h
        obtain ⟨e1, v1⟩ := ha n fuel δ ρ env _ hR hv
        have hl := fieldTys_struct hf v1
        refine ⟨eval_fld i e1 ?_ ?_, VTL.get hl hi hu⟩
        · rw [length_bkL, hl.length]
        · rw [bkL_eq_map, List.getElem?_map, hu]; rfl
      · exact (unsup_ok.1 h).elim
    · exact (unsup_ok.1 h).elim

theorem sim_component {a : SpockIR.Expr} {ta : TypedTLA.Expr} {i : Nat} {ts : List TyId}
    {ty : TyId} (ha : Sim C N sc a ta) (hf : fieldTys C (tyOf a) = some ts) (hi : ts[i]? = some ty) :
    Sim C N sc (.mk (.component a i) ty) (Pipeline.fld i ts.length ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, fs, hv, hu⟩ := Pipeline.IR.inv_component h
  obtain ⟨e1, v1⟩ := ha m fuel δ ρ env _ hR hv
  have hl := fieldTys_tuple hf v1
  refine ⟨eval_fld i e1 ?_ ?_, VTL.get hl hi hu⟩
  · rw [length_bkL, hl.length]
  · rw [bkL_eq_map, List.getElem?_map, hu]; rfl


/-- **A sound lift is sound at every equivalent type annotation.** -/
theorem Sim.retype {k : SpockIR.ExprKind} {ty ty' : TyId} {t : TypedTLA.Expr} {f : Nat}
    (h : Sim C N sc (.mk k ty) t) (he : tyEqv C.c.prog f ty ty' = true) :
    Sim C N sc (.mk k ty') t := by
  intro n fuel δ ρ env w hR hw
  rw [evalF_ty] at hw
  obtain ⟨e1, v1⟩ := h n fuel δ ρ env w hR (by rw [evalF_ty]; exact hw)
  exact ⟨e1, VT.eqv f he v1⟩

end Pipeline.Lowering
