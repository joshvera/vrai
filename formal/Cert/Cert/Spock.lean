/-
The `World` of a Spock refinement: what the IR determines about a model and a spec it refines,
defined by the Lean IR evaluator (`SpockIR.Eval`). The model's initial states and steps, the
refinement mapping, the spec's actions, and the fairness instances of the spec and of the
model, with each instance's enabledness and steps.

It is the reference the engine and `elabRefine` are tested against: `spockwalk` writes what
the World reads at the states of the engine's walks (`ci/walkdiff.py`, `spockir.yml`),
`formal/Pipeline` diffs `elabRefine`'s mapping, spec and fairness against it
(`Pipeline/Surface/RefineDiff.lean`), and `spockworld` writes it as an explicit graph for the
Spock/TLC differential (F0016).

Until F0018's M12 this file also held `certify`, the check of a certificate `spock check
--certificate` wrote, and its soundness (`certify_sound`, `certifyIR_sound`). A refinement
is now a theorem about the model's elaborated meaning (`formal/Pipeline`, `ElabRefines`), and
that checker is deleted.
-/
import SpockIR

namespace SpockIR

/-! ### Decidable equality of values

`Val` is a nested inductive, which `deriving DecidableEq` does not handle. Structural
equality is the semantic one because the decoder and the evaluator keep sets and maps in
canonical order (`Val.mkSet`, `Val.put`). -/

mutual
def Val.eqB : Val → Val → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .atom t i, .atom t' i' => t == t' && i == i'
  | .struct t f, .struct t' f' => t == t' && Val.eqBL f f'
  | .ctor t i f, .ctor t' i' f' => t == t' && i == i' && Val.eqBL f f'
  | .tuple f, .tuple f' => Val.eqBL f f'
  | .set f, .set f' => Val.eqBL f f'
  | .seq f, .seq f' => Val.eqBL f f'
  | .map f, .map f' => Val.eqBP f f'
  | _, _ => false
def Val.eqBL : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => Val.eqB a b && Val.eqBL as bs
  | _, _ => false
def Val.eqBP : List (Val × Val) → List (Val × Val) → Bool
  | [], [] => true
  | (a, x) :: as, (b, y) :: bs => Val.eqB a b && Val.eqB x y && Val.eqBP as bs
  | _, _ => false
end

mutual
theorem Val.eqB_sound : (a b : Val) → Val.eqB a b = true → a = b
  | .bool a, b, h => by cases b <;> simp [Val.eqB] at h; rw [h]
  | .int a, b, h => by cases b <;> simp [Val.eqB] at h; rw [h]
  | .atom t i, b, h => by cases b <;> simp [Val.eqB] at h; rw [h.1, h.2]
  | .struct t f, b, h => by
      cases b with
      | struct t' f' =>
        simp only [Val.eqB, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, Val.eqBL_sound f f' h.2]
      | _ => simp [Val.eqB] at h
  | .ctor t i f, b, h => by
      cases b with
      | ctor t' i' f' =>
        simp only [Val.eqB, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, h.1.2, Val.eqBL_sound f f' h.2]
      | _ => simp [Val.eqB] at h
  | .tuple f, b, h => by
      cases b with
      | tuple f' => simp only [Val.eqB] at h; rw [Val.eqBL_sound f f' h]
      | _ => simp [Val.eqB] at h
  | .set f, b, h => by
      cases b with
      | set f' => simp only [Val.eqB] at h; rw [Val.eqBL_sound f f' h]
      | _ => simp [Val.eqB] at h
  | .seq f, b, h => by
      cases b with
      | seq f' => simp only [Val.eqB] at h; rw [Val.eqBL_sound f f' h]
      | _ => simp [Val.eqB] at h
  | .map f, b, h => by
      cases b with
      | map f' => simp only [Val.eqB] at h; rw [Val.eqBP_sound f f' h]
      | _ => simp [Val.eqB] at h
theorem Val.eqBL_sound : (a b : List Val) → Val.eqBL a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [Val.eqBL, Bool.and_eq_true] at h; rw [Val.eqB_sound a b h.1, Val.eqBL_sound as bs h.2]
  | [], _ :: _, h => by simp [Val.eqBL] at h
  | _ :: _, [], h => by simp [Val.eqBL] at h
theorem Val.eqBP_sound : (a b : List (Val × Val)) → Val.eqBP a b = true → a = b
  | [], [], _ => rfl
  | (a, x) :: as, (b, y) :: bs, h => by
      simp only [Val.eqBP, Bool.and_eq_true] at h
      rw [Val.eqB_sound a b h.1.1, Val.eqB_sound x y h.1.2, Val.eqBP_sound as bs h.2]
  | [], _ :: _, h => by simp [Val.eqBP] at h
  | _ :: _, [], h => by simp [Val.eqBP] at h
end

mutual
theorem Val.eqB_refl : (a : Val) → Val.eqB a a = true
  | .bool a => by simp [Val.eqB]
  | .int a => by simp [Val.eqB]
  | .atom t i => by simp [Val.eqB]
  | .struct t f => by simp only [Val.eqB, Val.eqBL_refl f, Bool.and_true, beq_self_eq_true]
  | .ctor t i f => by simp only [Val.eqB, Val.eqBL_refl f, Bool.and_true, beq_self_eq_true]
  | .tuple f => by simp only [Val.eqB, Val.eqBL_refl f]
  | .set f => by simp only [Val.eqB, Val.eqBL_refl f]
  | .seq f => by simp only [Val.eqB, Val.eqBL_refl f]
  | .map f => by simp only [Val.eqB, Val.eqBP_refl f]
theorem Val.eqBL_refl : (a : List Val) → Val.eqBL a a = true
  | [] => rfl
  | a :: as => by simp only [Val.eqBL, Val.eqB_refl a, Val.eqBL_refl as, Bool.and_self]
theorem Val.eqBP_refl : (a : List (Val × Val)) → Val.eqBP a a = true
  | [] => rfl
  | (a, x) :: as => by simp only [Val.eqBP, Val.eqB_refl a, Val.eqB_refl x, Val.eqBP_refl as, Bool.and_self]
end

instance : DecidableEq Val := fun a b =>
  if h : Val.eqB a b = true then isTrue (Val.eqB_sound a b h)
  else isFalse (fun e => h (e ▸ Val.eqB_refl a))

end SpockIR

namespace SpockCert

open SpockIR

def orElse {α : Type} (m : M α) (d : α) : α :=
  match m with
  | .ok a => a
  | .error _ => d

def okB {α : Type} (m : M α) : Bool :=
  match m with
  | .ok _ => true
  | .error _ => false

theorem okB_iff {α : Type} {m : M α} : okB m = true ↔ ∃ a, m = .ok a := by
  cases m <;> simp [okB]

/-- Membership by `DecidableEq Val` (`SpockIR` has a non-lawful `BEq Val`, by `cmp`, which
    `List`'s own decidable membership would pick). -/
def memB (x : Val) (l : List Val) : Bool := l.any (fun y => decide (y = x))

theorem memB_iff {x : Val} {l : List Val} : memB x l = true ↔ x ∈ l := by
  simp [memB, List.any_eq_true]

/-- `f(args)`, for a function of the program. -/
def callFn (c : Ctx) (f : FnId) (args : List Val) : M Val := do
  let some fn := c.prog.fns[f]? | throw (.unsupported s!"no function {f}")
  if args.length != fn.params || fn.params > fn.locals.length then
    throw (.unsupported s!"function {f} takes {fn.params} arguments, given {args.length}")
  let env := args.zipIdx.foldl (fun en (v, i) => en.put i v) (Env.new fn.locals.length)
  eval c maxDepth env fn.body

/-- One instance of a fairness condition: the action, its arguments after `self` for one
    combination of the binders, and what a step must change. -/
structure Inst where
  fairness : Nat
  binders : List Val
  action : ActionId
  args : List Val
  changes : Option FnId
  strong : Bool

/-- What the IR determines: the model, the refinement mapping, the spec's actions, and the
    fairness instances of the spec (`ι`) and of the model (`κ`, the helpful actions). -/
structure World where
  c : Ctx
  map : FnId
  init : ActionId
  next : ActionId
  spec : Array Inst
  helpers : Array Inst
  /-- The model has constraints, a symmetry or a view: the engine's graph is not the graph of
      `Ctx.successors` (F0014 §2). -/
  refused : Bool

namespace World

variable (w : World)

def initsL : List Val := orElse w.c.initStates []
/-- The model's steps, without self-loops: a self-loop is a stutter. -/
def succL (s : Val) : List Val := (orElse (w.c.successors s) []).filter (· ≠ s)
def f (s : Val) : Val := orElse (callFn w.c w.map [s]) default
def absInits : List Val := orElse (runAction w.c maxDepth w.init []) []
def absSucc (a : Val) : List Val := orElse (runAction w.c maxDepth w.next [a]) []
def view (i : Inst) (x : Val) : Val :=
  match i.changes with
  | none => x
  | some ch => orElse (callFn w.c ch [x]) default
def stepsOf (i : Inst) (x : Val) : List Val :=
  orElse (runAction w.c maxDepth i.action (x :: i.args)) []
/-- `<a>`: a step of the instance's action that changes its view. -/
def angleB (i : Inst) (x y : Val) : Bool :=
  memB y (w.stepsOf i x) && decide (w.view i y ≠ w.view i x)
/-- Enabledness of `<a>`, by full enumeration (not the evaluator's short-circuit). -/
def enabledB (i : Inst) (x : Val) : Bool :=
  (w.stepsOf i x).any (fun y => decide (w.view i y ≠ w.view i x))

theorem enabledB_iff (i : Inst) (x : Val) :
    w.enabledB i x = true ↔ ∃ y, w.angleB i x y = true := by
  simp [enabledB, angleB, List.any_eq_true, memB_iff]

end World

/-- What `total` asks of a fairness instance at a state `x`: the evaluator answers for the
    instance's steps at `x`, and for the `changes` view of `x` and of every such step. -/
def World.instOK (w : World) (i : Inst) (x : Val) : Bool :=
  match runAction w.c maxDepth i.action (x :: i.args) with
  | .error _ => false
  | .ok ys =>
    match i.changes with
    | none => true
    | some ch => (x :: ys).all fun y => okB (callFn w.c ch [y])

/-- What `total` asks at one node: the node's successors, `f`, the spec's successors at `f`,
    and each fairness instance at the node (helpers) or its image (spec instances). -/
def World.totalAt (w : World) (s : Val) : Bool :=
  okB (w.c.successors s) && okB (callFn w.c w.map [s]) &&
    okB (runAction w.c maxDepth w.next [w.f s]) &&
    w.spec.all (fun i => w.instOK i (w.f s)) && w.helpers.all (fun i => w.instOK i s)

/-- Whether every evaluator call the World reads returned a value, at every state of `st`: an
    error reads as "no successors" (or `default`) in the definitions above. The calls: initial
    states (model and spec), and `totalAt` at each state. -/
def World.total (w : World) (st : Array Val) : Bool :=
  okB w.c.initStates && okB (runAction w.c maxDepth w.init []) && st.all w.totalAt

/-! ### The World of a program

Pure, so that the World is a function of the IR: the refinement's mapping
and spec actions, and the fairness instances of the spec and of the model, each condition's
binders enumerated by the evaluator in its domain order. -/

/-- The instances of one fairness condition. -/
def instancesOf (c : Ctx) (index : Nat) (fa : Fairness) : Except String (List Inst) := do
  let rows ← (combos c maxDepth (Env.new fa.locals) fa.binders fun env => do
      let vs ← fa.args.mapM (eval c maxDepth env)
      let bs := fa.binders.map fun (l, _) => env.getD l default
      return [Val.tuple [Val.tuple bs, Val.tuple vs]]).mapError (fun e => e.msg)
  rows.mapM fun
    | .tuple [.tuple bs, .tuple vs] =>
      pure { fairness := index, binders := bs, action := fa.action, args := vs,
             changes := fa.changes, strong := fa.strong }
    | _ => throw "a fairness instance"

def instancesAll (c : Ctx) (fs : List Fairness) : Except String (Array Inst) := do
  let mut out := #[]
  for (fa, k) in fs.zipIdx do
    out := out ++ (← instancesOf c k fa).toArray
  return out

/-- The World of refinement `k` of a program. Pure and total, so the kernel can build it. -/
def World.ofIR (prog : Program) (k : Nat) : Except String World := do
  let c ← (Ctx.load prog).mapError (fun e => e.msg)
  let some r := prog.model.refinements[k]? | throw s!"no refinement {k}"
  let m := prog.model
  return {
    c
    map := r.map
    init := r.init
    next := r.next
    spec := ← instancesAll c r.fairness
    helpers := ← instancesAll c m.fair
    refused := !m.constraints.isEmpty || !m.stepConstraints.isEmpty || !m.symmetry.isEmpty ||
      m.view.isSome }

/-- The World of refinement `k` of a program, from the program's JSON: decode it, and check
that every fairness condition decoded (`decodeModel` drops conditions it can't read). -/
def World.ofProgram (pj : Lean.Json) (k : Nat) : Except String World := do
  let prog ← decodeProgram pj
  let raw ← arr (← field (← field pj "model") "fairness")
  if raw.length != prog.model.fair.length then throw "a fairness condition that doesn't decode"
  World.ofIR prog k

end SpockCert
