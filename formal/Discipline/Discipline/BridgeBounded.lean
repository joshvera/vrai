import Discipline.BridgeCorpus
import Discipline.BridgeBounds
import Discipline.Driver

/-!
# The bridge within constraints, on a bounded counter

A kernel-checked instance with a constraint that excludes states. The model is not a corpus
model: it is the fixture `formal/Discipline/examples/bounded.spock`, a counter over a log
that is an effect, whose exported IR is written out below (`prog`, `marks`; printed by the
decoder from the IR `ci/discipline.sh` exports, which also runs the compiled check on it).
`next` adds 1 or 2 to `x`, and the state constraint `State::small` keeps `x < 3`. At `x = 3`
`next` fails with a division by zero, so the model is within the evaluator's domain only
inside its constraint, as `bench/effects/huang.spock` is (which is too large for the kernel).

Every check is `decide +kernel`, at `fuel = maxDepth`, for the single label `next`.

* `bounded_emitted`, `bounded_safeC`, `bounded_defined`: `Emitted`, `SafeC` and `ConDefined`,
  from `emittedB`, `invariantGB` at `conGuard` and `conDefinedB` on the four states the engine
  expands (`states`, `states_length`).
* `bounded_behaviours`: the behaviours of the bound model within the constraint are the IR's
  behaviours within the constraint.
* `bounded_not_safe`: the unconstrained hypothesis `Safe` is false of this model.
* `bounded_excluded`: a state the engine checks and does not expand, where `next` fails
  (`bad`, `x = 3`): what `SafeC` leaves out.
* `bounded_within`: `ir_within_prefix` at this instance.
-/

namespace Discipline.Bounded

open SpockIR Discipline Composed
open TypedTLA (Behavior)

def prog : Program :=
    { tys := #[SpockIR.Ty.bool, SpockIR.Ty.int, SpockIR.Ty.defn 0, SpockIR.Ty.tuple [2, 0], SpockIR.Ty.defn 1,
               SpockIR.Ty.set 1],
      types := #[{ name := "Last", kind := SpockIR.TypeDefKind.struct [{ name := "last", ty := 1 }] },
                 { name := "State",
                   kind := SpockIR.TypeDefKind.struct [{ name := "x", ty := 1 }, { name := "log", ty := 2 }] }],
      consts := #[],
      fns := #[{ name := "State::small",
                 params := 1,
                 locals := [{ name := "self", ty := 4 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.binary
                             (SpockIR.BinOp.lt)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 4) 0)
                               1)
                             (SpockIR.Expr.mk (SpockIR.ExprKind.int 3) 1))
                           0,
                 recursive := false }],
      actions := #[{ name := "Last::new",
                     params := 0,
                     locals := [],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct 0 [SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1])
                                 2) },
                   { name := "Last::put",
                     params := 2,
                     locals := [{ name := "self", ty := 2 }, { name := "x", ty := 1 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.tuple
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.struct 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 1])
                                      2,
                                    SpockIR.Expr.mk
                                      (SpockIR.ExprKind.binary
                                        (SpockIR.BinOp.gt)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 1)
                                        (SpockIR.Expr.mk
                                          (SpockIR.ExprKind.field
                                            (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 2)
                                            0)
                                          1))
                                      0])
                                 3) },
                   { name := "State::init",
                     params := 0,
                     locals := [{ name := "log", ty := 2 }],
                     body := SpockIR.Step.bind
                               0
                               0
                               []
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.struct
                                     1
                                     [SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 2])
                                   4)) },
                   { name := "State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 4 },
                                { name := "d", ty := 1 },
                                { name := "(step)", ty := 3 },
                                { name := "(tuple)", ty := 3 },
                                { name := "log", ty := 2 },
                                { name := "grew", ty := 0 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.gt)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.div)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.int 6) 1)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.binary
                                           (SpockIR.BinOp.sub)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.int 3) 1)
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field
                                               (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 4)
                                               0)
                                             1))
                                         1))
                                     1)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1))
                                 0)
                               (SpockIR.Step.oneOf
                                 1
                                 (SpockIR.Domain.set
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.set
                                       [SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1,
                                        SpockIR.Expr.mk (SpockIR.ExprKind.int 2) 1])
                                     5))
                                 (SpockIR.Step.bind
                                   2
                                   1
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 4) 1)
                                      2,
                                    SpockIR.Expr.mk
                                      (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 4) 0)
                                      1]
                                   (SpockIR.Step.let_
                                     3
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 3)
                                     (SpockIR.Step.let_
                                       4
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.component
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 3)
                                           0)
                                         2)
                                       (SpockIR.Step.let_
                                         5
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.component
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 3)
                                             1)
                                           0)
                                         (SpockIR.Step.match_
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 5) 0)
                                           [(SpockIR.Pattern.bool true,
                                             SpockIR.Step.yield
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.struct
                                                   1
                                                   [SpockIR.Expr.mk
                                                      (SpockIR.ExprKind.binary
                                                        (SpockIR.BinOp.add)
                                                        (SpockIR.Expr.mk
                                                          (SpockIR.ExprKind.field
                                                            (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 4)
                                                            0)
                                                          1)
                                                        (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 1))
                                                      1,
                                                    SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 2])
                                                 4)),
                                            (SpockIR.Pattern.bool false,
                                             SpockIR.Step.yield
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.struct
                                                   1
                                                   [SpockIR.Expr.mk
                                                      (SpockIR.ExprKind.binary
                                                        (SpockIR.BinOp.add)
                                                        (SpockIR.Expr.mk
                                                          (SpockIR.ExprKind.field
                                                            (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 4)
                                                            0)
                                                          1)
                                                        (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 1))
                                                      1,
                                                    SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 2])
                                                 4))]))))))
                               (SpockIR.Step.stop) }],
      state := 1,
      model := { name := "m",
                 init := 2,
                 next := 3,
                 hidden := [],
                 log := none,
                 assumptions := [],
                 invariants := [],
                 inductive_ := [],
                 stepProperties := [],
                 constraints := [0],
                 stepConstraints := [],
                 properties := ((Lean.Json.parse "[]").toOption.getD Lean.Json.null),
                 fairness := ((Lean.Json.parse "[]").toOption.getD Lean.Json.null),
                 symmetry := [],
                 view := none,
                 deadlock := true,
                 terminal := none,
                 fair := [],
                 refinements := [] } }

def marks : Array (Option OpMark) :=
    #[some { iface := "Log", op := "new", res := false, resTy := none, ctor := true },
      some { iface := "Log", op := "put", res := true, resTy := some 0 }, none, none]

/-- The layout of the model (the decoder's, `Layout.of`). -/
def L : Layout := match Layout.of prog marks with
  | .ok L => L
  | .error _ => { prog, marks, handlers := [], cf := [0], inner := [], ctor := [0] }

/-- The evaluation context: the program and its constants. -/
def c : Ctx :=
  { prog := L.prog, consts := match Ctx.load prog with | .ok c => c.consts | .error _ => #[] }

def fuel : Nat := maxDepth

/-- `State::next`. -/
def next : ActionId := 3

/-- The single label `next`. -/
def labels : List Label := [(L.prog.model.next, [])]

/-- The initial state, `x = 0`. -/
def s₀ : Val := match succs c fuel c.prog.model.init [] with
  | s :: _ => s
  | [] => .bool false

def t₀ : Val := (carrierL L.cf s₀).getD (.bool false)

/-- The states the engine expands, as the corpus check finds them. -/
def states : List Val := match bridgeInput L c 16 with
  | .ok (_, some ss) => ss
  | _ => []

/-- The successor `x = 2` of the initial state, and its successor `x = 3`. -/
def two : Val := ((succs c fuel next [s₀])[1]?).getD (.bool false)
def bad : Val := ((succs c fuel next [two])[0]?).getD (.bool false)

theorem layout_ok : (Layout.of prog marks).isOk = true := by decide +kernel
theorem next_is : L.prog.model.next = next := by decide +kernel
theorem constrained : c.prog.model.constraints = [0] := by decide +kernel
theorem states_length : states.length = 4 := by decide +kernel

theorem emitted_check : emittedB L c fuel labels t₀ = true := by decide +kernel
theorem invariant_check : invariantGB c fuel labels (conGuard c) states = true := by decide +kernel
theorem defined_check : conDefinedB c fuel labels states = true := by decide +kernel

/-! ## The hypotheses within the constraint -/

theorem bounded_emitted : Emitted L c fuel labels t₀ := emitted_of_check rfl emitted_check

/-- `next` has no failing run from a state the engine expands. -/
theorem bounded_safeC : SafeC c fuel labels := safe_of_check invariant_check

/-- The constraint answers at every state the engine checks. -/
theorem bounded_defined : ConDefined c fuel labels := conDefined_of_check invariant_check defined_check

/-- **The behaviours of the bounded counter's model with effects within the constraint are the
IR's behaviours within the constraint.** -/
theorem bounded_behaviours (b : Behavior (Val × Val)) :
    (irSpecC L c fuel labels t₀).IsBehavior b ↔
      ∃ e, IRBehaviorC c fuel labels e ∧ b = fun k => split L.cf (e k) :=
  ofIR_behaviourC_checked rfl emitted_check invariant_check b

/-- **An unguarded behaviour of the model with effects, while it stays within the constraint,
is a behaviour of the IR within the constraint** (`ir_within_prefix`). -/
theorem bounded_within {b : Behavior (Val × Val)} (hb : (irSpec L c fuel labels t₀).IsBehavior b)
    {n : Nat} (hw : Within L.cf (conGuard c) b n) :
    ∃ e, IRBehaviorC c fuel labels e ∧ ∀ k, k ≤ n → b k = split L.cf (e k) :=
  let ⟨e, he, hk, _⟩ := ir_within_prefix bounded_emitted bounded_safeC hb hw
  ⟨e, he, hk⟩

/-! ## Outside the constraint -/

/-- A value the check finds in a list is in it. -/
theorem mem_of_any {s : Val} {l : List Val} (h : (l.any fun y => valEq y s) = true) : s ∈ l := by
  obtain ⟨y, hy, he⟩ := List.any_eq_true.1 h
  exact valEq_sound he ▸ hy

theorem s₀_init : IRInit c fuel s₀ :=
  run_of_mem_succs (mem_of_any (by decide +kernel))

theorem step_two : IRStep c fuel (L.prog.model.next, []) s₀ two :=
  next_is ▸ run_of_mem_succs (mem_of_any (by decide +kernel))

theorem step_bad : IRStep c fuel (L.prog.model.next, []) two bad :=
  next_is ▸ run_of_mem_succs (mem_of_any (by decide +kernel))

/-- `next` fails at `x = 3`. -/
theorem bad_errs : IRErrs c fuel (L.prog.model.next, []) bad := by
  have h : (runAction c fuel next [bad]).isOk = false := by decide +kernel
  rw [next_is]
  cases hr : runAction c fuel next [bad] with
  | ok l => rw [hr] at h; cases h
  | error e => exact let ⟨s, hs⟩ := runAction_error hr; ⟨e, s, hs⟩

/-- `x = 2` is a state the engine expands. -/
theorem two_reach : IRReachC c fuel labels two :=
  .step (.init s₀_init (by decide +kernel)) List.mem_cons_self step_two (by decide +kernel)

/-- **The unconstrained hypothesis is false**: `next` fails at a state the model reaches. -/
theorem bounded_not_safe : ¬ Safe c fuel labels := fun S =>
  S bad (.step two_reach.reach List.mem_cons_self step_bad rfl) _ List.mem_cons_self bad_errs

/-- **A state the engine checks and does not expand, where `next` fails.** The constraint
excludes it (`x = 3`), it is a successor of an expanded state, and it is not reached within
the constraint. `SafeC` and the behaviours within the constraint say nothing of it. -/
theorem bounded_excluded : IRChecked c fuel labels bad ∧ c.stateOk bad = false ∧
    ¬ IRReachC c fuel labels bad ∧ IRErrs c fuel (L.prog.model.next, []) bad := by
  have hok : c.stateOk bad = false := by decide +kernel
  refine ⟨Or.inr ⟨two, _, two_reach, List.mem_cons_self, step_bad⟩, hok, fun hr => ?_, bad_errs⟩
  rw [hr.checked.2] at hok
  cases hok

end Discipline.Bounded
