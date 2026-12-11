import Discipline.BridgeConstraint

/-!
# The bridge's hypotheses, on a model's IR

`Discipline.BridgeCheck` decides `Emitted` and `SafeG` given the labels, the initial handle, a
guard and a list of states. This file finds those for an exported model, within the model's
constraints (`conGuard`, `Discipline.BridgeConstraint`), and runs the checks, so the
`discipline` executable can report them for every corpus model (`ci/discipline.sh`).

* Labels: the single action `next`, the model as the engine reads it.
* Fuel: `maxDepth`, the engine's depth bound.
* Handle: the carrier of the first initial state the evaluator lists (`emittedB` then checks
  that every initial state holds it).
* States: the states the engine expands. The closure of the initial states that hold the state
  constraints under the steps of `next` that the constraints keep (`closeUnder`), given up
  beyond `cap` states. A successor the constraints exclude is listed and not expanded. The
  closure is a search and is not trusted: `invariantGB` checks its result.

`bridgeCheck` is `pass` exactly when `emittedB`, `invariantGB` at `conGuard` and `conDefinedB`
hold of what it found (`bridgeCheck_pass`), so `ofIR_behaviourC_checked` applies: the
behaviours of the model with effects within the constraints are the IR's `Init ∧ □[Next]`
within the constraints, and no constraint the engine evaluates fails with an error. For a model
without constraints this is the unconstrained statement (`irSpecC_isBehavior_iff`,
`irBehaviorC_eq`). The executable evaluates these functions with compiled code. The token ring
and the bounded counter have the checks evaluated by the kernel (`Discipline.BridgeTokenRing`,
`Discipline.BridgeBounded`).
-/

namespace Discipline

open SpockIR

/-- What the bridge's hypotheses come to on one model. -/
inductive BridgeVerdict where
  /-- `emittedB` and `invariantB` hold; the number of states of the invariant. -/
  | pass (states : Nat)
  /-- A check fails, or the evaluator reports an error. -/
  | fail (why : String)
  /-- More than `cap` reachable states: `Safe` is not decided. -/
  | tooBig (cap : Nat)

/-- Add to `seen` the values of `ss` it lacks; the second component lists those added. -/
def addNew (seen : List Val) (ss : List Val) : List Val × List Val :=
  ss.foldl (fun acc s => if acc.1.any (valEq s) then acc else (s :: acc.1, s :: acc.2)) (seen, [])

/-- Close `seen` under the steps of `next` that `G` keeps, from the states of `front`, in at
most `n` evaluations of `next`; `none` beyond `cap` states. -/
def closeUnder (c : Ctx) (fuel cap : Nat) (G : Guard) :
    Nat → List Val → List Val → Except Err (Option (List Val))
  | 0, _, _ => .ok none
  | _, seen, [] => .ok (some seen)
  | n + 1, seen, s :: front =>
    match runAction c fuel c.prog.model.next [s] with
    | .error e => .error e
    | .ok ss =>
      let (seen', new) := addNew seen (ss.filter (G.step s))
      if seen'.length > cap then .ok none else closeUnder c fuel cap G n seen' (new ++ front)

/-- What `bridgeCheck` decides, where it gets that far: the checks of the bridge within the
constraints, on the handle `t₀` and the states `states`. -/
def bridgeB (L : Layout) (c : Ctx) (t₀ : Val) (states : List Val) : Bool :=
  emittedB L c maxDepth [(L.prog.model.next, [])] t₀ &&
    invariantGB c maxDepth [(L.prog.model.next, [])] (conGuard c) states &&
    conDefinedB c maxDepth [(L.prog.model.next, [])] states

/-- The handle and the states the checks are run on: the carrier of the first initial state,
and the closure of the initial states the constraints keep under the steps of `next` they
keep. -/
def bridgeInput (L : Layout) (c : Ctx) (cap : Nat) : Except String (Val × Option (List Val)) :=
  match runAction c maxDepth c.prog.model.init [] with
  | .error e => .error s!"init fails: {e.kind}: {e.msg}"
  | .ok [] => .error "no initial state"
  | .ok (s :: ss) =>
    match carrierL L.cf s with
    | none => .error "an initial state has no carrier"
    | some t₀ =>
      let (seen, new) := addNew [] ((s :: ss).filter (conGuard c).init)
      match closeUnder c maxDepth cap (conGuard c) (cap + 2) seen new with
      | .error e => .error s!"next fails at a state the engine expands: {e.kind}: {e.msg}"
      | .ok states => .ok (t₀, states)

/-- **The bridge's hypotheses on one model**, for `next` at `maxDepth`, within the model's
constraints. -/
def bridgeCheck (L : Layout) (c : Ctx) (cap : Nat) : BridgeVerdict :=
  match bridgeInput L c cap with
  | .error why => .fail why
  | .ok (_, none) => .tooBig cap
  | .ok (t₀, some states) =>
    if bridgeB L c t₀ states then .pass states.length
    else if !opsPairB L then .fail "an operation with a result does not yield a pair (OpsPair)"
    else if !labelB L (L.prog.model.next, []) then .fail "next is refused by the discipline check"
    else if !initsB c maxDepth L.cf t₀ then .fail "the initial states hold different handles"
    else if !conDefinedB c maxDepth [(L.prog.model.next, [])] states then
      .fail "a constraint fails with an error at a state the engine checks"
    else .fail "the closure under next is not an invariant without failing runs"

/-- **A pass is the checks.** With `c.prog = L.prog`, `ofIR_behaviourC_checked` then gives the
behaviours of the model with effects within the constraints as the IR's, and
`conDefined_of_check` that no constraint the engine evaluates fails with an error. -/
theorem bridgeCheck_pass {L : Layout} {c : Ctx} {cap n : Nat} (h : bridgeCheck L c cap = .pass n) :
    ∃ t₀ states, emittedB L c maxDepth [(L.prog.model.next, [])] t₀ = true ∧
      invariantGB c maxDepth [(L.prog.model.next, [])] (conGuard c) states = true ∧
      conDefinedB c maxDepth [(L.prog.model.next, [])] states = true := by
  unfold bridgeCheck at h
  split at h
  · cases h
  · cases h
  · next t₀ states _ =>
    by_cases hb : bridgeB L c t₀ states = true
    · exact ⟨t₀, states, by simpa [bridgeB, and_assoc] using hb⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      repeat' split at h
      all_goals cases h

end Discipline
