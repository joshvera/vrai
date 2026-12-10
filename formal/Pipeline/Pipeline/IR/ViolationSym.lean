import Pipeline.IR.CheckSym
import Pipeline.Replay

/-!
# `findViolationSym`: a violation found on orbit representatives, as a concrete trace

The search of `verifyIRSym` keeps one state per orbit. `findViolationSym` runs the same search
and keeps, with each representative, the renaming that takes it to a state the model reaches
and the trace to that state: a successor `y` of a representative `x`, kept as its least
renaming `y.rename k`, is reached at `y` renamed as `x` is, so its renaming is that of `x`
after the inverse of `k`. The hints compose along the path, one composition per kept state,
and no state outside the quotient is searched.

The trace is in IR values. `liftTrace` reads it back as a trace of the Typed TLA model, one
evaluation of `next` per step, by choosing at each step the successor whose encoding is the
next IR state. Nothing here is trusted: the result goes to `replayInv`, `replayErr` and
`replayDead` (`Pipeline.Replay`), which check a trace step by step on Typed TLA, and
`refuteSym_sound` is `replay_refutes`. So there is no soundness theorem of symmetry for
violations. A state that is bad only for the evaluator under a symmetry (an error that only
exhaustive evaluation raises) gives a trace that does not replay: the verdict is then
inconclusive, and `refuteB` on the model without reduction remains.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Ctx Renaming)

/-- A representative, as the search reached it. -/
structure Reached where
  rep : SpockIR.Val
  /-- The renaming that takes `rep` to the state the trace ends in. -/
  ren : Renaming
  /-- A run of the model in IR values, newest first. -/
  trace : List SpockIR.Val

/-- Is the representative bad for the evaluator under a symmetry: an error, an invariant not
answered `true`, or a deadlock? -/
def badAtSym (c : Ctx) (x : SpockIR.Val) : Bool :=
  match c.successorsS x with
  | .ok l =>
    !c.prog.model.invariants.all (fun f => isOkTrue (c.predicateS f x)) ||
      (c.prog.model.deadlock && l.isEmpty)
  | .error _ => true

namespace FindSym

/-- Add the successors of `e` whose orbit is new, each with its renaming and its trace. -/
def expand (c : Ctx) (tbls : List Table) (e : Reached) (t : ITree) (acc : List Reached) :
    ITree × List Reached :=
  ((c.successorsS e.rep).toOption.getD []).foldl (fun (ta : ITree × List Reached) y =>
    match leastWith tbls y with
    | (x, k) => match Tree.ins cmpS x ta.1 with
      | (t', true) =>
        (t', ⟨x, e.ren.comp (Renaming.ofTable k).inv, y.rename e.ren :: e.trace⟩ :: ta.2)
      | (t', false) => (t', ta.2)) (t, acc)

def bfs (c : Ctx) (tbls : List Table) : Nat → List Reached → ITree → Option Reached
  | 0, _, _ => none
  | _, [], _ => none
  | fuel + 1, fr, t => match fr.find? (fun e => badAtSym c e.rep) with
    | some e => some e
    | none => match fr.foldl (fun (ta : ITree × List Reached) e => expand c tbls e ta.1 ta.2)
        (t, []) with
      | (t', nxt) => bfs c tbls fuel nxt.reverse t'.rebal

/-- The initial states, one per orbit. -/
def start (c : Ctx) (tbls : List Table) : ITree × List Reached :=
  ((c.initStatesS).toOption.getD []).foldl (fun (ta : ITree × List Reached) y =>
    match leastWith tbls y with
    | (x, k) => match Tree.ins cmpS x ta.1 with
      | (t', true) => (t', ⟨x, (Renaming.ofTable k).inv, [y]⟩ :: ta.2)
      | (t', false) => (t', ta.2)) (.leaf, [])

end FindSym

/-- A shortest run, in IR values and newest first, to a state whose representative is bad, if
the search on representatives finds one within `fuel` levels. -/
def findBadSym (c : Ctx) (tbls : List Table) (fuel : Nat) : List SpockIR.Val :=
  match FindSym.start c tbls with
  | (t, fr) => match FindSym.bfs c tbls fuel fr.reverse t.rebal with
    | some e => e.trace
    | none => []

/-- **An IR trace read back as a trace of the model** (both newest first): at each step, the
successor whose encoding is the next IR state. Empty when a step has none. -/
def liftTrace (M : Model) : List SpockIR.Val → List Val
  | [] => []
  | [w] => ((M.evA (fun _ => none) M.init).1.find? fun s => SpockIR.Val.eqB (enc s) w).toList
  | w :: rest => match liftTrace M rest with
    | s :: tr => match (M.evA (Model.env s) M.next).1.find? fun s' => SpockIR.Val.eqB (enc s') w with
      | some s' => s' :: s :: tr
      | none => []
    | [] => []

/-- **A violation found on representatives**, as a trace of the Typed TLA model: the hints
composed along the representatives' path. Untrusted; `[]` when none is found. -/
def findViolationSym (S : SymModel) (tbls : List Table := groupTables S.sym) (frame : Nat := 32)
    (fuel : Nat := 1000) : List Val :=
  match lowerSym S frame with
  | some c => liftTrace S.closed (findBadSym c tbls fuel)
  | none => []

/-- Some failing verdict holds on the trace `findViolationSym` returns. -/
def refuteSymB (S : SymModel) (tbls : List Table := groupTables S.sym) (frame : Nat := 32)
    (fuel : Nat := 1000) : Bool :=
  refutesB S.closed (findViolationSym S tbls frame fuel)

/-- **A violation found on representatives refutes `Safe`**: by the replay of its trace on the
Typed TLA model, with no theorem of symmetry. -/
theorem refuteSymB_sound {S : SymModel} {tbls : List Table} {frame fuel : Nat}
    (h : refuteSymB S tbls frame fuel = true) : ¬ Safe S.closed := refutesB_sound h

end Pipeline.IR
