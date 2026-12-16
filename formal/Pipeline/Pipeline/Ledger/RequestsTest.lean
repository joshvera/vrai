import Pipeline.Ledger.Requests
import Pipeline.Surface.GenG.Ewd998
import Pipeline.Surface.GenG.LockHs
import Surface.Json
import Lean.CoreM
import Lean.Util.CollectAxioms

/-! Experimental F0017 / F0023. Obligations can fail when ordinary
invariants pass, and even when every reachable state is good. -/

namespace Pipeline.Ledger.Obligations.Controls
open TypedTLA

def bound : List Expr := [.le (.var "self") (.intLit 1)]

/-- Zero loops. From the unreachable state one, the next state is two. -/
def loop : Model :=
  { init := .ret (.intLit 0)
    next := .ret (.ite (.eq (.var "self") (.intLit 0)) (.intLit 0) (.intLit 2))
    invs := [.boolLit true] }

theorem notInductive : ¬ Induction loop bound := by
  intro h
  have inside : Inside loop bound (.int 1) :=
    ⟨rfl, (post_iff ..).mp (by decide +kernel)⟩
  have step : loop.NextC (.int 1) (.int 2) := ⟨List.mem_cons_self, rfl⟩
  have reject : post loop bound (.int 2) = false := by decide +kernel
  exact Bool.false_ne_true (reject.symm.trans ((post_iff ..).mpr (h.step _ _ inside step)))

def down : Model :=
  { init := .ret (.intLit 2), next := .ret (.intLit 1), invs := []
    fairness := [⟨false, .ret (.intLit 1)⟩] }

def flat : Level := ⟨.intLit 1, 0⟩

theorem nondecreasing :
    ¬ Rule down (fun _ => True) (fun _ => True) (fun _ _ => True) flat := by
  intro h
  have step : down.NextC (.int 2) (.int 1) := ⟨List.mem_cons_self, rfl⟩
  have reject : flat.edge down (.int 2) (.int 1) = false := by decide +kernel
  exact Bool.false_ne_true (reject.symm.trans (h.step _ _ trivial trivial trivial step
    (by decide) trivial))

/-- A clean next action does not protect a separate weakly fair helper.
At x = 2 the first branch returns 1 and the second overflows. -/
def helper (offset : Int) : Fair :=
  ⟨false, .any [.ret (.intLit 1), .ret (.add (.intLit offset) (.var "self"))]⟩

def mixed : Model :=
  { down with cfg := { ints := .checked64 }
              invs := [.le (.intLit 1) (.var "self"), .le (.var "self") (.intLit 2)]
              fairness := [helper 9223372036854775807] }

def byState : Level := ⟨.var "self", 0⟩

/-- The move from 2 to 1 reaches the goal, so the edge premise of
`Rule.step` does not apply. Reject at the waiting node itself, and
independently at the goal where closure still checks the helper. -/
theorem mixedRejected :
    ¬ Rule mixed (Inside mixed mixed.invs)
      (fun s => TrueAt mixed (.eq (.var "self") (.intLit 2)) s ∧
        ¬ TrueAt mixed (.eq (.var "self") (.intLit 1)) s)
      (fun _ _ => True) byState ∧
    ¬ Closure mixed (Inside mixed mixed.invs) := by
  constructor
  · intro h
    obtain ⟨a, ha, node⟩ := h.node
    have eq : some (helper 9223372036854775807) = some a := ha
    cases Option.some.inj eq
    have inside : Inside mixed mixed.invs (.int 2) :=
      ⟨rfl, (post_iff ..).mp (by decide +kernel)⟩
    have ok := (node (.int 2) inside ⟨rfl, by unfold TrueAt; decide +kernel⟩).2.1
    exact Bool.false_ne_true ok.symm
  · intro h
    have inside : Inside mixed mixed.invs (.int 1) :=
      ⟨rfl, (post_iff ..).mp (by decide +kernel)⟩
    exact Bool.false_ne_true (h (helper 9223372036854775807) List.mem_cons_self _ inside).1.symm

def controls : Except String Unit := do
  let s := Val.int 2
  let t := Val.int 1
  let clean := { mixed with fairness := [helper 0] }
  unless mixed.evA (Model.env s) mixed.next == ([t], false) &&
      mixed.evA (Model.env s) (helper 9223372036854775807).act == ([t], true) &&
      byState.edge clean s t do throw "expected a clean step and a mixed helper"
  if byState.edge mixed s t then throw "a successful helper move masked checked overflow"
  unless verifyCK (explicit loop bound) 4 do throw "reachable loop falsely rejected"
  let bad := { loop with next := .ret (.intLit 2) }
  unless verifyCK bad 4 && !verifyCK (explicit bad bound) 4 do
    throw "inductive-only predicate lost on a reachable successor"
  let cut := { bad with constraints := bound }
  unless verifyCK cut 4 && !verifyCK (explicit cut bound) 4 do
    throw "inductive-only predicate lost on an excluded successor"
  let edge := fun e => Level.edge ⟨e, 0⟩ down (.int 2) (.int 1)
  unless edge (.var "self") && !edge flat.rank && !edge (.intLit (-1)) &&
      !edge (.var "missing") && !edge (.sub (.intLit 2) (.var "self")) do
    throw "rank must be defined, natural and decrease on a helper step"
  let other := { down with fairness := [⟨false, .ret (.intLit 0)⟩] }
  unless flat.edge other (.int 2) (.int 1) && !flat.edge loop (.int 2) (.int 1) do
    throw "a flat non-helper step is allowed, a missing helper is not"

open Pipeline.Surface

private def routing : Except String Unit := do
  let a := "Spec::main"
  let b := "State::live"
  let goals := [(a, Target.refinement down (.var "self")),
                (b, Target.leads (.boolLit true) (.boolLit false))]
  let r : RankingD := ⟨a, [⟨none, [⟨.fn (.var "self"), some 0⟩]⟩]⟩
  let s := { r with target := b }
  let [d, e] ← lowerAll goals [s, r] | throw "lost a ranking"
  unless d.name == b && e.name == a && (d.target matches .leads ..) &&
      (e.target matches .refinement ..) do throw "misrouted target"
  for bad in [[], [r,r], [s, { r with target := "Wrong::live" }], [s, { r with cases := [] }],
      [{ r with cases := [⟨none, [⟨.fn (.var "self"), some 1⟩]⟩] }]] do
    if (lowerAll goals bad).isOk then throw "invalid or partial request accepted"
  if (lowerAll (goals ++ goals) [r]).isOk then throw "ambiguous target accepted"

/-- Exercise resolution and inherited settings on the checked source graph.
No theorem about the truth of these models is assumed or inferred. -/
private def corpus : Except String Unit := do
  let lock ← Lean.Json.parse GenG.lockHs >>= _root_.Surface.decodeGraph
  let hs ← read lock "two_procs"
  let ps ← hs.predicates
  unless ps.length == 4 && hs.untranslated == ["refines"] && !hs.demands.isOk do
    throw "lost lock predicate or credited a refinement"
  let g ← Lean.Json.parse GenG.ewd998 >>= _root_.Surface.decodeGraph
  for name in ["small", "small_live", "four", "five", "six"] do
    let v ← read g name
    let xs ← v.predicates
    unless xs.length == 4 do throw s!"{name}: expected types plus three predicates"
    if name == "small" then
      unless v.untranslated.isEmpty && !v.demands.isOk do throw "invented ranking"
    else
      let [a, b] ← v.demands | throw s!"{name}: missing ranking"
      unless a.name == "async_termination_detection::main" && (a.target matches .refinement ..) &&
          b.name == "State::liveness" && (b.target matches .leads ..) &&
          a.level.rank == b.level.rank && v.untranslated == ["refines"] do
        throw s!"{name}: wrong target, rank or remaining requests"
      let missing := { v with demands := .error "unsupported" }
      unless missing.untranslated == ["refines", "rankings"] do throw "lost unsupported rankings"
      let failed := { v with predicates := .error "bad predicate" }
      if (failed.check 1).isOk || failed.untranslated != v.translation.ignored then
        throw "failed predicate allowed credit"

#eval show Lean.CoreM Unit from do
  for test in [controls, routing, corpus] do
    if let .error msg := test then throwError "request controls: {msg}"
  IO.println "Induction and ranking controls passed"
  let audited := [``explicit_holds, ``explicit_iff, ``Induction.closed, ``Induction.certificate,
    ``post_iff, ``Level.value_iff, ``Level.edge_iff, ``sub, ``Rule.exitRep, ``Leads.sound, ``Refines.sound,
    ``source, ``Demand.sound, ``exact_level, ``complete, ``translated, ``projection, ``refused,
    ``View.check_sound, ``ranked, ``notInductive, ``nondecreasing, ``mixedRejected]
  unless audited.length == 23 && audited.eraseDups.length == 23 do
    throwError "expected 23 distinct obligation declarations"
  for n in audited do
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on {a}"
    IO.println s!"{n}: {axs.toList}"

end Pipeline.Ledger.Obligations.Controls
