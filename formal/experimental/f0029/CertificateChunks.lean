import CertificateTree
import Lean.Elab.Tactic.Basic

namespace F0029.Certificate
open Pipeline TypedTLA

/-- The offset skips only checks already discharged. Membership always
uses the entire tree, including successors in other blocks. -/
def remaining (m : Model) (t : VTree) (start : Nat) : Bool :=
  (t.toList.drop start).all (checkAt m t)

def block (m : Model) (t : VTree) (start width : Nat) : Bool :=
  ((t.toList.drop start).take width).all (checkAt m t)

theorem checkList (m : Model) (t : VTree) (hg : checkGlobal m t = true)
    (localChecks : remaining m t 0 = true) : checkTree m t = true := by
  have walk (p : Val → Bool) (u : VTree) : u.all p = u.toList.all p := by
    induction u with
    | leaf => rfl
    | node l x r ihl ihr => simp [Tree.all, Tree.toList, ihl, ihr, Bool.and_assoc]
  simp only [remaining, List.drop_zero] at localChecks
  rw [checkTree, hg, walk, localChecks]
  rfl

theorem checkParts {m : Model} {t : VTree} {start : Nat} (width : Nat)
    (a : block m t start width = true) (b : remaining m t (start + width) = true) :
    remaining m t start = true := by
  unfold block at a
  unfold remaining at b ⊢
  rw [← List.take_append_drop width (t.toList.drop start), List.all_append, List.drop_drop, a, b]
  rfl

/-- Work units are a scheduling heuristic only. Charge a base for
evaluation, plus one unit per membership lookup. Never split one state. -/
def plan (m : Model) (t : VTree) (budget := 640) : Array Nat := Id.run do
  let mut widths := #[]
  let mut cost := 0
  let mut n := 0
  for v in t.toList do
    let work := 8 + (m.evA (Model.env v) m.next).1.length
    if n > 0 && cost + work > budget then
      widths := widths.push n
      n := 0
      cost := 0
    n := n + 1
    cost := cost + work
  return if n == 0 then widths else widths.push n

open Lean Elab Tactic

/-- Widths are untrusted. A short schedule leaves a larger final proof.
Even an empty schedule must check every state and the global conditions. -/
def discharge (widths : Array Nat) : TacticM Unit := do
  evalTactic (← `(tactic| refine checkList _ _ (by decide +kernel) ?_))
  for n in widths.pop do
    let width := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| refine checkParts $width (by decide +kernel) ?_))
  evalTactic (← `(tactic| decide +kernel))

def certify (m : Model) (t : VTree) : TacticM Unit := do
  let widths := plan m t
  logInfo m!"P5 {t.toList.length} states in {widths.size} chunks: {widths.toList}"
  discharge widths

#print axioms checkList
#print axioms checkParts
end F0029.Certificate
