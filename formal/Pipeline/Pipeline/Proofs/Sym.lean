import Pipeline.IR.ViolationSym
import Pipeline.Paxos
import Pipeline.LostUpdate

/-!
# Verdicts on orbit representatives, in the kernel

Each `…Sym_ir` is `verifyIRSym S = true`: lower, search on representatives under the evaluator
under a symmetry, and check closure up to renaming, in one term closed by `decide +kernel`.
`verifyIRSym_sound` turns it into `Safe S.closed`, a statement about the Typed TLA model.
Axioms: Lean's three. There is no symmetry certificate.

The negative tests follow: the plan's two-atom counterexample, hints that are not renamings of
the model, a constant the group does not fix, and a model that names a permuted atom.
-/

namespace Pipeline.Proofs

open TypedTLA
open Pipeline.IR
open SpockIR (Renaming)

/-! ### Paxos and lost update -/

theorem paxosOneSym_ir : verifyIRSym (Paxos.symModel Paxos.oneAcceptor) (fuel := 100) = true := by
  decide +kernel

/-- **Paxos `one_acceptor` under `symmetry = [Acceptor, Value]`**, as spock's model declares it
(25 representatives of 25 states: the group is trivial). -/
theorem paxosOneSym : Safe (Paxos.symModel Paxos.oneAcceptor).closed :=
  verifyIRSym_sound paxosOneSym_ir

theorem lostUpdateOneSym_ir : verifyIRSym (LostUpdate.symModel 1) (fuel := 100) = true := by
  decide +kernel

/-- Lost update, one process, under the symmetry of its processes. -/
theorem lostUpdateOneSym : Safe (LostUpdate.symModel 1).closed :=
  verifyIRSym_sound lostUpdateOneSym_ir

/-- Lost update, two processes: the invariant is violated, and the check on representatives
rejects, as `verifyIR` does (`lostUpdateTwo_ir`). -/
theorem lostUpdateTwoSym_rejected : verifyIRSym (LostUpdate.symModel 2) (fuel := 100) = false := by
  decide +kernel

/-- **The violation, found on representatives.** `findViolationSym` searches the 8
representatives of the 13 states and composes the hints along the path into a run of the
model; `replayInv` checks that run on Typed TLA: five states, the last with every process
done and `x ≠ 2`. -/
theorem lostUpdateTwoSym_violation :
    replayInv (LostUpdate.symModel 2).closed
      (findViolationSym (LostUpdate.symModel 2) (fuel := 100)) 0 = true := by
  decide +kernel

example : (findViolationSym (LostUpdate.symModel 2) (fuel := 100)).length = 5 ∧
    repCount (LostUpdate.symModel 2) (fuel := 100) = 8 ∧
    repCount (LostUpdate.symModel 2) [[]] (fuel := 100) = 13 := by decide +kernel

/-- The violation is a theorem about the Typed TLA model, by the replay alone. -/
theorem lostUpdateTwoSym_unsafe : ¬ Safe (LostUpdate.symModel 2).closed :=
  refuteSymB_sound (show refuteSymB (LostUpdate.symModel 2) (fuel := 100) = true by decide +kernel)

/-- Three processes: a run of seven states, found on 22 representatives of 84 states. -/
theorem lostUpdateThreeSym_unsafe : ¬ Safe (LostUpdate.symModel 3).closed :=
  refuteSymB_sound (show refuteSymB (LostUpdate.symModel 3) (fuel := 100) = true by decide +kernel)

/-! ### The two-atom counterexample (plan, "Symmetry")

Two initial states, the maps that send one atom to 1 and the other to 0, and the invariant
"some atom `a` has `1 / self[a] = 1`". The model is symmetric in its atoms. Short-circuit
evaluation answers `true` at the state whose first atom maps to 1 and errs at the other, which
is its renaming: a check of one representative by the plain evaluator would accept an unsafe
model. The evaluator under a symmetry runs the quantifier to its end, so it errs at both. -/

def symCx : SymModel where
  model := {
    init := .oneOf "p" (.var "Atoms")
      (.ret (.mapOf "a" (.var "Atoms")
        (.ite (.eq (.var "a") (.var "p")) (.intLit 1) (.intLit 0))))
    next := .ret (.var "self")
    invs := [.existsIn "a" (.var "Atoms")
      (.eq (.div (.intLit 1) (.mapIdx (.var "self") (.var "a"))) (.intLit 1))] }
  consts := [("Atoms", .setInsert (.atomLit 0) (.setInsert (.atomLit 1) .setEmpty))]
  sym := [(0, 2)]

/-- The model is not safe: the invariant errs at one of the two initial states. -/
theorem symCx_unsafe : ¬ Safe symCx.closed := refuteB_sound (fuel := 100) (by decide +kernel)

/-- **The counterexample is rejected.** -/
theorem symCx_rejected : verifyIRSym symCx (fuel := 100) = false := by decide +kernel

/-- **An error that only the evaluator under a symmetry raises is inconclusive.** The search
on representatives stops at the one initial state it keeps, where short-circuit evaluation
finds the invariant `true`: the run does not replay, and `refuteSymB` proves nothing. The
search without reduction finds the other initial state. -/
theorem symCx_inconclusive :
    refuteSymB symCx (fuel := 100) = false ∧ refuteB symCx.closed 100 = true := by
  decide +kernel

/-- At the representative, the plain evaluator finds the invariant `true` and the evaluator
under a symmetry does not: the exhaustive rule is what rejects. -/
theorem symCx_exhaustive :
    (lowerSym symCx 32).all (fun c =>
      let r : SpockIR.Val := .map [(.atom 0 0, .int 1), (.atom 0 1, .int 0)]
      inOrbit (groupTables symCx.sym) (searchSym c (groupTables symCx.sym) 100) r &&
        isOkTrue (c.predicate 1 r) && !isOkTrue (c.predicateS 1 r)) = true := by
  decide +kernel

/-! ### Lost update with a bound, on representatives -/

/-- Lost update with the invariant `x ≤ n`, which holds, under the symmetry of its processes. -/
def lostBound (n : Nat) : SymModel :=
  { LostUpdate.symModel n with
    model := { LostUpdate.model n true with
      invs := [.le (LostUpdate.x LostUpdate.self) (LostUpdate.int n)] } }

theorem lostBound3_ir : verifyIRSym (lostBound 3) (fuel := 100) = true := by decide +kernel

/-- **Three processes, on representatives**: 22 of 84 states, the group has six renamings. -/
theorem lostBound3 : Safe (lostBound 3).closed := verifyIRSym_sound lostBound3_ir

example : repCount (lostBound 3) (fuel := 100) = 22 ∧
    repCount (lostBound 3) [[]] (fuel := 100) = 84 := by decide +kernel

/-! ### Hints are checked -/

/-- **A hint that moves atoms outside the declared symmetry is rejected**: the model permutes
block 0, and the table exchanges two atoms of block 1. -/
theorem hintOutside_rejected :
    verifyIRSym (lostBound 3) [[(1, List.range blockSize ++ [17, 16])]] (fuel := 100) = false := by
  decide +kernel

/-- **A table that is not a permutation renames nothing**, by construction: `[0, 0]` would
merge two atoms. -/
theorem junkHint_identity (i : Nat) : (Renaming.ofTable [(0, [0, 0])]).f 0 i = i := by
  have : SpockIR.tblGood [0, 0] (SpockIR.tblInv [0, 0]) = false := by decide
  simp [Renaming.ofTable, SpockIR.permF, this]

/-- With such a table as the only hint nothing is identified (84 representatives, as with the
identity alone), and the verdict stands. -/
theorem junkHint_harmless :
    verifyIRSym (lostBound 3) [[(0, [0, 0])]] (fuel := 100) = true ∧
      repCount (lostBound 3) [[(0, [0, 0])]] (fuel := 100) = 84 := by
  decide +kernel

/-! ### Constants are fixed by the group, and atoms are not named -/

/-- `lostBound 3` with one more constant, a set of one process. No part reads it. -/
def withBoss : SymModel :=
  { lostBound 3 with
    consts := (lostBound 3).consts ++ [("Boss", .setInsert (.atomLit 0) .setEmpty)] }

/-- **A constant that the group does not fix is rejected**, read or not: a renaming moves
`Boss`. -/
theorem constNotFixed_rejected : verifyIRSym withBoss (fuel := 100) = false := by decide +kernel

/-- The same model passes without the symmetry. -/
theorem constFixed_accepted : verifyIRSym { withBoss with sym := [] } (fuel := 100) = true := by
  decide +kernel

/-- **A model that names an atom of a permuted type is rejected**: the literal `Proc` of
`LostUpdate.model`, with the processes declared permuted. -/
theorem namedAtom_rejected :
    verifyIRSym { lostBound 3 with model := { (lostBound 3).model with
      init := LostUpdate.init 3 false } } (fuel := 100) = false := by
  decide +kernel

end Pipeline.Proofs

#print axioms Pipeline.IR.verifyIRSym_sound
#print axioms Pipeline.Proofs.lostBound3
#print axioms Pipeline.Proofs.symCx_rejected
#print axioms Pipeline.IR.refuteSymB_sound
#print axioms Pipeline.Proofs.lostUpdateTwoSym_violation
#print axioms Pipeline.Proofs.lostUpdateThreeSym_unsafe
