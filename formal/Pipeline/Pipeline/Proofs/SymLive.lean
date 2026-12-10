import Pipeline.IR.LiveSym
import Pipeline.LostUpdate

/-!
# Liveness on orbit representatives, in the kernel

`verifyStabSym S P = true` and `verifyLeadsSym S P Q = true`, closed by `decide +kernel`, and
what the two checks reject. Axioms: Lean's three.
-/

namespace Pipeline.Proofs

open TypedTLA
open Pipeline.IR

/-! ### Lost update: every process finishes -/

/-- `all p: Proc { pc[p] == Done }`. -/
def allDone : Expr :=
  .forallIn "p" (.var "Proc") (.eq (.mapIdx (LostUpdate.pc LostUpdate.self) (.var "p")) (.intLit 2))

/-- Lost update without its invariant, under the symmetry of its processes. -/
def lostLive (n : Nat) : SymModel :=
  { LostUpdate.symModel n with model := { LostUpdate.model n true with invs := [] } }

theorem lostLive3_stab_ir : verifyStabSym (lostLive 3) allDone (fuel := 100) = true := by
  decide +kernel

/-- **`◇□ all done` for three processes, on representatives** (22 of 84 states). -/
theorem lostLive3_stab :
    Stab (lostLive 3).closed (bindE (lostLive 3).consts allDone) :=
  (verifyStabSym_sound lostLive3_stab_ir).2

theorem lostLive3_leads_ir :
    verifyLeadsSym (lostLive 3) (.eq (LostUpdate.x LostUpdate.self) (.intLit 0)) allDone
      (fuel := 100) = true := by
  decide +kernel

/-- **`x == 0 ~> all done` for three processes, on representatives.** -/
theorem lostLive3_leads :
    LeadsTo (lostLive 3).closed
      (bindE (lostLive 3).consts (.eq (LostUpdate.x LostUpdate.self) (.intLit 0)))
      (bindE (lostLive 3).consts allDone) :=
  (verifyLeadsSym_sound lostLive3_leads_ir).2

/-- A false `◇□` and a false `~>` are rejected: `x` does not stay `0`, and no state has
`x == 4`. -/
theorem lostLive3_false_rejected :
    verifyStabSym (lostLive 3) (.eq (LostUpdate.x LostUpdate.self) (.intLit 0)) (fuel := 100) = false ∧
    verifyLeadsSym (lostLive 3) (.eq (LostUpdate.x LostUpdate.self) (.intLit 0))
      (.eq (LostUpdate.x LostUpdate.self) (.intLit 4)) (fuel := 100) = false := by
  decide +kernel

/-! ### A step `s → π s`: a self-loop of the quotient

A token moves between three interchangeable holders. Every state is a renaming of every other,
so the quotient has one node, and every step is `s → π s` with `π s ≠ s`. -/

def pass : SymModel where
  model := {
    deadlock := false
    init := .oneOf "p" (.var "Proc") (.ret (.var "p"))
    next := .oneOf "q" (.var "Proc")
      (.req (.not (.eq (.var "q") (.var "self"))) (.ret (.var "q")))
    invs := [] }
  consts := [("Proc", LostUpdate.procLit 3)]
  sym := [(0, 3)]

/-- One representative; its two successors are renamings of it and are not it. -/
example : (lowerSym pass 32).all (fun c =>
    let t := searchSym c (groupTables pass.sym) 100
    t.toList.length == 1 && t.toList.all fun x =>
      (movesOf ((c.successorsS x).toOption.getD []) x).length == 2 &&
        movesQ c (groupTables pass.sym) x == [x, x]) = true := by
  decide +kernel

/-- The token is always held: the cycle is inside `P`, where a step need not lower the rank. -/
theorem pass_held : verifyStabSym pass (.eq (.var "self") (.var "self")) (fuel := 100) = true := by
  decide +kernel

/-- **A cycle `s → π s` outside `P` is rejected.** The step is a move, classified before
renaming, and its target has the rank of its source. (Here the property is false. Dropping
the self-loops of the quotient would leave the representative without moves.) -/
theorem passCycle_rejected :
    verifyStabSym pass (.not (.eq (.var "self") (.var "self"))) (fuel := 100) = false ∧
    verifyLeadsSym pass (.eq (.var "self") (.var "self"))
      (.not (.eq (.var "self") (.var "self"))) (fuel := 100) = false := by
  decide +kernel

/-! ### The rank is read at the orbit -/

/-- The `pc` of process `i` in an IR state of lost update. -/
def pcAt (i : Nat) : SpockIR.Val → Nat
  | .tuple [_, .tuple [.map es, _]] =>
    match es.find? (fun e => eqI e.1 (.atom 0 i)) with
    | some (_, .int k) => k.toNat
    | _ => 0
  | _ => 0

/-- The steps left: a rank that renaming the processes does not change. -/
def stepsLeft (x : SpockIR.Val) : Nat := 4 - pcAt 0 x - pcAt 1 x

/-- A rank that names a process: higher while process 1 has not started. On the states
themselves it is a rank as good as `stepsLeft`. -/
def namedRank (x : SpockIR.Val) : Nat := stepsLeft x + if pcAt 1 x = 0 then 100 else 0

/-- `checkStabSym` for lost update with two processes, on the tree that the hints `search`
find, with the hints `check` and the rank `rk`. -/
def stabWith (search check : List Table) (rk : SpockIR.Val → Nat) : Bool :=
  match lowerSym (lostLive 2) 32, lowerVal (lostLive 2) 32 allDone with
  | some c, some cP => checkStabSym c cP check (searchSym c search 100) rk
  | _, _ => false

/-- **A rank that is not orbit-invariant is rejected.** On all the states with the identity as
the only hint, both ranks pass. With the group as hints, `stepsLeft` passes, on the states and
on the representatives, and `namedRank` does not: the move from "process 1 has read" to
"process 1 has written" is a renaming of "process 0 has written", whose rank is higher. -/
theorem namedRank_rejected :
    stabWith [[]] [[]] stepsLeft = true ∧ stabWith [[]] [[]] namedRank = true ∧
    stabWith [[]] (groupTables [(0, 2)]) stepsLeft = true ∧
    stabWith (groupTables [(0, 2)]) (groupTables [(0, 2)]) stepsLeft = true ∧
    stabWith [[]] (groupTables [(0, 2)]) namedRank = false := by
  decide +kernel

end Pipeline.Proofs

#print axioms Pipeline.IR.checkStabSym_sound
#print axioms Pipeline.IR.checkLeadsSym_sound
#print axioms Pipeline.Proofs.lostLive3_stab
#print axioms Pipeline.Proofs.lostLive3_leads
#print axioms Pipeline.Proofs.passCycle_rejected
#print axioms Pipeline.Proofs.namedRank_rejected
