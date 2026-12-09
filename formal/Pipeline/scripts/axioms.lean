import Lean
import Pipeline
import Pipeline.Proofs.Big
open Lean Core

/-! Fails unless every theorem uses only Lean's three axioms, plus, for the compiled verdicts
listed in `native`, the one axiom `native_decide` adds for that theorem. -/

def std : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]

def kernel : List Lean.Name := [``Pipeline.checkTree_sound, ``Pipeline.rep_sound,
  ``Pipeline.verifyK_sound, ``Pipeline.verifyN_sound, ``Pipeline.replay_refutes,
  ``Pipeline.refuteB_sound, ``Pipeline.Proofs.tokenRing33, ``Pipeline.Proofs.tokenRing44,
  ``Pipeline.Proofs.paxosOne, ``Pipeline.Proofs.lostUpdateOne, ``Pipeline.Proofs.lostUpdateTwo,
  ``Pipeline.stab_rep, ``Pipeline.leadsTo_rep, ``Pipeline.stab_sound, ``Pipeline.leadsTo_sound,
  ``Pipeline.verifyStabK_sound, ``Pipeline.verifyLeadsK_sound, ``Pipeline.verifyStabN_sound,
  ``Pipeline.verifyLeadsN_sound, ``Pipeline.Proofs.tokenRingStab33,
  ``Pipeline.Proofs.tokenRingLeads33]

def native : List Lean.Name := [``Pipeline.Proofs.tokenRing55, ``Pipeline.Proofs.tokenRing66,
  ``Pipeline.Proofs.paxosThree, ``Pipeline.Proofs.paxosThreeBallots,
  ``Pipeline.Proofs.tokenRingStab55, ``Pipeline.Proofs.tokenRingStab66]

#eval show CoreM Unit from do
  for n in kernel ++ native do
    let axs ← collectAxioms n
    for a in axs do
      let ok := std.contains a ||
        (native.contains n && a.toString.startsWith s!"{n}._native.native_decide.ax_")
      unless ok do throwError "{n} depends on {a}"
    IO.println s!"{n}: {axs.toList}"
