/-
Quotient certificates for Spock models with a symmetry (F0015 §4): the checked mode of
`Cert/Sym.lean` instantiated on the Spock `World` of `Cert/Spock.lean`. The fast mode, a
check of the representatives alone, is `certifyQS` (`Cert/SpockSymFair.lean`).

A `QFile` is a `File` over orbit representatives plus the group, listed as renamings of atoms,
and per initial state and per edge the index of a renaming. `certifyQ` runs the full check of
the orbit unfolding (`Ren.ucheck`), evaluator totality at every unfolded node, and the
non-vacuity check on the unfolded graph. Neither the
renamings nor the group are trusted: `Ren` has no laws, so a wrong renaming, a missing group
element or a model that is not symmetric fails the check; it never passes a wrong one.

The renaming of values is the structural `SpockIR.Val.rename` of a table (`rn`); it
re-canonicalises sets and maps, so renamed states compare by `DecidableEq Val`. The group's
product and inverse are found among the listed elements (`QFile.grpS`). `certifyQS` uses the
same group and renamings. Both modes run the non-vacuity check of `certify` on the unfolded
graph (`QFile.nonvacuousU`). The Lean evaluator short-circuits `all`, `any` and `enabled` in
domain order, while the engine runs them to the end under a symmetry (RFD0007); a state whose
error depends on atom names fails `totalU`, which is the safe side.
Std only, Lean 4.36.
-/
import Cert.Spock
import Cert.Sym

namespace SpockCert

open SpockIR LeslieSim

/-! ### Renamings of atoms -/

/-- A renaming: for each permuted type, the image of each atom index. Types not listed and
    indices past the list are fixed. -/
abbrev Renaming := List (TypeId × List Nat)

/-- The renaming of values a table gives (`SpockIR.Renaming.ofTable`): rename every atom,
    then restore the canonical order of sets and maps. A table that is not a permutation
    renames nothing. -/
def rn (t : Renaming) (v : Val) : Val := SpockIR.Val.rename (.ofTable t) v

/-- Where a table sends atom `i` of type `t`. -/
def fOf (tb : Renaming) (t : TypeId) (i : Nat) : Nat := (SpockIR.Renaming.ofTable tb).f t i

/-- What a symmetric certificate adds to a `File`: the group (element `0` is the identity,
    element `k + 1` is `grp[k]`), and per initial state and per edge an element. -/
structure QFile extends File where
  grp : Array Renaming
  ig : Array Nat
  pi : Array (Array Nat)

namespace QFile
variable (F : QFile)

abbrev GE := Fin (F.grp.size + 1)

def toG (k : Nat) : F.GE := if h : k < F.grp.size + 1 then ⟨k, h⟩ else ⟨0, Nat.succ_pos _⟩

def ren (g : F.GE) : Renaming := if g.val = 0 then [] else F.grp.getD (g.val - 1) []

/-! The group of a certificate. Its product and inverse are found among the listed elements,
as functions on atoms; nothing here is trusted (`Ren` has no laws). `grpOK`
(`Cert/SpockSymFair.lean`) checks that the list is closed under both. -/

/-- The types the group's tables list, and a bound on the atoms they move. -/
def tblTypes : List TypeId := F.grp.toList.flatMap fun tb => tb.map (·.1)
def tblBound : Nat := (F.grp.toList.flatMap fun tb => tb.map (·.2.length)).foldl max 0

/-- Element `k` is `a` after `b`, as functions on atoms. -/
def isComp (k a b : F.GE) : Bool :=
  F.tblTypes.all fun t => (List.range F.tblBound).all fun i =>
    fOf (F.ren k) t i == fOf (F.ren a) t (fOf (F.ren b) t i)

/-- Element `k` undoes `a`. -/
def isInv (k a : F.GE) : Bool :=
  F.tblTypes.all fun t => (List.range F.tblBound).all fun i =>
    fOf (F.ren k) t (fOf (F.ren a) t i) == i

/-- The product and the inverse, found among the elements; the identity if none is listed
    (then `grpOK` fails). -/
def mulS (a b : F.GE) : F.GE :=
  ((List.finRange (F.grp.size + 1)).find? fun k => F.isComp k a b).getD (F.toG 0)

def invS (a : F.GE) : F.GE :=
  ((List.finRange (F.grp.size + 1)).find? fun k => F.isInv k a).getD (F.toG 0)

/-- The group of the certificate, with the product and inverse found by `mulS` and `invS`. -/
def grpS : Grp where
  G := F.GE
  one := F.toG 0
  mul := F.mulS
  inv := F.invS
  elems := List.finRange _
  mem := List.mem_finRange

/-- Rename an instance by a renaming `ρ` of values: rename its binders and look up the
    instance of the same condition with those binders. Unfound: the instance itself (only
    completeness depends on this). -/
def renInst (insts : Array Inst) (ρ : Val → Val) (i : Fin insts.size) : Fin insts.size :=
  let x := insts[i]
  let bs := x.binders.map ρ
  match (List.finRange insts.size).find? (fun j =>
      insts[j].fairness == x.fairness && decide (insts[j].binders = bs)) with
  | some j => j
  | none => i

/-- Element `g` on the instances: `renInst` with the structural renaming. -/
def actI (insts : Array Inst) (g : F.GE) : Fin insts.size → Fin insts.size :=
  renInst insts (rn (F.ren g))

/-- The renamings of a certificate: states of the model and of the spec by the structural
    renaming of the element's table, instances by `actI`. -/
def renS (F : QFile) (w : World) : Ren w.oracle F.grpS where
  S := fun g => rn (F.ren g)
  A := fun g => rn (F.ren g)
  I := F.actI w.spec
  K := F.actI w.helpers

def qcert (w : World) : QCert Val Val w.I w.K F.GE :=
  { F.toFile.lcert w with
    ig := fun k => F.toG (F.ig.getD k 0)
    pi := fun n j => F.toG ((F.pi.getD n #[]).getD j 0) }

/-- The states of the unfolding, `g • st n` for every node and element. -/
def unfolded (w : World) : Array Val :=
  ((List.range F.st.size).flatMap fun n =>
    (List.finRange (F.grp.size + 1)).map fun g =>
      (F.renS w).S g ((F.qcert w).st n)).toArray

end QFile

/-- Refuse constraints and views, not a symmetry alone. -/
def World.symOnly (w : World) (m : Model) : World :=
  { w with refused := !m.constraints.isEmpty || !m.stepConstraints.isEmpty || m.view.isSome }

/-- A World for a model whose only reduction is a symmetry: like `World.ofProgram`, but a
    symmetry alone is not refused (constraints and views still are). -/
def World.ofProgramQ (pj : Lean.Json) (k : Nat) : Except String World := do
  let w ← World.ofProgram pj k
  let prog ← decodeProgram pj
  return w.symOnly prog.model

/-- As `World.ofProgramQ`, from the program as a term (for the kernel). -/
def World.ofIRQ (prog : Program) (k : Nat) : Except String World :=
  (World.ofIR prog k).map (·.symOnly prog.model)

namespace QFile

/-- The non-vacuity check of a symmetric certificate (`LiveOracle.nonvacuous`, Closure.lean),
    on the orbit unfolding: the model has an initial state and its fairness is machine closed
    on the unfolded graph. Both symmetric modes run it. The unfolded graph is computed from
    the quotient, so the time is that of the unreduced graph (`|G|` times the quotient's), in
    the fast mode too: a machine-closure test on the quotient graph, with helpers read through
    the edge's renaming, is not done. -/
def nonvacuousU (F : QFile) (w : World) : Bool :=
  w.oracle.nonvacuous ((F.renS w).expand (F.qcert w)) (List.finRange _)

variable {F : QFile} {w : World}

/-- Machine closure of the model, from the checks of the unfolding. -/
theorem machineClosed (hu : (F.renS w).ucheck (F.qcert w) = true)
    (hnv : F.nonvacuousU w = true) : w.MachineClosed := fun e₀ he₀ N => by
  simp only [nonvacuousU, LiveOracle.nonvacuous, Bool.and_eq_true] at hnv
  exact LiveOracle.fair_extension (LiveOracle.safeOK_of_check _ _ hu) w.oracle_exact
    List.mem_finRange hnv.2 e₀ he₀ N

/-- A fair behavior of the model and its behavior of the spec, from the checks of the
    unfolding. -/
theorem nonvacuous (hu : (F.renS w).ucheck (F.qcert w) = true)
    (hnv : F.nonvacuousU w = true) : w.Nonvacuous :=
  LiveOracle.refines_nonvacuous hu w.oracle_exact List.mem_finRange hnv

end QFile

/-- The check of a symmetric certificate: not refused, evaluation total at every unfolded
    node, the full check of the unfolding, and the model not vacuous (`QFile.nonvacuousU`,
    as `certify`). -/
def certifyQ (w : World) (F : QFile) : Bool :=
  !w.refused && w.total { F.toFile with st := F.unfolded w } && (F.renS w).ucheck (F.qcert w) &&
    F.nonvacuousU w

theorem certifyQ_ucheck {w : World} {F : QFile} (h : certifyQ w F = true) :
    (F.renS w).ucheck (F.qcert w) = true := by
  simp only [certifyQ, Bool.and_eq_true] at h
  exact h.1.2

/-- **Soundness of `certifyQ`**, the same statement as `certify_sound`. -/
theorem certifyQ_sound (w : World) (F : QFile) (h : certifyQ w F = true)
    (e : exec Val) (he : w.concrete.toSpec.safety_stutter e)
    (hfair : ∀ k, fairness (w.sf k) (w.H k) e) :
    ∃ ea, w.abstract.toSpec.safety_stutter ea ∧
      (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.A i) ea ∧ (w.spec[i].strong = true → strong_fairness (w.A i) ea) :=
  (F.renS w).refines_unfolded (F.qcert w) (certifyQ_ucheck h) e he hfair

/-- **Machine closure of the model, on a pass**, as `certify_fair_extension`: every finite
    prefix of every behavior of the model extends to a behavior in which each of the model's
    fairness conditions holds. -/
theorem certifyQ_fair_extension (w : World) (F : QFile) (h : certifyQ w F = true) :
    w.MachineClosed :=
  QFile.machineClosed (certifyQ_ucheck h) (by
    simp only [certifyQ, Bool.and_eq_true] at h; exact h.2)

/-- **A pass is not vacuous**, as `certify_nonvacuous`. -/
theorem certifyQ_nonvacuous (w : World) (F : QFile) (h : certifyQ w F = true) :
    w.Nonvacuous :=
  QFile.nonvacuous (certifyQ_ucheck h) (by
    simp only [certifyQ, Bool.and_eq_true] at h; exact h.2)

/-- On a passing check of any certificate, every reachable state is a node. -/
theorem reach_node_any (w : World) {c : LCert Val Val w.I w.K}
    (h : w.oracle.check c = true) {s : Val} (hs : w.Reach s) :
    ∃ n, n < c.size ∧ c.st n = s := by
  simp only [LiveOracle.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hini, hnodes⟩, -⟩ := h
  induction hs with
  | @init s hs =>
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have := allIdx_get hini k hk
    simp only [LiveOracle.checkInit, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨_, this.1.1, this.1.2⟩
  | @step s s' _ hs' ih =>
    obtain ⟨n, hn, rfl⟩ := ih
    have := hnodes n hn
    simp only [LiveOracle.checkNode, Bool.and_eq_true] at this
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
    have := allIdx_get this.2 j hj
    simp only [LiveOracle.checkEdge, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨_, this.1.1.1, this.1.1.2⟩

/-- **What `total` of the unfolded states adds**, as `certify_total`: at every reachable
    state, every evaluator call the specs depend on returned a value. -/
theorem certifyQ_total (w : World) (F : QFile) (h : certifyQ w F = true) : w.Total := by
  have hc := certifyQ_ucheck h
  simp only [certifyQ, Bool.and_eq_true] at h
  refine World.total_of_nodes h.1.1.2 fun s hs => ?_
  obtain ⟨N, hN, rfl⟩ := reach_node_any w hc hs
  -- The unfolded node `N` is `dg N • st (dn N)`, an element of `unfolded`.
  simp only [QFile.unfolded, List.toList_toArray, List.mem_flatMap, List.mem_range]
  exact ⟨Ren.dn (Γ := F.grpS) N, Ren.dn_lt hN,
    List.mem_map.mpr ⟨Ren.dg (Γ := F.grpS) N, List.mem_finRange _, rfl⟩⟩

end SpockCert
