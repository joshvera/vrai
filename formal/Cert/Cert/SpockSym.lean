/-
Quotient certificates for Spock models with a symmetry (F0015 §4): the checked mode of
`Cert/Sym.lean` instantiated on the Spock `World` of `Cert/Spock.lean`. The fast mode, a
check of the representatives alone, is `certifyQS` (`Cert/SpockSymFair.lean`).

A `QFile` is a `File` over orbit representatives plus the group, listed as renamings of atoms,
and per initial state and per edge the index of a renaming. `certifyQ` runs the full check of
the orbit unfolding (`Ren.ucheck`) and evaluator totality at every unfolded node. Neither the
renamings nor the group are trusted: `Ren` has no laws, so a wrong renaming, a missing group
element or a model that is not symmetric fails the check; it never passes a wrong one.

The renaming of values (`Val.rename`) re-canonicalises sets and maps, so renamed states
compare by `DecidableEq Val`. The Lean evaluator short-circuits `all`, `any` and `enabled` in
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

def Renaming.atom (r : Renaming) (t : TypeId) (i : Nat) : Nat :=
  match r.find? (fun p => p.1 == t) with
  | some (_, img) => img.getD i i
  | none => i

/-- Rename every atom, then restore canonical order of sets and maps. -/
partial def Val.rename (r : Renaming) : Val → Val
  | .bool b => .bool b
  | .int n => .int n
  | .atom t i => .atom t (r.atom t i)
  | .struct t fs => .struct t (fs.map (Val.rename r))
  | .ctor t i fs => .ctor t i (fs.map (Val.rename r))
  | .tuple fs => .tuple (fs.map (Val.rename r))
  | .set xs => Val.mkSet (xs.map (Val.rename r))
  | .seq xs => .seq (xs.map (Val.rename r))
  | .map es => .map (es.foldl (fun acc (k, v) => Val.put (Val.rename r k) (Val.rename r v) acc) [])

/-- `a ∘ b`: first `b`, then `a`, on the types `b` lists; `a`'s other types as they are. -/
def Renaming.comp (a b : Renaming) : Renaming :=
  b.map (fun (t, img) => (t, img.map (a.atom t))) ++ a.filter (fun p => !b.any (·.1 == p.1))

def Renaming.inv (r : Renaming) : Renaming :=
  r.map fun (t, img) => (t, (List.range img.length).map fun j => img.idxOf j)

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

/-- The element whose renaming is `r`, by position; the identity if none is listed. Only
    completeness depends on this. -/
def find (r : Renaming) : F.GE :=
  match (F.grp.toList.idxOf? r) with
  | some k => F.toG (k + 1)
  | none => F.toG 0

def grpOf : Grp where
  G := F.GE
  one := F.toG 0
  mul := fun a b => F.find ((F.ren a).comp (F.ren b))
  inv := fun a => F.find (F.ren a).inv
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

def renOf (w : World) : Ren w.oracle F.grpOf where
  S := fun g => Val.rename (F.ren g)
  A := fun g => Val.rename (F.ren g)
  I := fun g => renInst w.spec (Val.rename (F.ren g))
  K := fun g => renInst w.helpers (Val.rename (F.ren g))

def qcert (w : World) : QCert Val Val w.I w.K F.GE :=
  { F.toFile.lcert w with
    ig := fun k => F.toG (F.ig.getD k 0)
    pi := fun n j => F.toG ((F.pi.getD n #[]).getD j 0) }

/-- The states of the unfolding, `g • st n` for every node and element. -/
def unfolded (w : World) : Array Val :=
  ((List.range F.st.size).flatMap fun n =>
    (List.finRange (F.grp.size + 1)).map fun g =>
      (F.renOf w).S g ((F.qcert w).st n)).toArray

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

/-- The check of a symmetric certificate: not refused, evaluation total at every unfolded
    node, and the full check of the unfolding. -/
def certifyQ (w : World) (F : QFile) : Bool :=
  !w.refused && w.total { F.toFile with st := F.unfolded w } && (F.renOf w).ucheck (F.qcert w)

/-- **Soundness of `certifyQ`**, the same statement as `certify_sound`. -/
theorem certifyQ_sound (w : World) (F : QFile) (h : certifyQ w F = true)
    (e : exec Val) (he : w.concrete.toSpec.safety_stutter e)
    (hfair : ∀ k, fairness (w.sf k) (w.H k) e) :
    ∃ ea, w.abstract.toSpec.safety_stutter ea ∧
      (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.A i) ea ∧ (w.spec[i].strong = true → strong_fairness (w.A i) ea) := by
  simp only [certifyQ, Bool.and_eq_true] at h
  exact (F.renOf w).refines_unfolded (F.qcert w) h.2 e he hfair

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

/-- **What `totalU` adds**, as `certify_total`: at every reachable state, every evaluator call
    the specs depend on returned a value. -/
theorem certifyQ_total (w : World) (F : QFile) (h : certifyQ w F = true) :
    okB w.c.initStates = true ∧ okB (runAction w.c maxDepth w.init []) = true ∧
    ∀ s, w.Reach s →
      okB (w.c.successors s) = true ∧ okB (callFn w.c w.map [s]) = true ∧
      okB (runAction w.c maxDepth w.next [w.f s]) = true ∧
      (∀ i ∈ w.spec.toList, okB (runAction w.c maxDepth i.action (w.f s :: i.args)) = true) ∧
      (∀ i ∈ w.helpers.toList, okB (runAction w.c maxDepth i.action (s :: i.args)) = true) := by
  simp only [certifyQ, Bool.and_eq_true] at h
  obtain ⟨⟨-, ht⟩, hc⟩ := h
  simp only [World.total, Bool.and_eq_true, Array.all_eq_true] at ht
  obtain ⟨⟨hi, hi'⟩, hst⟩ := ht
  refine ⟨hi, hi', fun s hs => ?_⟩
  obtain ⟨N, hN, rfl⟩ := reach_node_any w hc hs
  -- The unfolded node `N` is `dg N • st (dn N)`, an element of `unfolded`.
  have hmem : (Ren.expand (F.renOf w) (F.qcert w)).st N ∈ (F.unfolded w).toList := by
    simp only [QFile.unfolded, List.toList_toArray, List.mem_flatMap, List.mem_range]
    exact ⟨Ren.dn (Γ := F.grpOf) N, Ren.dn_lt hN,
      List.mem_map.mpr ⟨Ren.dg (Γ := F.grpOf) N, List.mem_finRange _, rfl⟩⟩
  obtain ⟨n, hn, hx⟩ := List.getElem_of_mem hmem
  have := hst n (by simpa using hn)
  simp only [Array.getElem_toList] at hx
  rw [hx] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  have inst : ∀ (i : Inst) x, (match runAction w.c maxDepth i.action (x :: i.args) with
      | .error _ => false
      | .ok ys => match i.changes with
        | none => true
        | some ch => (x :: ys).all fun y => okB (callFn w.c ch [y])) = true →
      okB (runAction w.c maxDepth i.action (x :: i.args)) = true := by
    intro i x hx
    revert hx; cases runAction w.c maxDepth i.action (x :: i.args) <;> simp [okB]
  refine ⟨h1, h2, h3, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact inst _ _ (h4 k (by simpa using hk))
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact inst _ _ (h5 k (by simpa using hk))

end SpockCert
