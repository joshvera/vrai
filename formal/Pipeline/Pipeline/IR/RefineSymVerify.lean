import Pipeline.IR.RefineSym

/-!
# `verifyRefineSym`: lower, search on representatives, rank and check in one closed term

A `SymRefine` is a refinement under a symmetry: a model, a spec and a mapping that may name
one list of constants, and the permuted atom blocks. `lowerRef` lowers its parts into the
contexts of `checkRefineSym` (`lowerRef_lowers`). `hintsSym` computes what the check takes and
does not trust, on the quotient graph: its nodes are the representatives, and a move `x → y`
is an edge to the representative of `y`, so a move within the orbit of `x` is an edge of `x`
to itself. `verifyRefineSym_sound` is `checkRefineSym_sound`.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Ctx)

/-- A refinement under a symmetry. The model, the spec and the mapping may name the
constants. -/
structure SymRefine where
  model : Model
  spec : Model
  /-- The mapping, over `self`. -/
  map : Expr
  /-- The constants, closed expressions, bound outermost in every part. -/
  consts : List (Var × Expr) := []
  /-- The permuted atom blocks, each with its number of atoms. -/
  sym : List (Nat × Nat) := []

namespace SymRefine

/-- The model, with the constants and the symmetry. -/
def sm (S : SymRefine) : SymModel := ⟨S.model, S.consts, S.sym⟩

/-- The spec, with the constants and the symmetry. -/
def sa (S : SymRefine) : SymModel := ⟨S.spec, S.consts, S.sym⟩

/-- The mapping, under the constants. -/
def f (S : SymRefine) : Expr := bindE S.consts S.map

end SymRefine

/-- The context of an action `a` of the state, under the constants of `S`: its `next`. -/
def lowerAct (S : SymModel) (N : Nat) (a : Action) : Option Ctx :=
  lowerSym { S with model := { init := .any [], next := a, invs := [], cfg := S.model.cfg } } N

/-- The contexts of the actions of a list of fairness conditions. -/
def lowerActs (S : SymModel) (N : Nat) : List Fair → Option (List Ctx)
  | [] => some []
  | a :: as => match lowerAct S N a.act, lowerActs S N as with
    | some c, some cs => some (c :: cs)
    | _, _ => none

theorem lowerActs_get {S : SymModel} {N : Nat} : ∀ {fs : List Fair} {cs : List Ctx},
    lowerActs S N fs = some cs → ∀ (i : Nat) (a : Fair), fs[i]? = some a →
      ∃ c, cs[i]? = some c ∧ lowerAct S N a.act = some c
  | [], _, _, i, a, ha => by simp at ha
  | a0 :: fs, cs, h, i, a, ha => by
    simp only [lowerActs] at h
    split at h
    · next c cs' hc hcs =>
      cases h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        exact ⟨c, rfl, hc⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha ⊢
        exact lowerActs_get hcs i a ha
    · cases h

/-- **The contexts of a refinement under a symmetry.** The spec's context has its `init` and
`next`; its invariants are not read. -/
def lowerRef (S : SymRefine) (N : Nat) : Option RefCtx := do
  let c ← lowerSym S.sm N
  let cF ← lowerVal S.sm N S.map
  let cM ← lowerActs S.sm N S.model.fairness
  let cA ← lowerSym { S.sa with
    model := { init := S.spec.init, next := S.spec.next, invs := [], cfg := S.spec.cfg } } N
  let cB ← lowerActs S.sa N S.spec.fairness
  pure ⟨c, cF, cM, cA, cB⟩

theorem lowerRef_lowers {S : SymRefine} {N : Nat} {R : RefCtx} (h : lowerRef S N = some R) :
    LowersRef S.sm.closed S.sa.closed S.f R := by
  simp only [lowerRef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨c, hc, cF, hcF, cM, hcM, cA, hcA, cB, hcB, rfl⟩ := h
  have hs := lowerSym_shape hc
  have acts : ∀ {S' : SymModel} {fs : List Fair} {cs : List Ctx}, S'.consts = S.consts →
      S'.sym = S.sym → lowerActs S' N fs = some cs → ∀ (i : Nat) (a : Fair),
      (fs.map fun f => (⟨f.strong, bindA S'.consts f.act⟩ : Fair))[i]? = some a →
        ∃ c', cs[i]? = some c' ∧ LowersAct S'.model.cfg a.act c' ∧ Alike c c' := by
    intro S' fs cs h1 h2 hl i a ha
    rw [List.getElem?_map] at ha
    cases hf : fs[i]? with
    | none => rw [hf] at ha; cases ha
    | some f0 =>
      rw [hf] at ha
      cases ha
      obtain ⟨c', hc', hl'⟩ := lowerActs_get hl i f0 hf
      exact ⟨c', hc', (lowerSym_lowers hl').act, hs.alike (lowerSym_shape hl') h1.symm h2.symm⟩
  exact {
    model := lowerSym_lowers hc
    map := lowerVal_lowers hcF
    mapAlike := hs.alike (lowerVal_shape hcF) rfl rfl
    fair := acts rfl rfl hcM
    init := (lowerSym_lowers hcA).init
    next := (lowerSym_lowers hcA).act
    specAlike := hs.alike (lowerSym_shape hcA) rfl rfl
    fairA := acts rfl rfl hcB }

/-! ### The hints (untrusted) -/

/-- The hints of a refinement check on representatives, from the representatives in the
tree's order. -/
def hintsSym (fairM fairA : List Fair) (R : RefCtx) (tbls : List Table)
    (reps : List SpockIR.Val) : HintsSym :=
  let n := reps.length
  let ixT : Tree (SpockIR.Val × Nat) := (Tree.build (n + 1) n reps.zipIdx).1
  let ix (x : SpockIR.Val) : Nat := (ixT.lookup cmpS x).getD n
  let infos : Array StateInfo := (reps.map fun x =>
    let u := (valueS R.cF x).toOption.getD default
    let cs := R.cM.map fun c => (c.successorsS x).toOption.getD []
    let bs := R.cB.map fun c => (c.successorsS u).toOption.getD []
    { en := bs.map (enabledIn · u)
      enabled := cs.map (enabledIn · x)
      edges := (movesOf ((R.c.successorsS x).toOption.getD []) x).map fun y =>
        let u' := (valueS R.cF y).toOption.getD default
        (ix (leastOf tbls y), holders y cs, bs.map fun bl => memI u' bl && !eqI u' u) }).toArray
  let rks := ranksOf (fairM.map (·.strong)) (fairA.map (·.strong)) infos
  { en := fun x => match infos[ix x]? with
      | some i => i.en
      | none => []
    rk := fun j x => (rks.getD j #[]).getD (ix x) []
    depth := fairM.length + 1 }

/-- **Refinement on representatives.** `tbls` are the renamings tried (by default the whole
group of `S.sym`), `frame` the locals of a frame, and `fuel` bounds the search's depth. -/
def verifyRefineSym (S : SymRefine) (tbls : List Table := groupTables S.sym) (frame : Nat := 32)
    (fuel : Nat := 1000) : Bool :=
  match lowerRef S frame with
  | some R =>
    let t := searchSym R.c tbls fuel
    checkRefineSym S.sm.closed.fairness S.sa.closed.fairness R tbls t
      (hintsSym S.model.fairness S.spec.fairness R tbls t.toList)
  | none => false

/-- **The verdict on representatives is the verdict `ClosedRefines`** about the Typed TLA
model, spec and mapping: safety, machine closure and refinement. -/
theorem verifyRefineSym_sound {S : SymRefine} {tbls : List Table} {frame fuel : Nat}
    (h : verifyRefineSym S tbls frame fuel = true) :
    ClosedRefines S.sm.closed S.sa.closed S.f := by
  unfold verifyRefineSym at h
  split at h
  · next R hR => exact checkRefineSym_sound (lowerRef_lowers hR) h
  · cases h

/-- The number of representatives the search finds. -/
def refineRepCount (S : SymRefine) (tbls : List Table := groupTables S.sym) (frame : Nat := 32)
    (fuel : Nat := 1000) : Nat := repCount S.sm tbls frame fuel

end Pipeline.IR
