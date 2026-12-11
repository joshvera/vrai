import Pipeline.Surface.Tr.Refine
import Pipeline.Surface.ElabSym

/-!
# The translator under a model's symmetry (F0019 S4e)

`Elab.symBlocks` numbers type `i` of a model's `symmetry` setting from `(i + 1) * blockSize`,
so that a renaming of one type's atoms permutes one block. `symSt` gives the translator that
numbering (`St.atomBases`); `trModelSym` and `trRefineSym` are `elabModelSym` and
`elabRefineSym` on the translator: its typed model (and spec and mapping) under that
numbering, followed by `hoistModel`, which replaces the literals that hold a permuted atom by
constants.
-/

namespace Pipeline.Surface.Tr

open TypedTLA

/-- The atom blocks of the model's `symmetry` (`Elab.symBlocks` with `blockSize`): each
type's atoms with their base, and each block with its number of atoms. -/
def symBlocksOf (st : _root_.Surface.Check.St) :
    E (List (List String × Nat) × List (Nat × Nat)) := do
  let atoms := (entriesOf st).reverse.filterMap fun
    | .atoms t as _ => some (t.text, as.map (·.text))
    | _ => none
  let refs := ((setting st "symmetry").map listOf).getD []
  let blocks ← refs.mapM fun
    | .mk (.path ⟨[t], _⟩) _ => match atoms.lookup t.text with
      | some as => pure as
      | none => throw s!"translator: symmetry: {t.text} is not a type of atoms"
    | _ => throw "translator: symmetry: not a type's name"
  return (blocks.zipIdx.map fun (as, i) => (as, (i + 1) * blockSize),
          blocks.zipIdx.map fun (as, i) => (i + 1, as.length))

/-- `st` with the atoms of the symmetry's types numbered in their blocks. -/
def symSt (st : _root_.Surface.Check.St) : E (_root_.Surface.Check.St × List (Nat × Nat)) := do
  let (bases, sym) ← symBlocksOf st
  return ({ st with atomBases := bases }, sym)

/-- `elabModelSym` on the translator. -/
def trModelSym (st : _root_.Surface.Check.St) : E SymModel := do
  let (st, sym) ← symSt st
  let t ← trModel st
  let m := hoistModel blockSize t.M []
  return ⟨m.1, m.2.map (·.2), sym⟩

/-- `elabRefineSym` on the translator. -/
def trRefineSym (st : _root_.Surface.Check.St) (k : Nat) : E IR.SymRefine := do
  let (st, sym) ← symSt st
  let r ← trRefine st k
  let m := hoistModel blockSize r.model.M []
  let a := hoistModel blockSize r.spec m.2
  let f := hoistE blockSize r.map.e a.2
  return { model := m.1, spec := a.1, map := f.1, consts := f.2.map (·.2), sym }

end Pipeline.Surface.Tr
