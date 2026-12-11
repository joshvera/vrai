import Pipeline.Surface.Tr.Fx
import Pipeline.Surface.Tr.Refine

/-!
# The translator's refinements of the effect form (F0019 S4e)

`trRefineFx` is `Elab.elabRefineFx` on the translator: the model's effect form (`trFx`), the
spec as a model of its file (`trSpec`, as for `trRefine`), and the mapping, a function of the
workload's state, each with its typing.
-/

namespace Pipeline.Surface.Tr

open TypedTLA

/-- A refinement of the effect form, with its typing. -/
structure TFxRefined where
  fx : TFx
  S' : Ty
  spec : Pipeline.Model
  specOk : spec.Typed S'
  /-- The mapping, over the workload's state. The verdict is about `fxMap map`. -/
  map : Tm .empty (Pipeline.Model.selfTy fx.W) S'

/-- **Refinement `k` of the model's effect form, with its typing.** -/
def trRefineFx (st0 : _root_.Surface.Check.St) (file : File) (m : String) (k : Nat) :
    E TFxRefined := do
  let fx ← trFx st0 file m
  let some r := st0.refined[k]? | throw s!"translator: no refinement {k}"
  let ⟨S', spec, specOk⟩ ← trSpec st0 r
  let st := fxSt st0 (← boundOf st0) none
  let (f, u, key) ← fnByKey st r.map
  if f.selfParam.isNone || !f.params.isEmpty then
    throw s!"translator: {f.name.text}: not a function of the state"
  let cx : Cx := { st, unit := u, key, fn := f.name.text, self := some "self", stack := [f.name.text] }
  let .mk stmts tail _ := f.body
  let map ← trBlockAt 1000 .empty (Pipeline.Model.selfTy fx.W) cx S' stmts tail
  return { fx, S', spec, specOk, map }

/-- **`elab`'s spec and mapping of a refinement of the effect form are well typed wherever they
equal the translator's**, up to bound names, as `pipeline trdiff` checks. -/
theorem refineFx_typed_of_tr {t : TFxRefined} {spec : Pipeline.Model} {map : TypedTLA.Expr}
    (hs : t.spec.alpha spec = true) (hm : alphaEq alphaFuel [] [] t.map.e map = true) :
    spec.Typed t.S' ∧ HasTypeM .empty (Pipeline.Model.selfTy t.fx.W) map t.S' :=
  ⟨t.specOk.of_alpha hs, alphaEq_typed t.map.ok _ _ _ _ _ _ (Rel.nil _) (Rel.nil _) hm⟩

end Pipeline.Surface.Tr
