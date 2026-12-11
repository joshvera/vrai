import Pipeline.Surface.Diff
import Pipeline.Surface.Erase
import Pipeline.Surface.Tr.FxAlpha
import Pipeline.Surface.Tr.IRDiff

/-!
# The translator's reading of a model, for the IR diff (F0019 S4e)

`trReading` is `Diff.readingOf` on the translator: from the exporter's source graph, `check`
records the model and the translator gives it (`trFull`, read by `Tr.reading`), or its effect
form (`trFx`) with its handler substituted, with the state's predicates (`predsOf`).
-/

namespace Pipeline.Surface.Tr

open TypedTLA

/-- The translator's reading of a model's effect form, its handler substituted
(`Diff.Reading.fx`). Its state has another layout, so no predicate of a step. -/
def Reading.ofTrFx (st0 : _root_.Surface.Check.St) (t : TFx) : E Reading := do
  let st := fxSt st0 (← boundOf st0) none
  let isTypes (n : String) : Bool := n == typesName || n == handlerTypesName
  return { model := t.F.subst, state := t.state
           preds := (predsOf st t.W).1.map fun (n, φ) => (n, fxMap <$> φ)
           invNames := t.invNames.filter (!isTypes ·)
           types := (t.invNames.zip t.F.subst.invs).filterMap fun (n, φ) =>
             if isTypes n then some φ else none
           place := splitV t.carrier t.fields }

/-- `check`'s state of model `m` of a source graph's entry, and `elab`'s tree of the entry. -/
def front (g : _root_.Surface.Graph) (m : String) : E (_root_.Surface.Check.St × File) := do
  let some entry := g.files.head? | throw "no entry file"
  let file ← SurfaceErase.file entry.ast
  return (← Front.run g m, file)

/-- **The reading the diff is asked for, from the translator** (`Diff.readingOf`). -/
def trReading (fx : Bool) (g : _root_.Surface.Graph) (m : String) : E Reading := do
  let (st, file) ← front g m
  if fx then Reading.ofTrFx st (← trFx st file m)
  else
    let t ← trFull st
    disciplineOf st file m
    return reading st t

end Pipeline.Surface.Tr
