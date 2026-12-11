import Pipeline.Surface.Diff
import Pipeline.Surface.Erase
import Pipeline.Surface.Tr.FxAlpha

/-!
# The translator's reading of a model, for the IR diff (F0019 S4e)

`trReading` is `Diff.readingOf` on the translator: from the exporter's source graph, `check`
records the model and the translator gives it (`trFull`), or its effect form (`trFx`) with its
handler substituted, together with the state's predicates the diff evaluates on both sides.
-/

namespace Pipeline.Surface.Tr

open TypedTLA

/-- Whether a type is the state struct `state` (or `Self`). -/
def isStateTy (state : String) : _root_.Surface.TypeExpr → Bool
  | .mk (.path p []) _ => match p.segments with
    | [n] => n.text == state || n.text == "Self"
    | _ => false
  | _ => false

/-- The state's predicates, as the translator reads them (`Diff.elabPreds`): each function
`fn f(self) -> Bool` of the state struct `state`, over `self : S`, and each
`fn f(self, next: State) -> Bool`, over `self` and `next`. -/
def trPreds (st : _root_.Surface.Check.St) (S : Ty) (state : String) :
    List (String × Except String TypedTLA.Expr) × List (String × Except String TypedTLA.Expr) :=
  let fns := st.fnDefs.toList.filterMap fun (key, (f, u)) =>
    if key == s!"{state}::{f.name.text}" && f.kind == .fn && f.selfParam.isSome then some (f, u)
    else none
  let preds := fns.filterMap fun (f, u) =>
    if f.params.isEmpty then
      some (f.name.text, (·.e) <$> statePredFn st S (fun _ => none) (f, u))
    else none
  let steps := fns.filterMap fun (f, u) => match f.params with
    | [.mk _ ty _] => if isStateTy state ty then
        some (f.name.text, (·.e) <$> stepPredFn st S (fun _ => none) (f, u)) else none
    | _ => none
  (preds, steps)

/-- The translator's reading of a model (`Diff.Reading.plain`). -/
def Reading.ofTr (st : _root_.Surface.Check.St) (t : TFull) : Reading :=
  let (statePreds, stepPreds) := trPreds st t.model.S t.state
  { model := t.model.M, state := t.state, statePreds, stepPreds
    invNames := t.invNames.filter (· != typesName)
    types := ((t.invNames.zip t.model.M.invs).lookup typesName).toList
    constraintNames := t.constraintNames, stepConstraintNames := t.stepConstraintNames
    stepPropNames := t.stepPropNames, terminalName := t.terminalName
    props := some (t.props.map (fun (n, p) => (n, p.φ)), t.propErrs) }

/-- The translator's reading of a model's effect form, its handler substituted
(`Diff.Reading.fx`). -/
def Reading.ofTrFx (st0 : _root_.Surface.Check.St) (t : TFx) : E Reading := do
  let st := fxSt st0 (← boundOf st0) none
  let isTypes (n : String) : Bool := n == typesName || n == handlerTypesName
  return { model := t.F.subst, state := t.state, statePreds := (trPreds st t.W t.state).1
           stepPreds := []
           invNames := t.invNames.filter (!isTypes ·)
           types := (t.invNames.zip t.F.subst.invs).filterMap fun (n, φ) =>
             if isTypes n then some φ else none
           place := splitV t.carrier t.fields, pred := fxMap }

/-- `check`'s state of model `m` of a source graph's entry, and `elab`'s tree of the entry. -/
def front (g : _root_.Surface.Graph) (m : String) : E (_root_.Surface.Check.St × File) := do
  let some entry := g.files.head? | throw "no entry file"
  let file ← SurfaceErase.file entry.ast
  return (← Front.run g m, file)

/-- **The reading the diff is asked for, from the translator** (`Diff.readingOf`). -/
def trReading (fx : Bool) (g : _root_.Surface.Graph) (m : String) : E Reading := do
  let (st, file) ← front g m
  if fx then Reading.ofTrFx st (← trFx st file m)
  else return Reading.ofTr st (← trFull st)

end Pipeline.Surface.Tr
