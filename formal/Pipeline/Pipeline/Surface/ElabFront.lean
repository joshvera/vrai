import Pipeline.Surface.Diff
import Pipeline.Surface.Elab

/-!
# `elab` as a front end

`Frontend.elab` reads a file's syntax tree with `elabModel` and its relatives. It is kept beside
the typed translator (`Tr.Frontend.tr`) until the cutover removes it.
-/

namespace Pipeline.Surface

open TypedTLA (Val)

/-- The functions of the state's `impl` in `elab`'s signature. -/
def stateFns (sig : Sig) (state : String) : List FnItem :=
  (sig.items.findSome? fun
    | .impl t fs => if t == state then some fs else none
    | _ => none).getD []

/-- `elab`'s predicates of the state: every `fn f(self) -> Bool` shape of its `impl`. -/
def elabPreds (sig : Sig) (state : String) : List (String × Except String TExpr) :=
  (stateFns sig state).filterMap fun f =>
    if f.selfParam && f.params.isEmpty && f.kind == .fn then
      some (f.name, elabPred sig defaultFuel (.path [state, f.name]))
    else none

/-- `elab`'s predicates of a step: every `fn f(self, next: State) -> Bool` shape. -/
def elabStepPreds (sig : Sig) (state : String) : List (String × Except String TExpr) :=
  let isState : TypeExpr → Bool
    | .path [n] [] => n == state || n == "Self"
    | _ => false
  (stateFns sig state).filterMap fun f =>
    let two := match f.params with
      | [.mk _ ty] => isState ty
      | _ => false
    if f.selfParam && two && f.kind == .fn then
      some (f.name, elabStepPred sig defaultFuel (.path [state, f.name]))
    else none

def Reading.plain (e : Elabd) : Reading :=
  { model := e.model, state := e.state
    invNames := e.invNames.filter (· != typesName)
    types := ((e.invNames.zip e.model.invs).lookup typesName).toList
    preds := elabPreds e.sig e.state, stepPreds := elabStepPreds e.sig e.state
    constraintNames := e.constraintNames, stepConstraintNames := e.stepConstraintNames
    stepPropNames := e.stepPropNames, terminalName := e.terminalName
    props := some (e.props, e.propErrs) }

/-- The effect form's reading. Its state has another layout, so no predicate of a step. -/
def Reading.fx (e : FxElabd) : Reading :=
  let isTypes (n : String) : Bool := n == typesName || n == handlerTypesName
  { model := e.model.subst, state := e.state
    invNames := e.invNames.filter (!isTypes ·)
    types := (e.invNames.zip e.model.subst.invs).filterMap fun (n, φ) =>
      if isTypes n then some φ else none
    preds := (elabPreds e.sig e.state).map fun (n, φ) => (n, fxMap <$> φ)
    place := splitV e.carrier e.fields }

/-- The reading the diff is asked for. -/
def readingOf (fx : Bool) (file : File) (deps : List (String × File)) (name : String) :
    Except String Reading :=
  if fx then Reading.fx <$> elabFxFull file name defaultFuel deps
  else Reading.plain <$> elabFull file name defaultFuel deps

/-- **Refinement `k` of model `name` with the model's declared symmetry**: `elabRefine` with
each permuted type in a block of its own, and the literals that hold their atoms as
constants. -/
def elabRefineSym (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0)
    (fuel : Nat := defaultFuel) : E IR.SymRefine := do
  let r ← elabRefine file deps name k fuel blockSize
  let m := hoistModel blockSize r.model []
  let a := hoistModel blockSize r.spec m.2
  let f := hoistE blockSize r.map a.2
  return { model := m.1, spec := a.1, map := f.1, consts := f.2.map (·.2), sym := r.sym }

/-- **The safety part of model `name` with its declared symmetry**: `elabModel` with each
permuted type in a block of its own, and the literals that hold their atoms as constants. -/
def elabModelSym (file : File) (name : String) (fuel : Nat := defaultFuel) : E SymModel := do
  let entries ← entriesOf file.items fuel name
  let (bases, sym) ← symBlocks entries blockSize
  let c ← elabEntries file.items entries [] fuel bases
  let m := hoistModel blockSize c.model []
  return ⟨m.1, m.2.map (·.2), sym⟩

/-- `elab` as a front end, over a file's tree and the trees of the files it uses. -/
def Frontend.elab (file : File) (deps : List (String × File)) : Frontend where
  models := modelNames file
  binds m := match entriesOf file.items defaultFuel m with
    | .ok es => es.any fun
      | .handler .. => true
      | _ => false
    | .error _ => false
  meaning m := (·.toMeaning) <$> elabFull file m defaultFuel deps
  fxMeaning m := (·.toFxMeaning) <$> elabFxFull file m defaultFuel deps
  refined m k := elabRefine file deps m k
  fxRefined m k := elabRefineFx file deps m k
  reading fx m := readingOf fx file deps m
  symModel m := elabModelSym file m
  symRefined m k := elabRefineSym file deps m k

end Pipeline.Surface
