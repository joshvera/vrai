import Surface.Json
import Pipeline.Surface.Diff
import Pipeline.Surface.Tr.Full

/-!
# `pipeline trirdiff`: the translator's model against spock's IR (F0019 S4d)

`pipeline trdiff` compares the translator with `elab`, so it says nothing of a model `elab`
refuses. For those the translator's model is compared with the IR spock lowers the same file
to, by the pointwise diff of `Surface/Diff.lean` (`diffReading`): steps, predicates, declared
types, constraints, settings and temporal properties, at reachable and at sampled states.
`reading` is the translator's side of that diff: the model of `trFull`, and every predicate
of the state's `impl` translated by `statePred` and `stepPred`.
-/

namespace Pipeline.Surface.Tr

open Lean TypedTLA

/-- `Owner::f` as a setting names it. -/
def fnRef (owner : List String) (f : String) : SExpr :=
  .mk (.path ⟨(owner ++ [f]).map (⟨·, default⟩), default⟩) default

/-- The predicates of the state's `impl` over the state type `S`, as the translator reads them:
every `fn f(self) -> Bool`, and every `fn f(self, next: State) -> Bool`. -/
def predsOf (st : _root_.Surface.Check.St) (S : Ty) :
    List (String × Except String TExpr) × List (String × Except String TExpr) :=
  let owner := match behaviorOf st with
    | .ok b => (b.init.2.2.splitOn "::").dropLast
    | .error _ => []
  let stateC := st.stateTy
  -- The functions of the state's `impl`, by the shape of their signature.
  let fns (shape : List _root_.Surface.Check.Ty → Bool) : List String :=
    st.callables.toList.filterMap fun (key, c) => do
      let short ← (key.dropPrefix? ("::".intercalate owner ++ "::")).map (·.toString)
      let (f, _) ← st.fnDefs.get? key
      match c with
      | .fn params .bool =>
        if f.kind == .fn && f.selfParam.isSome && shape params then some short else none
      | _ => none
  let isState (c : _root_.Surface.Check.Ty) : Bool := some c == stateC
  ((fns fun ps => ps.length == 1 && ps.all isState).map fun f =>
     (f, (·.e) <$> statePred st S (fnRef owner f)),
   (fns fun ps => ps.length == 2 && ps.all isState).map fun f =>
     (f, (·.e) <$> stepPred st S (fnRef owner f)))

/-- An IR value read back (`back`) at the translator's layout `τ`: a fixed-width value, which
the IR evaluator holds as the `Int` it denotes, is the bit vector at its type. The order of
values is unchanged (a bit vector orders by the `Int` it denotes), so sets and maps stay
canonical. -/
partial def retype : TypedTLA.Ty → TypedTLA.Val → TypedTLA.Val
  | .bv s w, .int n => .bv s w (BitVec.ofInt w.bits n)
  | .pair a b, .pair x y => .pair (retype a x) (retype b y)
  | .sum a _, .inl x => .inl (retype a x)
  | .sum _ b, .inr y => .inr (retype b y)
  | .set t, .set xs => .set (xs.map (retype t))
  | .map k v, .map es => .map (es.map fun (x, y) => (retype k x, retype v y))
  | .seq t, .seq xs => .seq (xs.map (retype t))
  | _, v => v

/-- Compare inline requests by the same one-based position as Spock, including
named siblings in the count. Pairing formula shapes and evaluating their leaves
does not establish a temporal verdict. Keep this out of `TFull.meaning`. -/
private def diffProps (st : _root_.Surface.Check.St) (t : TFull) : E (List (String × Temp)) := do
  let mut props := t.props.map fun (n, φ) => (n, φ.φ)
  let refs := ((setting st "properties").map listOf).getD []
  for (ref, i) in refs.zipIdx do
    if (refPath ref).isOk then continue
    let name := s!"property {i + 1}"
    let cx : Cx := { st, unit := 0, fn := name }
    let p ← trTemp st t.model.S 400 (fun _ => none) cx ref
    props := props ++ [(name, p.φ)]
  return props

/-- The translator's reading of a model, for the diff against the IR. -/
def reading (st : _root_.Surface.Check.St) (t : TFull) : E Reading := do
  let (preds, stepPreds) := predsOf st t.model.S
  let props ← diffProps st t
  return {
    model := t.model.M, state := t.state
    place := fun v => pure (retype t.model.S v)
    invNames := t.invNames.filter (· != typesName)
    types := ((t.invNames.zip t.model.M.invs).lookup typesName).toList
    preds, stepPreds
    constraintNames := t.constraintNames, stepConstraintNames := t.stepConstraintNames
    stepPropNames := t.stepPropNames, terminalName := t.terminalName
    props := some (props, t.propErrs) }

/-- The graph of the entry file `spec` in the exporter's output. -/
def graphOf (graphs spec : String) : IO _root_.Surface.Graph := do
  for line in (← IO.FS.readFile graphs).splitOn "\n" do
    -- Only the entry's line is decoded.
    if (line.splitOn s!"\"{spec}\"").length < 2 then continue
    match Json.parse line >>= _root_.Surface.decodeGraph with
    | .ok g => if g.entry == spec then return g
    | .error _ => continue
  throw (IO.userError s!"{graphs}: no graph of {spec}")

/-- The diff of the translator's model of `model` against the IR `prog`. -/
def trirdiff (g : _root_.Surface.Graph) (model : String) (prog : SpockIR.Program)
    (maxStates samples seed : Nat) : Except String Tally := do
  let st ← Front.run g model
  let t ← trFull st
  diffReading (← reading st t) prog maxStates samples seed

end Pipeline.Surface.Tr
