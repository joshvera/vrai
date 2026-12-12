import Pipeline.Surface.Tr.Props
import Pipeline.Surface.Meaning

/-!
# Everything `elab` makes of a model, from the translator (F0019 S4e)

`trFull` is `Elab.elabFull` on the translator: the typed model (`trModel`), the names of its
invariants, constraints and step properties, its temporal properties, the properties `Stab`
and `LeadsToFC` state (`eventually(always(p))` under weak fairness of `next`, and
`leads_to(p, q)` under the model's fairness), and the settings no verdict speaks about. Each
predicate carries its typing.
-/

namespace Pipeline.Surface.Tr

open TypedTLA

/-- What the translator makes of a model (`Elab.Elabd`). -/
structure TFull where
  model : TModel
  assumptionsOnly : Bool := false
  state : String
  invNames : List String
  stabs : List (String × Tm .empty (Pipeline.Model.selfTy model.S) .bool)
  props : List (String × TT model.S (fun _ => none))
  /-- The names of the properties not modelled, with the translator's reason. -/
  propErrs : List (String × String)
  ignored : List String
  leads : List (String × Tm .empty (Pipeline.Model.selfTy model.S) .bool ×
    Tm .empty (Pipeline.Model.selfTy model.S) .bool)
  constraintNames : List String
  stepConstraintNames : List String
  stepPropNames : List String
  terminalName : Option String
  /-- The conjuncts of the `inductive` invariant (F0017), the declared types first; `none`
  where one does not translate. -/
  inductiveInv : Option (List (Tm .empty (Pipeline.Model.selfTy model.S) .bool)) := none
  /-- The model's rankings (`trRankings`), or why they do not read. -/
  rankings : Except String (List RankingD) := .ok []

/-- The name of the function a setting names. -/
def refName (st : _root_.Surface.Check.St) (ref : SExpr) : E String := do
  return (← refFn st ref).1.name.text

/-- The last segment of a path, or `?`. -/
def pathLast : SExpr → String
  | .mk (.path p) _ => (p.segments.getLast?.map (·.text)).getD "?"
  | _ => "?"

/-- The segments of a path. -/
def pathSegs : SExpr → List String
  | .mk (.path p) _ => p.segments.map (·.text)
  | _ => []

/-- The segments of a setting's path, a generic instance's (`Ring::<Node>::init`) as its
owner instance and member (`Ring<Node>`, `init`), the names spock gives them. -/
def refSegs (st : _root_.Surface.Check.St) : SExpr → List String
  | .mk (.genericPath p _ (some m)) _ => match st.resAt.get? (0, p.span.lo, p.span.hi) with
    | some (.fn k) => [(k.dropEnd (m.text.length + 2)).toString, m.text]
    | _ => []
  | e => pathSegs e

/-- A property's body, when it has no statements. -/
def propBody (st : _root_.Surface.Check.St) (ref : SExpr) : Option SExpr :=
  match refFn st ref with
  | .ok (f, _) => match f.body with
    | .mk [] tail _ => some tail
    | _ => none
  | .error _ => none

/-- `op(a, ...)`: the arguments of a call of the one-segment path `op`. -/
def callArgs (op : String) : SExpr → Option (List SExpr)
  | .mk (.call (.mk (.path ⟨[f], _⟩) _) args) _ =>
    if f.text == op then args.mapM fun | .mk none a => some a | _ => none else none
  | _ => none

/-- A function of the state to `τ`, `fn f(self) -> τ` of a function `check` resolved, that a
setting names (`Elab.elabStateFn`). -/
def stateFn (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (τ : TypedTLA.Ty) (ref : SExpr) :
    E (Tm .empty (Pipeline.Model.selfTy S) τ) := do
  let (f, u, key) ← refFn st ref
  if f.selfParam.isNone || !f.params.isEmpty then
    throw s!"translator: {f.name.text} is not a function of the state"
  let fname := f.name.text
  let cx : Cx := { st, unit := u, key, fn := fname, self := some "self", stack := [fname] }
  let .mk stmts tail _ := f.body
  trBlockAt 1000 .empty (Pipeline.Model.selfTy S) cx τ stmts tail

/-- The segments of a path, as written. -/
private def pathTexts : SExpr → Option (List String)
  | .mk (.path p) _ => some (p.segments.map (·.text))
  | _ => none

/-- **The model's rankings** (`Rankings.elabRankings`): each `ranking(target, case, ..)`, its
guards as predicates of the state and its ranks as functions of the state to `Int`, each
helper as an index into the model's fairness. -/
def trRankings (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) : E (List RankingD) := do
  -- the fairness entries as the paths of their actions
  let fair : List (Option (List String)) := ((setting st "fairness").map listOf).getD [] |>.map
    fun e => match callArgs "weakly_fair" e <|> callArgs "strongly_fair" e with
      | some [a] => pathTexts a
      | _ => none
  let some rs := setting st "rankings" | return []
  let .mk (.seq rs) _ := rs | throw "translator: rankings: not a list"
  let level (e : SExpr) : E LevelD := do
    let .mk (.tuple [r, h]) _ := e | throw "translator: rankings: a level is (rank, helper)"
    let rank ← match r with
      | .mk (.int n) _ => pure (.lit n)
      | ref => (fun t => .fn t.e) <$> stateFn st S .int ref
    let helper ← match pathTexts h with
      | some ["none"] => pure none
      | some p => match fair.findIdx? (· == some p) with
        | some k => pure (some k)
        | none => throw s!"translator: rankings: {"::".intercalate p} is not in the fairness"
      | none => throw "translator: rankings: a helper is an action or none"
    return { rank, helper }
  let levels (e : SExpr) : E (List LevelD) := match e with
    | .mk (.seq ls) _ => ls.mapM level
    | _ => throw "translator: rankings: levels are a list"
  rs.mapM fun r => do
    let some (t :: cs) := callArgs "ranking" r
      | throw "translator: rankings: an entry is ranking(target, case, ..)"
    let some target := pathTexts t | throw "translator: rankings: a target is a path"
    let cases ← cs.mapM fun c => match callArgs "when" c with
      | some [g, ls] => do
        return { guard := some (← statePred st S g).e, levels := ← levels ls }
      | _ => do return { guard := none, levels := ← levels c }
    return { target := "::".intercalate target, cases }

/-- Settings no verdict speaks about: liveness, refinement, symmetry (which does not change what
is reachable up to renaming), the expected outcome, and what only `spock prove` reads (the
inductive invariant and the rankings, F0017); and after them the roles of actions in a trace (`hidden`, `inputs`, `environment`), a
trace's log mapping (`log`) and the view states are stored by (`view`). None changes the
model's transition system; `check` has checked each. -/
def ignoredKeys : List String :=
  ["properties", "fairness", "symmetry", "expect", "inductive", "rankings",
   "hidden", "inputs", "environment", "log", "view"]

/-- The model's temporal properties the translator models, and the names of the others with
its reasons. -/
def propsOf (st : _root_.Surface.Check.St) (S : Ty) :
    List (String × TT S (fun _ => none)) × List (String × String) :=
  (((setting st "properties").map listOf).getD []).foldl (fun (ok, errs) ref =>
    match trProp st S ref with
    | .ok p => (ok ++ [p], errs)
    | .error e => (ok, errs ++ [(pathLast ref, e)]))
    ([], [])

/-- The settings no verdict speaks about: the fairness where it is
not modelled, the properties where one of them or the fairness is not. -/
def ignoredOf (st : _root_.Surface.Check.St) (fairOk : Bool) (propErrs : List (String × String)) :
    List String :=
  ((entriesOf st).filterMap fun
    | .set k _ _ =>
      let key := k.text
      if key == "fairness" then (if fairOk then none else some key)
      else if key == "properties" then (if propErrs.isEmpty && fairOk then none else some key)
      else if ignoredKeys.contains key then some key
      else none
    | .refines .. => some "refines"
    | _ => none).eraseDups

def trFull (st : _root_.Surface.Check.St) : E TFull := do
  let t ← trModel st
  let S := t.S
  let refs (k : String) : List SExpr := ((setting st k).map listOf).getD []
  let names (k : String) : E (List String) := (refs k).mapM (refName st)
  if stateless st then
    return { model := t, assumptionsOnly := true, state := "", invNames := [], stabs := [], props := [], propErrs := []
             ignored := if (setting st "expect").isSome then ["expect"] else [], leads := []
             constraintNames := [], stepConstraintNames := [], stepPropNames := []
             terminalName := none }
  let some initRef := setting st "init" | throw "translator: the model has no init"
  let some nextRef := setting st "next" | throw "translator: the model has no next"
  let state := ((refSegs st initRef).dropLast.getLast?).getD ""
  let main := (← refFn st initRef).2.1
  let (c, _) ← stateOf st
  let typeOk ← typeOkOf st c S main
  let invNames := (typeOk.map fun _ => typesName).toList ++ (← names "invariants")
  let propRefs := refs "properties"
  -- `eventually(always(p))` under exactly `[weakly_fair(next)]`
  let wfNext := match setting st "fairness" with
    | some (.mk (.seq [a]) _) => match callArgs "weakly_fair" a with
      | some [b] => refSegs st b == refSegs st nextRef && !(refSegs st b).isEmpty
      | _ => false
    | _ => false
  let stabs := if !wfNext then [] else propRefs.filterMap fun ref => do
    let body ← propBody st ref
    let [e] ← callArgs "eventually" body | none
    let [p] ← callArgs "always" e | none
    let φ ← (statePred st S p).toOption
    return ((← (refName st ref).toOption), φ)
  let (props, propErrs) := propsOf st S
  let plain := (refs "constraints").isEmpty && (refs "step_constraints").isEmpty &&
    (refs "step_properties").isEmpty && (setting st "terminal").isNone
  let stabs := if plain then stabs else []
  let fairOk := match setting st "fairness" with
    | none => true
    | some e =>
      let cx : Cx := { st, unit := main, fn := "fair", self := some "self" }
      (trFair S 1000 (Pipeline.Model.selfTy S) cx e).toOption.isSome
  let leads := if !fairOk then [] else propRefs.filterMap fun ref => do
    let body ← propBody st ref
    let [p, q] ← callArgs "leads_to" body | none
    let φ ← (statePred st S p).toOption
    let ψ ← (statePred st S q).toOption
    return ((← (refName st ref).toOption), φ, ψ)
  let inductiveInv := ((refs "inductive").mapM (statePred st S)).toOption.map (typeOk.toList ++ ·)
  return { model := t, state, invNames, stabs, props, propErrs, ignored := ignoredOf st fairOk propErrs, leads
           inductiveInv, rankings := trRankings st S
           constraintNames := ← names "constraints"
           stepConstraintNames := ← names "step_constraints"
           stepPropNames := ← names "step_properties"
           terminalName := ← (setting st "terminal").mapM (refName st) }

/-- The model as the commands read it (`Meaning`), its typing dropped. -/
def TFull.meaning (t : TFull) : Meaning :=
  { model := t.model.M, assumptionsOnly := t.assumptionsOnly, state := t.state, invNames := t.invNames
    stabs := t.stabs.map fun (n, p) => (n, p.e)
    props := t.props.map fun (n, p) => (n, p.φ), propErrs := t.propErrs, ignored := t.ignored
    leads := t.leads.map fun (n, p, q) => (n, p.e, q.e)
    inductiveInv := t.inductiveInv.map (·.map (·.e))
    constraintNames := t.constraintNames, stepConstraintNames := t.stepConstraintNames
    stepPropNames := t.stepPropNames, terminalName := t.terminalName, rankings := t.rankings }

end Pipeline.Surface.Tr
