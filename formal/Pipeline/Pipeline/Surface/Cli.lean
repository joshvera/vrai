import Pipeline.Search
import Pipeline.Surface.Decode
import Pipeline.Surface.Diff
import Pipeline.Surface.RefineDiff
import Pipeline.RefineVerify
import Pipeline.FxVerify
import Pipeline.Surface.Verify
import Pipeline.Typing

/-!
# What the `pipeline` executable prints

The census line of a model, the diff's report and a syntax tree as a Lean definition, as
values; `Main.lean` only reads files and prints these.
-/

namespace Pipeline.Surface

open Lean (Json toJson)

def readFile (text : String) : Except String File := do decodeFile (← Json.parse text)

/-- Whether the elaborated model is well typed (`Model.typeOf`, sound by `typeOf_sound`): its
state type, or why not. -/
def typedJson (M : Model) : Json :=
  match M.typeOf with
  | .ok S => Json.mkObj [("ok", true), ("state", toString (repr S))]
  | .error e => Json.mkObj [("ok", false), ("error", e)]

/-- One line per model of a file: whether `elab` accepts it, with the files it uses in `deps`,
and what it ignored. -/
def censusLines (spec : String) (file : File) (deps : List (String × File)) : List Json :=
  (modelNames file).map fun m =>
    match elabFull file m defaultFuel deps with
    | .ok r => Json.mkObj [("spec", spec), ("model", m), ("ok", true), ("ignored", toJson r.ignored),
        ("stabs", toJson (r.stabs.map (·.1))), ("typed", typedJson r.model)]
    | .error e => Json.mkObj [("spec", spec), ("model", m), ("ok", false), ("error", e)]

/-- One line per model of a file that binds an interface: whether `elabFx` accepts it. -/
def fxCensusLines (spec : String) (file : File) (deps : List (String × File)) : List Json :=
  (modelNames file).filterMap fun m =>
    let binds := match entriesOf file.items defaultFuel m with
      | .ok es => es.any fun
        | .handler .. => true
        | _ => false
      | .error _ => false
    if !binds then none else some <|
      match elabFxFull file m defaultFuel deps with
      | .ok r => Json.mkObj [("spec", spec), ("model", m), ("ok", true), ("ignored", toJson r.ignored),
          ("ops", toJson (r.model.ops.map (·.1))), ("wf", r.model.wfB)]
      | .error e => Json.mkObj [("spec", spec), ("model", m), ("ok", false), ("error", e)]

/-- The safety verdict of a model's effect form: what `pipeline fxcheck` prints. -/
def fxCheckLine (file : File) (deps : List (String × File)) (model : String) : String × Bool :=
  match elabFxFull file model defaultFuel deps with
  | .error e => (s!"rejected: {e}", false)
  | .ok r =>
    let F := r.model
    match Pipeline.searchSorted F.subst with
    | .error e => (s!"not shown: {e}", false)
    | .ok S =>
      let t := Pipeline.Tree.ofList S
      let safe := Pipeline.checkTree F.subst t
      let strands := (S.filter F.strandsAt).length
      let ok := Pipeline.fxOn F t
      (s!"{if ok then "safe" else "not shown"}: {S.length} states, substituted model " ++
        s!"{if safe then "safe" else "not safe"}, link hypotheses {if F.wfB then "hold" else "fail"}, " ++
        s!"{strands} states break the commit rule", ok)

/-- Refinement `k` of a model's effect form: what `pipeline fxrefine` prints. -/
def fxRefineLine (file : File) (deps : List (String × File)) (model : String) (k : Nat) :
    String × Bool :=
  match elabRefineFx file deps model k with
  | .error e => (s!"rejected: {e}", false)
  | .ok r =>
    let ok := Pipeline.verifyFxRefineN r.model r.spec r.map
    let states := match Pipeline.searchSorted r.model.subst with
      | .ok S => s!"{S.length} states"
      | .error e => e
    (s!"{if ok then "refines" else "not shown"}: {states}, fairness " ++
      s!"{r.model.fairness.length} (model) {r.spec.fairness.length} (spec)", ok)

/-- Refinement `k` of a model, checked: what `pipeline refine` prints, and whether it passed. -/
def refineLine (file : File) (deps : List (String × File)) (model : String) (k : Nat) :
    String × Bool :=
  match elabRefine file deps model k with
  | .error e => (s!"rejected: {e}", false)
  | .ok r =>
    -- `verifyRefineN` is about the model without constraints (`ClosedRefines`).
    if !r.model.plain then
      ("rejected: refinement of a model with constraints or step properties", false) else
    let (states, closed) := match Pipeline.search r.model with
      | .ok S => (s!"{S.length} states", (S.all fun s => r.model.view.subB
          (Pipeline.succs r.model r.model.next s) (r.model.fairness.map fun (a : Pipeline.Fair) => Pipeline.succs r.model a.act s) s) ||
          (let T := Pipeline.indexTree S
           Pipeline.closedB r.model S (Pipeline.indexIn r.model.view.cmp T S.length)))
      | .error e => (e, true)
    let ok := Pipeline.verifyRefineN r.model r.spec r.map
    (s!"{if ok then "refines" else "not shown"}: {states}, fairness {r.model.fairness.length} " ++
      s!"(model) {r.spec.fairness.length} (spec)" ++
      (if closed then "" else "; the fairness is not machine closed"),
     ok)

/-- `pipeline props`: each temporal property of a model, checked under its fairness
(`ElabProps`): `holds`, `not shown` (the checker answered no; no counterexample is claimed),
`not a checked shape`, or why it is not modelled. `ok` is `checkElabProps`. -/
def propsLine (file : File) (deps : List (String × File)) (model : String) : String × Bool :=
  match elabFull file model defaultFuel deps with
  | .error e => ((Json.mkObj [("rejected", e)]).compress, false)
  | .ok r => match Pipeline.searchSorted r.model with
    | .error e => ((Json.mkObj [("search", e)]).compress, false)
    | .ok S =>
      let t : Pipeline.VTree := Pipeline.Tree.ofList S
      let each := r.props.map fun (n, φ) =>
        let v := if Pipeline.checkProp r.model t (S.length + 1) φ then "holds" else
          match φ.goals r.model (fun _ => none) with
          | none => "not a checked shape"
          | some _ => "not shown"
        Json.mkObj [("property", n), ("verdict", v)]
      let errs := r.propErrs.map fun (n, e) =>
        Json.mkObj [("property", n), ("verdict", s!"not modelled: {e}")]
      let ok := propsOn r S
      ((Json.mkObj [("model", model), ("states", S.length), ("ok", ok),
        ("properties", Json.arr (each ++ errs).toArray)]).compress, ok)

def Tally.report (t : Tally) : Json :=
  Json.mkObj [("states", t.states), ("sampled", t.sampled), ("truncated", t.truncated),
    ("agree", t.agree), ("inconclusive", t.inconclusive), ("mismatched", t.mismatched),
    ("mismatches", toJson t.mismatches), ("predicates", toJson t.predicates),
    ("skipped", toJson t.skipped)]

/-- The tree as a Lean module that defines `name`. -/
def leanModule (source name : String) (file : File) : String :=
  s!"import Pipeline.Surface.Ast\n\n/-! Generated by `pipeline lean` from `ast_dump`'s tree of `{source}`. Do not edit. -/\n\n" ++
  s!"namespace Pipeline.Surface.Gen\n\nset_option maxRecDepth 100000 in\ndef {name} : File :=\n" ++
  (Std.Format.pretty (Std.Format.nest 2 (repr file)) 110) ++ "\n\nend Pipeline.Surface.Gen\n"

end Pipeline.Surface
