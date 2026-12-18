import Pipeline.Search
import Pipeline.Surface.Decode
import Pipeline.Surface.Diff
import Pipeline.Surface.RefineDiff
import Pipeline.RefineVerify
import Pipeline.FxVerify
import Pipeline.Surface.Verify
import Pipeline.Typing
import Pipeline.Constrained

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

/-- One line per model of a file: whether the front end accepts it, whether it checks
assumptions alone, and what it ignored. -/
def censusLines (spec : String) (fe : Frontend) : List Json :=
  fe.models.map fun m =>
    match fe.meaning m with
    | .ok r => Json.mkObj [("spec", spec), ("model", m), ("ok", true), ("ignored", toJson r.ignored),
        ("assumptions_only", toJson r.assumptionsOnly),
        ("stabs", toJson (r.stabs.map (·.1))), ("typed", typedJson r.model)]
    | .error e => Json.mkObj [("spec", spec), ("model", m), ("ok", false), ("error", e)]

/-- One line per model of a file that binds a handler: whether the front end gives its effect
form. -/
def fxCensusLines (spec : String) (fe : Frontend) : List Json :=
  fe.models.filterMap fun m =>
    if !fe.binds m then none else some <|
      match fe.fxMeaning m with
      | .ok r => Json.mkObj [("spec", spec), ("model", m), ("ok", true), ("ignored", toJson r.ignored),
          ("ops", toJson (r.model.ops.map (·.1))), ("wf", r.model.wfB)]
      | .error e => Json.mkObj [("spec", spec), ("model", m), ("ok", false), ("error", e)]

/-- The safety verdict of a model's effect form: what `pipeline fxcheck` prints. -/
def fxCheckLine (fe : Frontend) (model : String) : String × Bool :=
  match fe.fxMeaning model with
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
def fxRefineLine (fe : Frontend) (model : String) (k : Nat) : String × Bool :=
  match fe.fxRefined model k with
  | .error e => (s!"rejected: {e}", false)
  | .ok r =>
    let ok := Pipeline.verifyFxRefineN r.model r.spec r.map
    let states := match Pipeline.searchSorted r.model.subst with
      | .ok S => s!"{S.length} states"
      | .error e => e
    (s!"{if ok then "refines" else "not shown"}: {states}, fairness " ++
      s!"{r.model.fairness.length} (model) {r.spec.fairness.length} (spec)", ok)

/-- Refinement `k` of a model, checked: what `pipeline refine` prints, and whether it passed. -/
def refineLine (fe : Frontend) (model : String) (k : Nat) : String × Bool :=
  match fe.refined model k with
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

/-- Aggregate and per-property results on the same searched states. -/
def propsResult (model : String) (r : Meaning) (errors : List (String × String))
    (S : List TypedTLA.Val) : String × Bool :=
  let t : Pipeline.VTree := Pipeline.Tree.ofList S
  let ok := propsOn r S
  -- Aggregate success already establishes each property. On failure, keep
  -- individual results only when the shared prerequisites still hold.
  let blocked := if ok then none else propsBlocker r t
  let each := r.props.map fun (n, φ) =>
    let result (v : String) (extra : List (String × Json) := []) :=
      Json.mkObj ([("property", toJson n), ("verdict", toJson v)] ++ extra)
    if blocked.isSome then result "not shown"
    else if ok || Pipeline.checkPropIn r.model t (S.length + 1) φ then result "holds"
    else match φ.goals r.model (fun _ => none) with
      | none => result "not a checked shape"
      | some gs =>
        if gs.all (Pipeline.goalDefined r.model t) then result "not shown"
        else result "not shown" [("why", "temporal predicate evaluation failed")]
  let errs := errors.map fun (n, e) =>
    Json.mkObj [("property", n), ("verdict", s!"not modelled: {e}")]
  let why := if ok || blocked.isSome || Pipeline.checkTreeC r.model t then blocked
    else some "safety not shown"
  let fields := [("model", toJson model), ("states", toJson S.length), ("ok", toJson ok),
    ("properties", Json.arr (each ++ errs).toArray)]
  ((Json.mkObj (fields ++ why.toList.map fun e => ("why", toJson e))).compress, ok)

/-- `pipeline props`: each temporal property of a model, checked under its fairness
(`ElabProps`): `holds`, `not shown` (the checker answered no; no counterexample is claimed),
`not a checked shape`, or why it is not modelled. `ok` is `checkElabProps`. -/
def propsLine (fe : Frontend) (model : String)
    (display : List (String × String) → Except String (List (String × String)) := Except.ok) :
    String × Bool :=
  match fe.meaning model with
  | .error e => ((Json.mkObj [("rejected", e)]).compress, false)
  | .ok r => match display r.propErrs, Pipeline.searchSorted r.model with
    | .error e, _ => ((Json.mkObj [("rejected", e)]).compress, false)
    | _, .error e => ((Json.mkObj [("search", e)]).compress, false)
    | .ok errors, .ok S => propsResult model r errors S

def Tally.report (t : Tally) : Json :=
  Json.mkObj [("states", t.states), ("sampled", t.sampled), ("truncated", t.truncated),
    ("agree", t.agree), ("inconclusive", t.inconclusive), ("mismatched", t.mismatched),
    ("mismatches", toJson t.mismatches), ("predicates", toJson t.predicates),
    ("skipped", toJson t.skipped)]

/-- The states of a constrained model in breadth-first order and the number of levels, the
first being the initial states (`spock check`'s depth), or why the search stopped. Untrusted:
the verdict below rests on `checkTreeC_sound` and `refuteCB_sound`, not on this. -/
def levelsC (M : Pipeline.Model) (limit : Nat := 1000000) : Except String (List TypedTLA.Val × Nat) := Id.run do
  if (M.evA (fun _ => none) M.init).2 then return .error "the initial states err"
  let mut seen : Std.TreeSet TypedTLA.Val compare := {}
  let mut order : Array TypedTLA.Val := #[]
  let mut frontier : Array TypedTLA.Val := #[]
  for s in Pipeline.initsC M do
    if !seen.contains s then
      seen := seen.insert s; order := order.push s; frontier := frontier.push s
  let mut depth := if frontier.isEmpty then 0 else 1
  while !frontier.isEmpty do
    let mut next : Array TypedTLA.Val := #[]
    for s in frontier do
      if (M.evA (Pipeline.Model.env s) M.next).2 then return .error "a step errs"
      for t in Pipeline.succsC M s do
        if !seen.contains t then
          if order.size ≥ limit then return .error s!"more than {limit} states"
          seen := seen.insert t; order := order.push t; next := next.push t
    if !next.isEmpty then depth := depth + 1
    frontier := next
  return .ok (order.toList, depth)

/-- A model's safety verdict, to compare with `spock check --json` on the same file: what
`pipeline verdict` prints. `safe` is `SafeC` by `checkTreeC_sound` on the searched states, with
their count, generated transitions and depth, and a root by `hasInitC_iff`. `unsafe` is
`¬ SafeC` by `initialChecksC_complete` or `refuteCB_sound`. `unknown` is neither within the
search limits. `no_states` reports the assumptions of a model without behavior. `empty_init`
is a hard error outside the safety verdicts. `ignored` lists what `SafeC` does not speak
about (liveness, refinement, symmetry, `expect`). -/
def verdictLine (fe : Frontend) (model : String) : Json :=
  match fe.meaning model with
  | .error e => Json.mkObj [("model", Json.str model), ("rejected", Json.str e)]
  | .ok r =>
    let M := r.model
    let base := [("model", Json.str model), ("ignored", toJson r.ignored)]
    let refuted := fun (why : String) =>
      if Pipeline.refuteCB M then Json.mkObj (base ++ [("verdict", Json.str "unsafe")])
      else Json.mkObj (base ++ [("verdict", Json.str "unknown"), ("why", Json.str why)])
    if r.assumptionsOnly then
      Json.mkObj (base ++ [("verdict", Json.str "no_states"),
        ("assumptions", toJson (Pipeline.verifyAssumed M))])
    else if !Pipeline.initialChecksC M then
      Json.mkObj (base ++ [("verdict", Json.str "unsafe")])
    else if (Pipeline.initsC M).isEmpty then
      Json.mkObj (base ++ [("verdict", Json.str "empty_init")])
    else
    match levelsC M with
    | .error e => refuted e
    | .ok (S, depth) =>
      let sorted : Std.TreeSet TypedTLA.Val compare := S.foldl (·.insert ·) {}
      if Pipeline.checkTreeC M (Pipeline.Tree.ofList sorted.toList) then
        let gen := S.foldl (fun n s => n + (M.evA (Pipeline.Model.env s) M.next).1.length) 0
        Json.mkObj (base ++ [("verdict", Json.str "safe"), ("distinct", toJson S.length),
          ("generated", toJson <| gen + (M.evA (fun _ => none) M.init).1.length), ("depth", toJson depth)])
      else refuted "the check fails on the searched states"

/-- A source graph as a Lean module that defines `name`, its JSON text (`Tr.Frontend.ofJson`).
The graph's `root`, the absolute directory the exporter ran in, is emptied: nothing reads it,
and the module must not depend on the machine that wrote it. -/
def leanGraphModule (source name json : String) : String :=
  let text := match Lean.Json.parse json with
    | .ok j => (j.setObjVal! "root" (.str "")).compress
    | .error _ => json.trimAscii.toString
  s!"/-! Generated by `pipeline leangraph` from `surface_ast_dump`'s source graph of `{source}`. " ++
  "Do not edit. -/\n\nnamespace Pipeline.Surface.GenG\n\n" ++
  s!"def {name} : String :=\n  {text.quote}\n\nend Pipeline.Surface.GenG\n"

end Pipeline.Surface
