import Pipeline.Surface.Tr.Reading

/-!
# `pipeline trcensus`: the models the translator accepts (F0019 S4d)

One line per model of the corpus that spock lowers: whether the translator gives it a model
(`trFull`, typed by construction), the translator's reason where it does not, the settings no
verdict speaks about. The summary counts the refusals by reason, most frequent first. A model
spock refuses (the exporter's `lowered`) must be refused: the command fails if the translator
accepts more than `MAX_WIDER` of them (default 0). `check` does not mirror the effect checks (`Surface/Check/Base.lean`); the
translator runs the effect form's handle discipline on the steps (`accept`, `disciplineOf`), so
it accepts a model with effects that spock refuses only where that discipline does not reach: the
commit rule, a handler per key, two handler fields, a state the effect form does not lay out.
`pipeline trirdiff` compares an accepted model with spock's IR.
-/

namespace Pipeline.Surface.Tr

open Lean

/-- A refusal without its position: what the summary counts. -/
def reasonOf (err : String) : String := (err.splitOn " at ").head!

/-- Collect finite law instances *before* the per-model size filter. Reuse Pure's
instance selection, including generic bounds. Recover the trait from the declaration
span, never by splitting an escaped constructor name. -/
private def lawRequests (file : _root_.Surface.File) : E (List Json) := do
  let traits := file.items.filterMap fun
    | .trait t => if _root_.Surface.Pure.isPure t then some (t.name.text, t) else none
    | _ => none
  let impls := file.items.filterMap fun
    | .impl i => do
      let tr ← i.traitPath
      let n := _root_.Surface.Pure.pathText tr
      guard (traits.lookup n).isSome
      some ({ traitName := n, item := i } : _root_.Surface.Pure.PureImpl)
    | _ => none
  let cs := _root_.Surface.Pure.cases { file, traits, impls := impls.toArray }
  let sizes := file.items.filterMap fun
    | .model m => some (m.name.text,
        _root_.Surface.Pure.Sizes.of (_root_.Surface.Pure.bindings m file) file)
    | _ => none
  cs.toList.mapM fun c => do
    let some (owner, _) := traits.find? (fun (_, t) =>
      t.laws.any (·.span.lo == c.law.span.lo)) | throw "missing trait for law"
    let inst := _root_.Surface.Pure.tyText c.inst
    -- Same bounds as Pure.lawItems. Check both rewrites against this list,
    -- so a missing generated invariant cannot masquerade as an over-limit case.
    let included := sizes.filterMap fun (m, sz) => do
      let n ← _root_.Surface.Pure.sizeAt file sz 33 c.inst
      let k ← _root_.Surface.Pure.checkedPow n c.law.params.length
      guard (k ≤ _root_.Surface.Pure.lawLimit)
      return m
    return Json.mkObj [("included", toJson included), ("name", toJson s!"{owner}<{inst}>::{c.law.name.text}"),
      ("alias", toJson s!"Laws::{c.ctor}"), ("offset", toJson c.law.span.lo)]

/-- Both front ends refused a concrete model. Inventory direct, named safety
requests from the source alone. Do not infer resolution or results from a
missing IR. Anything needing imports, spec expansion or liveness fails closed. -/
private def refusedRequests (g : _root_.Surface.Graph) (m why : String) : E Json := do
  let [src] := g.files | throw s!"{m}: refused model has imports"
  let .error err := accept g m | throw s!"{m}: accepted despite Rust refusal"
  let rm ← (_root_.Surface.Check.resolveModel src.ast m).mapError (·.msg)
  let mut claims := #[]
  for entry in rm.entries do
    let .set key value _ := entry | throw s!"{m}: unsupported entry in refused model"
    if key.text == "invariants" || key.text == "step_properties" then
      let kind := if key.text == "invariants" then "invariant" else "step_property"
      for ref in listOf value do
        let .mk (.path p) _ := ref | throw s!"{m}: expected a named safety request"
        claims := claims.push <| Json.mkObj [("kind", toJson kind),
          ("name", toJson (_root_.Surface.Pure.pathText p)), ("file", toJson g.entry)]
    else unless ["init", "next", "constraints", "step_constraints", "deadlock", "expect",
        "assumptions", "inductive"].contains key.text do
      throw s!"{m}: unsupported setting {key.text} in refused model"
  return Json.mkObj [("model", toJson m), ("claims", Json.arr claims),
    ("leanRefusal", toJson err), ("rustRefusal", toJson why),
    ("constrained", toJson (["constraints", "step_constraints"].any fun key =>
      !(((settingIn rm.entries key).map listOf).getD []).isEmpty))]

private def inlineAlias (i : Nat) (ref : SExpr) : String :=
  s!"property {i + 1}@{ref.sp.lo}"

/-- The checked meaning records anonymous refusals as "?". For display, translate
each inline request at its own source location and check the multiset of reasons.
No correspondence depends on the order of the translator's errors. -/
def reportRefusals (g : _root_.Surface.Graph) (m : String)
    (errors : List (String × String)) : E (List (String × String)) := do
  let (anon, named) := errors.partition (·.1 == "?")
  if anon.isEmpty then return errors
  let st ← Front.run g m
  let (_, S) ← stateOf st
  let refs := ((setting st "properties").map listOf).getD []
  let mut rows : Array (String × String) := #[]
  for ref in refs, i in [:refs.length] do
    if !(ref matches .mk (.path _) _) then
      if let .error why := trProp st S ref then
        rows := rows.push (inlineAlias i ref, why)
  unless (anon.map Prod.snd).mergeSort == (rows.toList.map Prod.snd).mergeSort do
    throw s!"{m}: inconsistent inline property refusals"
  return named ++ rows.toList

/-- Effective requests after inheritance, spec expansion and name resolution, before
translation. The CLI only returns short names, so keep its alias separate. -/
private def requests (g : _root_.Surface.Graph) (m : String) : E Json := do
  if let some (some why) := g.lowered.lookup m then return ← refusedRequests g m why
  -- Static-only types can resolve requests even when they have no proof layout.
  -- The verdict below still comes from the ordinary, narrower `accept`.
  let st ← match Front.run g m with
    | .ok st => pure st
    | .error _ =>
      (_root_.Surface.Check.checkStatic g m (record := true)).mapError (fun e => s!"{m}: {e.msg}")
  let mut claims := #[]
  for (key, kind) in [("invariants", "invariant"), ("step_properties", "step_property"),
                       ("properties", "temporal")] do
    let refs := ((setting st key).map listOf).getD []
    for ref in refs, i in [:refs.length] do
      -- Like Check.Model and Rust lowering, count *all* effective properties.
      -- An inline expression has no definition for refFn to resolve.
      if kind == "temporal" && !(ref matches .mk (.path _) _) then
        let name := s!"property {i + 1}"
        claims := claims.push <| Json.mkObj [("kind", toJson kind), ("name", toJson name),
          ("file", toJson g.entry), ("alias", toJson (inlineAlias i ref)), ("inline", toJson true),
          ("offset", toJson ref.sp.lo)]
        continue
      let (f, u, name) ← refFn st ref
      let some src := st.units[u]? | throw s!"missing unit {u}"
      claims := claims.push <| Json.mkObj [("kind", toJson kind), ("name", toJson name),
        ("file", toJson src.path), ("alias", toJson f.name.text), ("offset", toJson ref.sp.lo)]
  let rs := (entriesOf st).flatMap fun | .refines rs _ => rs | _ => []
  for r in rs, k in [:rs.length] do
    let some recd := st.refined[k]? | throw s!"missing refinement {k}"
    let some src := st.units[recd.unit]? | throw "missing spec unit"
    let target := _root_.Surface.Pure.pathText r.spec
    let mapping := _root_.Surface.Pure.pathText r.map
    claims := claims.push <| Json.mkObj [("kind", toJson "refinement"),
      ("name", toJson s!"refines {target} via {mapping}"), ("file", toJson src.path),
      ("offset", toJson r.span.lo), ("index", toJson k)]
  let bindings := st.model.entries.filterMap fun
    | .atoms _ _ sp | .const _ _ sp | .type _ _ _ sp => some (sp.lo, sp.hi)
    | _ => none
  return Json.mkObj [("model", toJson m), ("claims", Json.arr claims),
    ("constrained", toJson (["constraints", "step_constraints"].any fun key =>
      !(((setting st key).map listOf).getD []).isEmpty)),
    ("bindings", toJson bindings), ("fairness", toJson (setting st "fairness").isSome)]

/-- Only on ast_dump --inventory graphs. Enumerate Lean's rewrite independently
of Rust's lowered map, including entries that declare no models. -/
private def inventory (g : _root_.Surface.Graph) : E Json := do
  let some src := g.files.head? | throw "missing entry"
  let file ← (_root_.Surface.Pure.read src.ast).mapError (·.msg)
  let models := file.items.filterMap fun | .model m => some m.name.text | _ => none
  return Json.mkObj [("entry", toJson src.path), ("declared", toJson (graphModels g)),
    ("requests", toJson (← models.mapM (requests g))), ("laws", toJson (← lawRequests src.ast))]

def trcensus (graphs : String) (maxWider : Nat := 0) : IO UInt32 := do
  let mut refused : Std.HashMap String Nat := {}
  let mut models : Nat := 0
  let mut accepted : Nat := 0
  let mut refusedBySpock : Nat := 0
  let mut invalid : Nat := 0
  for line in (← IO.FS.readFile graphs).splitOn "\n" do
    if line.all Char.isWhitespace then continue
    let j ← IO.ofExcept (Json.parse line)
    -- Malformed cases are legitimate in trir. Surface their identities instead
    -- of silently dropping them. The property differential rejects these rows.
    if let .ok e := j.getObjVal? "error" then
      IO.println (Json.mkObj [("entry", ← IO.ofExcept (j.getObjVal? "entry")), ("error", e)]).compress
      continue
    let g ← match _root_.Surface.decodeGraph j with
      | .ok g => pure g
      | .error e => throw (IO.userError s!"{graphs}: {e}")
    let some entry := g.files.head? | throw (IO.userError s!"{g.entry}: empty graph")
    let detailed := (j.getObjVal? "inventory").isOk
    if detailed then
      match inventory g with
      | .ok row => IO.println row.compress
      | .error e => throw (IO.userError s!"{g.entry}: {e}")
    for (m, rust) in g.lowered do
      if let some why := rust then
        -- A model spock refuses: `check` refuses it before the translator sees it.
        refusedBySpock := refusedBySpock + 1
        if (accept g m).toOption.isSome then
          invalid := invalid + 1
          IO.println s!"accepted, and spock refuses it: {entry.path} {m}: {why}"
        continue
      models := models + 1
      let res := accept g m
      let fields := [("spec", toJson entry.path), ("model", toJson m)]
      match res with
      | .ok t =>
        accepted := accepted + 1
        let errors ← if detailed then IO.ofExcept (reportRefusals g m t.propErrs) else pure []
        let fields := if !detailed then fields else fields ++
          [("translated", toJson (t.props.map Prod.fst)), ("unsupported", toJson errors),
           ("fairness", toJson t.model.M.fairness.length)]
        IO.println (Json.mkObj (fields ++ [("ok", toJson true), ("ignored", toJson t.ignored)])).compress
      | .error err =>
        refused := refused.insert (reasonOf err) (refused.getD (reasonOf err) 0 + 1)
        IO.println (Json.mkObj (fields ++ [("ok", toJson false), ("error", toJson err)])).compress
  IO.println (Json.mkObj [("models", toJson models), ("accepted", toJson accepted),
    ("spock_refuses", toJson refusedBySpock), ("accepted_spock_refuses", toJson invalid)]).compress
  for (reason, n) in refused.toList.mergeSort (fun a b => a.2 ≥ b.2) do
    IO.println s!"  {n} {reason}"
  -- The translator accepts no model that spock refuses (beyond `maxWider`, for a corpus of
  -- cases of the checks `check` does not mirror).
  return if invalid ≤ maxWider && models > 0 then 0 else 1

end Pipeline.Surface.Tr
