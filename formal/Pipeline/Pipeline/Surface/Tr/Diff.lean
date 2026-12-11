import Surface.Json
import Pipeline.Surface.Cli
import Pipeline.Surface.Erase
import Pipeline.Surface.Tr.Sym
import Pipeline.Surface.Tr.FxAlpha
import Pipeline.Surface.Tr.FxRefine
import Pipeline.Typing

/-!
# `pipeline trdiff`: the translator's models against `elab`'s (F0019 S4e)

For every model of the corpus that `elab` accepts, the translator's model must be `elab`'s,
part for part, up to the names of bound variables: assumptions, `init`, `next`, the
declared-types invariant, the invariants, fairness, constraints, step constraints and
properties, and the terminal predicate. The translator's model carries its typing
(`trModel`, `Model.Typed`). The command fails unless every such model is translated, typed
and equal (coverage parity); the summary counts the translator's refusals by reason.
-/

namespace Pipeline.Surface.Tr

open Lean TypedTLA
open Pipeline.Surface.Front (CTy)

abbrev SModelEntry := _root_.Surface.ModelEntry

/-- One part of a model: its name, the translator's term or action, and `elab`'s. -/
inductive Part where
  | expr (name : String) (tr : E TypedTLA.Expr) (ref : TypedTLA.Expr)
  | act (name : String) (tr : E TypedTLA.Action) (ref : TypedTLA.Action)
  | temp (name : String) (tr : E (String × Temp)) (ref : String × Temp)
  /-- A part compared by its own test: whether equal, and both sides shown. -/
  | cmp (name : String) (res : E (Bool × String × String))

/-- The assumptions of a model, translated and `elab`'s. -/
def assumptionParts (st : _root_.Surface.Check.St) (M : Pipeline.Model) : List Part :=
  let refs := ((setting st "assumptions").map listOf).getD []
  (refs.zip M.assumes).map fun (r, e) =>
    .expr s!"assumptions {repr r.sp}" ((·.e) <$> assumption st r) e

/-- The temporal properties `elab` models, each against the translator's. -/
def propParts (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (elabd : Elabd) : List Part :=
  let refs := ((setting st "properties").map listOf).getD []
  refs.filterMap fun r =>
    let name := match r with
      | .mk (.path p) _ => (p.segments.getLast?.map (·.text)).getD "?"
      | _ => "?"
    (elabd.props.find? (·.1 == name)).map fun e =>
      .temp s!"property {name}" ((fun (n, t) => (n, t.φ)) <$> trProp st S r) e

/-- Each refinement `elab` models (`Elab.elabRefine`, without symmetry blocks), against the
translator's: the spec, as a model, and the mapping. -/
def refineParts (st : _root_.Surface.Check.St) (file : File) (deps : List (String × File))
    (m : String) : List Part :=
  (List.range st.refined.size).filterMap fun k =>
    match elabRefine file deps m k with
    | .error _ => none
    | .ok e => some (.cmp s!"refinement {k}" do
        let t ← trRefine st k
        let fields := [("init", alphaEqA alphaFuel [] [] t.spec.init e.spec.init),
          ("next", alphaEqA alphaFuel [] [] t.spec.next e.spec.next),
          ("invs", alphaList t.spec.invs e.spec.invs),
          ("fairness", alphaFair t.spec.fairness e.spec.fairness),
          ("map", alphaEq alphaFuel [] [] t.map.e e.map)]
        let bad := fields.filter (!·.2)
        return (t.spec.alpha e.spec && bad.isEmpty,
          s!"{bad.map (·.1)}: {repr t.spec.invs} {repr t.spec.fairness.length}",
          s!"{repr e.spec.invs} {repr e.spec.fairness.length}"))

/-- Two lists of constants, by name and `alphaEq`. -/
def constsSame (as bs : List (TypedTLA.Var × TypedTLA.Expr)) : Bool :=
  as.length == bs.length && (as.zip bs).all fun (a, b) =>
    a.1 == b.1 && alphaEq alphaFuel [] [] a.2 b.2

/-- Under the model's `symmetry`, the model and each refinement `elab` models
(`elabModelSym`, `elabRefineSym`), against the translator's. -/
def symParts (st : _root_.Surface.Check.St) (file : File) (deps : List (String × File))
    (m : String) : List Part :=
  if (setting st "symmetry").isNone then [] else
  let model : List Part := match elabModelSym file m with
    | .error _ => []
    | .ok e => [.cmp "symmetry: model" do
        let t ← trModelSym st
        return (t.model.alpha e.model && constsSame t.consts e.consts && t.sym == e.sym,
          s!"{t.consts.length} {repr t.sym}", s!"{e.consts.length} {repr e.sym}")]
  let refines : List Part := (List.range st.refined.size).filterMap fun k =>
    match elabRefineSym file deps m k with
    | .error _ => none
    | .ok e => some (.cmp s!"symmetry: refinement {k}" do
        let t ← trRefineSym st k
        return (t.model.alpha e.model && t.spec.alpha e.spec &&
            alphaEq alphaFuel [] [] t.map e.map && constsSame t.consts e.consts && t.sym == e.sym,
          s!"{t.consts.length} {repr t.sym}", s!"{e.consts.length} {repr e.sym}"))
  model ++ refines

/-- The effect form `elab` gives (`Elab.elabFxFull`), against the translator's (`trFx`). -/
def fxParts (st : _root_.Surface.Check.St) (file : File) (deps : List (String × File))
    (m : String) : List Part :=
  if st.effects.isEmpty then [] else
  match elabFxFull file m defaultFuel deps with
  | .error _ => []
  | .ok e => [.cmp "effect form" do
      let t ← trFx st file m
      let F := t.F
      let G := e.model
      let fields := [("ops", alphaOps F.ops G.ops), ("assumes", alphaList F.assumes G.assumes),
        ("init", alphaEqF alphaFuel [] [] F.init G.init),
        ("next", alphaEqF alphaFuel [] [] F.next G.next),
        ("invs", alphaList F.invs G.invs), ("hinvs", alphaList F.hinvs G.hinvs),
        ("fairness", alphaFairF F.fairness G.fairness), ("deadlock", F.deadlock == G.deadlock),
        ("props", F.props.length == G.props.length &&
          (F.props.zip G.props).all fun (a, b) => alphaTemp [] a b),
        ("state", t.state == e.state), ("carrier", t.carrier == e.carrier),
        ("fields", t.fields == e.fields), ("invNames", t.invNames == e.invNames),
        ("propNames", t.propNames == e.propNames),
        ("propErrs", t.propErrs.map (·.1) == e.propErrs.map (·.1)),
        ("ignored", t.ignored == e.ignored)]
      let bad := (fields.filter (!·.2)).map (·.1)
      -- `alpha` is the hypothesis of `elabFx_typed_of_tr`: `elab`'s effect form is then typed
      return (bad.isEmpty && F.alpha G,
        s!"{bad}: {repr F.ops.length} ops {repr F.init} {t.invNames} {t.ignored}",
        s!"{repr G.ops.length} ops {repr G.init} {e.invNames} {e.ignored}")] ++
    -- Each refinement of the effect form `elab` models (`Elab.elabRefineFx`).
    (List.range st.refined.size).filterMap fun k =>
      match elabRefineFx file deps m k with
      | .error _ => none
      | .ok e => some (.cmp s!"effect form: refinement {k}" do
          let t ← trRefineFx st file m k
          let fields := [("spec", t.spec.alpha e.spec),
            ("map", alphaEq alphaFuel [] [] t.map.e e.map),
            ("carrier", t.fx.carrier == e.carrier), ("fields", t.fx.fields == e.fields)]
          let bad := (fields.filter (!·.2)).map (·.1)
          return (bad.isEmpty, s!"{bad}: {repr t.map.e}", s!"{repr e.map}"))

/-- The parts of a model to compare: each of `elab`'s, with the translator's in its place. -/
def parts (st : _root_.Surface.Check.St) (c : CTy) (S : TypedTLA.Ty) (main : Nat)
    (elabd : Elabd) : List Part :=
  let M := elabd.model
  let refs (k : String) : List SExpr := ((setting st k).map listOf).getD []
  let exprs (k : String) (f : SExpr → E TypedTLA.Expr) (es : List TypedTLA.Expr) : List Part :=
    ((refs k).zip es).map fun (r, e) => .expr s!"{k} {repr r.sp}" (f r) e
  let stepActs := [("init", false, M.init), ("next", true, M.next)].filterMap fun (k, withSelf, ea) =>
    (setting st k).map fun ref =>
      let Γ : TyEnv := if withSelf then Pipeline.Model.selfTy S else fun _ => none
      .act k ((·.a) <$> stepAct st S ref Γ withSelf) ea
  let nInvs := (refs "invariants").length
  let typeOk : List Part := match M.invs.take (M.invs.length - nInvs) with
    | [e] => [.expr "declared types" (do
        match ← typeOkOf st c S main with
        | some t => pure t.e
        | none => throw "translator: no declared-types invariant") e]
    | _ => match typeOkOf st c S main with
      | .ok none => []
      | _ => [.expr "declared types" (throw "translator: elab has no declared-types invariant") (.boolLit true)]
  let fair : List Part := match setting st "fairness" with
    | none => []
    | some e =>
      let cx : Cx := { st, unit := main, fn := "fair", self := some "self" }
      match trFair S 1000 (Pipeline.Model.selfTy S) cx e with
      | .ok fs =>
        if fs.length != M.fairness.length then
          [.expr "fairness" (throw "translator: a different number of fairness conditions") (.boolLit true)]
        else (fs.zip M.fairness).map fun (f, g) =>
          if f.strong == g.strong then .act "fairness" (pure f.act.a) g.act
          else .expr "fairness" (throw "translator: a different strength") (.boolLit true)
      | .error err => if M.fairness.isEmpty then [] else [.expr "fairness" (throw err) (.boolLit true)]
  assumptionParts st M ++ stepActs ++ typeOk ++
    exprs "invariants" (fun r => (·.e) <$> statePred st S r) (M.invs.drop (M.invs.length - nInvs)) ++
    fair ++
    exprs "constraints" (fun r => (·.e) <$> statePred st S r) M.constraints ++
    exprs "step_constraints" (fun r => (·.e) <$> stepPred st S r) M.stepConstraints ++
    exprs "step_properties" (fun r => (·.e) <$> stepPred st S r) M.stepProps ++
    exprs "terminal" (fun r => (·.e) <$> statePred st S r) M.terminal.toList ++
    propParts st S elabd

/-- The fields of `elab`'s result the translator's differs in, beside the parts. -/
def fullDiffs (t : TFull) (r : Elabd) : List String :=
  let preds (as : List (String × Tm .empty (Pipeline.Model.selfTy t.model.S) .bool))
      (bs : List (String × TypedTLA.Expr)) : Bool :=
    as.length == bs.length && (as.zip bs).all fun (a, b) =>
      a.1 == b.1 && alphaEq alphaFuel [] [] a.2.e b.2
  [("model", t.model.M.alpha r.model),
   ("state", t.state == r.state),
   ("invNames", t.invNames == r.invNames),
   ("stabs", preds t.stabs r.stabs),
   ("props", t.props.length == r.props.length && (t.props.zip r.props).all fun (a, b) =>
      a.1 == b.1 && alphaTemp [] a.2.φ b.2),
   ("propErrs", t.propErrs.map (·.1) == r.propErrs.map (·.1)),
   ("ignored", t.ignored == r.ignored),
   ("leads", t.leads.length == r.leads.length && (t.leads.zip r.leads).all fun (a, b) =>
      a.1 == b.1 && alphaEq alphaFuel [] [] a.2.1.e b.2.1 && alphaEq alphaFuel [] [] a.2.2.e b.2.2),
   ("constraintNames", t.constraintNames == r.constraintNames),
   ("stepConstraintNames", t.stepConstraintNames == r.stepConstraintNames),
   ("stepPropNames", t.stepPropNames == r.stepPropNames),
   ("terminalName", t.terminalName == r.terminalName),
   ("inductiveInv", match t.inductiveInv, r.inductiveInv with
      | some as, some bs => alphaList (as.map (·.e)) bs
      | none, none => true
      | _, _ => false)].filterMap fun (k, ok) =>
    if ok then none else some k

def trdiff (graphs : String) : IO UInt32 := do
  let show_ := (← IO.getEnv "TRDIFF_SHOW").isSome
  -- Also the models `lower.rs` rejects, where `elab` accepts them (`check` may too: it does not
  -- mirror every effect check).
  let all := (← IO.getEnv "TRDIFF_ALL").isSome
  let mut fxForms : Nat := 0
  let mut same : Nat := 0
  let mut differ : List String := []
  let mut refused : Std.HashMap String Nat := {}
  let mut compared : Nat := 0
  let mut models : Nat := 0
  let mut typed : Nat := 0
  let mut notCompared : Nat := 0
  for line in (← IO.FS.readFile graphs).splitOn "\n" do
    if line.all Char.isWhitespace then continue
    if (Json.parse line >>= (·.getObjVal? "error")).toOption.isSome then continue
    let g ← match Json.parse line >>= _root_.Surface.decodeGraph with
      | .ok g => pure g
      | .error e => throw (IO.userError s!"{graphs}: {e}")
    let some entry := g.files.head? | continue
    let .ok f := SurfaceErase.file entry.ast | continue
    let deps := g.files.tail.filterMap fun sf => match SurfaceErase.file sf.ast with
      | .ok a => some ((sf.module.getD "").replace "/" "::", a)
      | .error _ => none
    for (m, rust) in g.lowered do
      if rust.isSome && !all then continue
      let .ok r := elabFull f m defaultFuel deps | continue
      let skip (why : String) : IO Unit := do
        if show_ then IO.eprintln s!"not compared {entry.path} {m}: {why}"
      let st ← match Front.run g m with
        | .ok st => pure st
        | .error e => skip e; notCompared := notCompared + 1; continue
      let ps ← if stateless st then pure (assumptionParts st r.model) else
        let some initRef := setting st "init" | skip "no init"; notCompared := notCompared + 1; continue
        let (c, S) ← match stateOf st with
          | .ok r => pure r
          | .error e => skip e; notCompared := notCompared + 1; continue
        let .ok (_, main, _) := refFn st initRef | skip "init"; notCompared := notCompared + 1; continue
        pure (parts st c S main r ++ refineParts st f deps m ++ symParts st f deps m ++
          fxParts st f deps m)
      models := models + 1
      let mut whole := true
      for p in ps do
        compared := compared + 1
        let (name, res) := match p with
          | .expr n t e => (n, t.map fun t => (alphaEq alphaFuel [] [] t e, s!"{repr t}", s!"{repr e}"))
          | .act n t e => (n, t.map fun t => (alphaEqA alphaFuel [] [] t e, s!"{repr t}", s!"{repr e}"))
          | .cmp n r => (n, r)
          | .temp n t e => (n, t.map fun (t : String × Temp) =>
              (t.1 == e.1 && alphaTemp [] t.2 e.2, s!"{repr t}", s!"{repr e}"))
        if name == "effect form" then fxForms := fxForms + 1
        match res with
        | .ok (true, _, _) => same := same + 1
        | .ok (false, t, e) =>
          whole := false
          differ := s!"{entry.path} {m}: {name}" :: differ
          if show_ then IO.eprintln s!"{entry.path} {m}: {name}\ntranslator: {t}\nelab: {e}"
        | .error err =>
          whole := false
          if show_ then IO.eprintln s!"refused {entry.path} {m} {name}: {err}"
          let reason := (err.splitOn " at ").head!
          refused := refused.insert reason (refused.getD reason 0 + 1)
      -- The whole model, typed by construction, is `elab`'s where every part is.
      if whole then
        match trFull st with
        | .ok t =>
          match fullDiffs t r with
          -- `model` is the hypothesis of `elab_typed_of_tr`: `elab`'s model is then well typed
          | [] => typed := typed + 1
          | ks => differ := s!"{entry.path} {m}: {ks}" :: differ
        | .error err =>
          differ := s!"{entry.path} {m}: the model ({err})" :: differ
  IO.println (Json.mkObj [("models", toJson models), ("typed", toJson typed), ("not_compared", toJson notCompared),
    ("compared", toJson compared), ("effect_forms", toJson fxForms), ("same", toJson same),
    ("differ", toJson differ.length),
    ("refused", toJson (refused.fold (fun n _ k => n + k) 0))]).compress
  for (reason, n) in refused.toList.mergeSort (fun a b => a.2 ≥ b.2) do
    IO.println s!"  {n} {reason}"
  for d in differ.reverse.take 30 do IO.println s!"differ: {d}"
  -- Coverage parity: every model `elab` accepts is translated, typed, and equal to `elab`'s.
  let nRefused := refused.fold (fun n _ k => n + k) 0
  return if differ.isEmpty && nRefused == 0 && notCompared == 0 && typed == models && models > 0
    then 0 else 1

end Pipeline.Surface.Tr
