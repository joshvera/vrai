import Surface.Json
import Pipeline.Surface.Cli
import Pipeline.Surface.Erase
import Pipeline.Surface.Tr.Model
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

/-- Equality up to the names of bound variables: `env` pairs the variables bound so far,
innermost first. `elab` names some binders by its fuel (`__b{fuel}`), which the translator
does not mirror. -/
def alphaEq : Nat → List (TypedTLA.Var × TypedTLA.Var) → TypedTLA.Expr → TypedTLA.Expr → Bool
  | 0, _, _, _ => false
  | n + 1, env, a, b => match a, b with
  | .var x, .var y => match env.find? (fun p => p.1 == x || p.2 == y) with
      | some (a, b) => a == x && b == y
      | none => x == y
    | .boolLit a, .boolLit b => a == b
    | .intLit a, .intLit b => a == b
    | .atomLit a, .atomLit b => a == b
    | .not a, .not b | .fst a, .fst b | .snd a, .snd b | .inl a, .inl b | .inr a, .inr b
    | .setCard a, .setCard b | .bigUnion a, .bigUnion b | .powerset a, .powerset b
    | .mapDom a, .mapDom b | .seqSingle a, .seqSingle b | .head a, .head b | .tail a, .tail b
    | .seqLen a, .seqLen b | .bvNot a, .bvNot b => alphaEq n env a b
    | .and a1 a2, .and b1 b2 | .or a1 a2, .or b1 b2 | .imp a1 a2, .imp b1 b2
    | .eq a1 a2, .eq b1 b2 | .add a1 a2, .add b1 b2 | .sub a1 a2, .sub b1 b2
    | .mul a1 a2, .mul b1 b2 | .div a1 a2, .div b1 b2 | .mod a1 a2, .mod b1 b2
    | .lt a1 a2, .lt b1 b2 | .le a1 a2, .le b1 b2 | .pair a1 a2, .pair b1 b2
    | .setInsert a1 a2, .setInsert b1 b2 | .rangeSet a1 a2, .rangeSet b1 b2
    | .mem a1 a2, .mem b1 b2 | .setUnion a1 a2, .setUnion b1 b2
    | .setInter a1 a2, .setInter b1 b2 | .setDiff a1 a2, .setDiff b1 b2
    | .setMaps a1 a2, .setMaps b1 b2 | .mapIdx a1 a2, .mapIdx b1 b2
    | .seqAppend a1 a2, .seqAppend b1 b2 | .seqIdx a1 a2, .seqIdx b1 b2 =>
      alphaEq n env a1 b1 && alphaEq n env a2 b2
    | .ite a1 a2 a3, .ite b1 b2 b3 | .mapUpdate a1 a2 a3, .mapUpdate b1 b2 b3
    | .seqSlice a1 a2 a3, .seqSlice b1 b2 b3 =>
      alphaEq n env a1 b1 && alphaEq n env a2 b2 && alphaEq n env a3 b3
    | .setEmpty, .setEmpty | .mapEmpty, .mapEmpty | .seqEmpty, .seqEmpty => true
    | .letIn x a1 a2, .letIn y b1 b2 => alphaEq n env a1 b1 && alphaEq n ((x, y) :: env) a2 b2
    | .forallIn x a1 a2, .forallIn y b1 b2 | .existsIn x a1 a2, .existsIn y b1 b2
    | .mapOf x a1 a2, .mapOf y b1 b2 | .choose x a1 a2, .choose y b1 b2 =>
      alphaEq n env a1 b1 && alphaEq n ((x, y) :: env) a2 b2
    | .comp x a1 a2 a3, .comp y b1 b2 b3 =>
      alphaEq n env a1 b1 && alphaEq n ((x, y) :: env) a2 b2 && alphaEq n ((x, y) :: env) a3 b3
    | .matchSum s x a1 x' a2, .matchSum t y b1 y' b2 =>
      alphaEq n env s t && alphaEq n ((x, y) :: env) a1 b1 && alphaEq n ((x', y') :: env) a2 b2
    | .call f a, .call g b => alphaEq n env (TypedTLA.Expr.var f) (TypedTLA.Expr.var g) && alphaEq n env a b
    | .letRec f x a1 a2, .letRec g y b1 b2 =>
      alphaEq n ((x, y) :: (f, g) :: env) a1 b1 && alphaEq n ((f, g) :: env) a2 b2
    | a, b => a == b

/-- `alphaEq` on actions. -/
def alphaEqA (n : Nat) (env : List (TypedTLA.Var × TypedTLA.Var)) :
    TypedTLA.Action → TypedTLA.Action → Bool
  | .ret a, .ret b => alphaEq n env a b
  | .letAct x a p, .letAct y b q => alphaEq n env a b && alphaEqA n ((x, y) :: env) p q
  | .req a p, .req b q => alphaEq n env a b && alphaEqA n env p q
  | .oneOf x a p, .oneOf y b q => alphaEq n env a b && alphaEqA n ((x, y) :: env) p q
  | .any ps, .any qs => ps.length == qs.length && alphasA n env ps qs
  | _, _ => false
where
  alphasA (n : Nat) (env : List (TypedTLA.Var × TypedTLA.Var)) :
      List TypedTLA.Action → List TypedTLA.Action → Bool
    | p :: ps, q :: qs => alphaEqA n env p q && alphasA n env ps qs
    | _, _ => true

/-- One part of a model: its name, the translator's term or action, and `elab`'s. -/
inductive Part where
  | expr (name : String) (tr : E TypedTLA.Expr) (ref : TypedTLA.Expr)
  | act (name : String) (tr : E TypedTLA.Action) (ref : TypedTLA.Action)

/-- The assumptions of a model, translated and `elab`'s. -/
def assumptionParts (st : _root_.Surface.Check.St) (M : Pipeline.Model) : List Part :=
  let refs := ((setting st "assumptions").map listOf).getD []
  (refs.zip M.assumes).map fun (r, e) =>
    .expr s!"assumptions {repr r.sp}" ((·.e) <$> assumption st r) e

/-- The parts of a model to compare: each of `elab`'s, with the translator's in its place. -/
def parts (st : _root_.Surface.Check.St) (c : CTy) (S : TypedTLA.Ty) (main : Nat)
    (M : Pipeline.Model) : List Part :=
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
    exprs "terminal" (fun r => (·.e) <$> statePred st S r) M.terminal.toList

def trdiff (graphs : String) : IO UInt32 := do
  let show_ := (← IO.getEnv "TRDIFF_SHOW").isSome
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
      if rust.isSome then continue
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
        let .ok (_, main) := refFn st initRef | skip "init"; notCompared := notCompared + 1; continue
        pure (parts st c S main r.model)
      models := models + 1
      let mut whole := true
      for p in ps do
        compared := compared + 1
        let (name, res) := match p with
          | .expr n t e => (n, t.map fun t => (alphaEq 100000 [] t e, s!"{repr t}", s!"{repr e}"))
          | .act n t e => (n, t.map fun t => (alphaEqA 100000 [] t e, s!"{repr t}", s!"{repr e}"))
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
        match trModel st with
        | .ok t =>
          if t.M.deadlock == r.model.deadlock && t.M.invs.length == r.model.invs.length &&
              t.M.fairness.length == r.model.fairness.length then typed := typed + 1
          else differ := s!"{entry.path} {m}: the model" :: differ
        | .error err =>
          differ := s!"{entry.path} {m}: the model ({err})" :: differ
  IO.println (Json.mkObj [("models", toJson models), ("typed", toJson typed), ("not_compared", toJson notCompared),
    ("compared", toJson compared), ("same", toJson same),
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
