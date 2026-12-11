import Surface.Json
import Pipeline.Surface.Cli
import Pipeline.Surface.Erase
import Pipeline.Surface.Tr.Expr
import Pipeline.Typing

/-!
# `pipeline trdiff`: the translator's terms against `elab`'s (F0019 S4e)

For every model of the corpus that `check` and `elab` both accept, the translator's invariants
must be `elab`'s, term for term (`elab` puts the declared-types invariant first; the rest are
the model's, in order). The translator refuses what it does not translate yet; the summary
counts its reasons.
-/

namespace Pipeline.Surface.Tr

open Lean TypedTLA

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

/-- The model's setting `key`, the child's winning. -/
def setting (st : _root_.Surface.Check.St) (key : String) : Option SExpr :=
  st.model.entries.reverse.findSome? fun
    | .set k v _ => if k.text == key then some v else none
    | _ => none

def listOf (e : SExpr) : List SExpr := match e with
  | .mk (.seq items) _ => items
  | e => [e]

/-- A predicate of the state, `Owner::f` with `fn f(self) -> Bool`, over `self` (`elabPred`). -/
def statePred (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (ref : SExpr) :
    E (Tm .empty (Pipeline.Model.selfTy S) .bool) := do
  let .mk (.path p) _ := ref | throw "translator: a predicate that is not a name"
  let key := "::".intercalate (p.segments.map (·.text))
  let some (f, u) := st.fnDefs.get? key | throw s!"translator: no function {key}"
  if f.selfParam.isNone || !f.params.isEmpty then throw s!"translator: {key} is not a predicate"
  let fname := f.name.text
  let cx : Cx := { st, unit := u, fn := fname, self := some "self", stack := [fname] }
  let .mk stmts tail _ := f.body
  trBlockAt 1000 .empty (Pipeline.Model.selfTy S) cx .bool stmts tail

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

/-- The action `init` or `next` of a model (`Elab.elabParts`), with or without `self`. -/
def stepAct (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (ref : SExpr) (withSelf : Bool) :
    E (Σ Γ, Ta .empty Γ S) := do
  let .mk (.path p) _ := ref | throw "translator: an action that is not a name"
  let key := "::".intercalate (p.segments.map (·.text))
  let some (f, u) := st.fnDefs.get? key | throw s!"translator: no action {key}"
  let fname := f.name.text
  let cx : Cx := { st, unit := u, fn := fname, self := if withSelf then some "self" else none,
                   stack := [fname] }
  let .mk stmts tail _ := f.body
  let Γ : TypedTLA.TyEnv := if withSelf then Pipeline.Model.selfTy S else fun _ => none
  return ⟨Γ, ← trBlockA 1000 .empty Γ cx _ (Alg.act .empty S) (Out.top S) stmts tail⟩

def trdiff (graphs : String) : IO UInt32 := do
  let mut same : Nat := 0
  let mut differ : List String := []
  let mut refused : Std.HashMap String Nat := {}
  let mut compared : Nat := 0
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
      let .ok st := Front.run g m | continue
      let .ok r := elabFull f m defaultFuel deps | continue
      let some S := st.stateTy.bind (Front.lay st Front.layDepth) | continue
      for (k, withSelf, ea) in [("init", false, r.model.init), ("next", true, r.model.next)] do
        let some ref := setting st k | continue
        compared := compared + 1
        match stepAct st S ref withSelf with
        | .ok ⟨_, t⟩ =>
          if alphaEqA 100000 [] t.a ea then same := same + 1
          else
            differ := s!"{entry.path} {m}: {k}" :: differ
            if (← IO.getEnv "TRDIFF_SHOW").isSome then
              IO.eprintln s!"translator: {repr t.a}\nelab: {repr ea}"
        | .error e =>
          if (← IO.getEnv "TRDIFF_SHOW").isSome then IO.eprintln s!"refused {entry.path} {m} {k}: {e}"
          let reason := (e.splitOn " at ").head!
          refused := refused.insert reason (refused.getD reason 0 + 1)
      let refs := ((setting st "invariants").map listOf).getD []
      let elabInvs := r.model.invs.drop (r.model.invs.length - refs.length)
      for (ref, ei) in refs.zip elabInvs do
        compared := compared + 1
        match statePred st S ref with
        | .ok t =>
          if alphaEq 100000 [] t.e ei then same := same + 1
          else
            differ := s!"{entry.path} {m}: {repr ref.sp}" :: differ
            if (← IO.getEnv "TRDIFF_SHOW").isSome then
              IO.eprintln s!"translator: {repr t.e}\nelab: {repr ei}"
        | .error e =>
          if (← IO.getEnv "TRDIFF_SHOW").isSome then IO.eprintln s!"refused {entry.path} {m}: {e}"
          let reason := (e.splitOn " at ").head!
          refused := refused.insert reason (refused.getD reason 0 + 1)
  IO.println (Json.mkObj [("compared", toJson compared), ("same", toJson same),
    ("differ", toJson differ.length),
    ("refused", toJson (refused.fold (fun n _ k => n + k) 0))]).compress
  for (reason, n) in refused.toList.mergeSort (fun a b => a.2 ≥ b.2) do
    IO.println s!"  {n} {reason}"
  for d in differ.reverse.take 30 do IO.println s!"differ: {d}"
  return if differ.isEmpty && same > 0 then 0 else 1

end Pipeline.Surface.Tr
