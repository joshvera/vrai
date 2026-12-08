import Lean.Data.Json
import SpockIR.Syntax

/-!
# Reading and writing `spock_ir` JSON

`spock_ir` derives serde's `Serialize`, so the Rust side of the export is
`serde_json::to_string(&program)`. Serde tags enums externally: a unit variant is a string
(`"Stop"`), any other a one-key object (`{"Yield": e}`), a tuple variant's payload an array and
a struct variant's an object. Lean's derived `FromJson` does not use that shape, so the codec is
written here by hand. `encode` writes what serde writes, minus spans and `files`; the round-trip
check (`spockir encode`, `ci/roundtrip.py`) compares the two on every corpus model.
-/

namespace SpockIR

open Lean (Json ToJson toJson)

abbrev D := Except String

/-- A serde enum value: its variant name and payload (`null` for a unit variant). -/
def variant (j : Json) : D (String × Json) :=
  match j with
  | .str s => pure (s, Json.null)
  | _ => do
    let o ← j.getObj?
    match o.toList with
    | [(k, v)] => pure (k, v)
    | _ => throw s!"expected a one-key object, got {j.compress}"

def field (j : Json) (k : String) : D Json := j.getObjVal? k

/-- An optional object field: absent or `null` is `none`. -/
def fieldOpt (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

def nat (j : Json) : D Nat := j.getNat?
def int (j : Json) : D Int := j.getInt?
def arr (j : Json) : D (List Json) := do return (← j.getArr?).toList
def str (j : Json) : D String := j.getStr?
def bool (j : Json) : D Bool := j.getBool?
def nats (j : Json) : D (List Nat) := do (← arr j).mapM nat
def at_ (xs : List Json) (i : Nat) : D Json :=
  match xs[i]? with
  | some x => pure x
  | none => throw s!"missing element {i}"

def natsOpt (j : Json) (k : String) : D (List Nat) :=
  match fieldOpt j k with
  | some v => nats v
  | none => pure []

def natOpt (j : Json) (k : String) : D (Option Nat) :=
  match fieldOpt j k with
  | some v => some <$> nat v
  | none => pure none

/-! ## Decoding -/

def decodeTy (j : Json) : D Ty := do
  let (k, v) ← variant j
  match k with
  | "Bool" => pure .bool
  | "Int" => pure .int
  | "Nat" => pure .nat
  | "Range" => return .range (← nat (← field v "lo")) (← nat (← field v "hi"))
  | "Def" => return .defn (← nat v)
  | "Set" => return .set (← nat v)
  | "Map" => do let xs ← arr v; return .map (← nat (← at_ xs 0)) (← nat (← at_ xs 1))
  | "Seq" => return .seq (← nat v)
  | "Tuple" => return .tuple (← nats v)
  | "BitVec" => pure (.bitvec v)
  | _ => throw s!"unknown Type {k}"

def decodeField (j : Json) : D Field :=
  return { name := ← str (← field j "name"), ty := ← nat (← field j "ty") }

def decodeTypeDef (j : Json) : D TypeDef := do
  let (k, v) ← variant (← field j "kind")
  let kind ← match k with
    | "Struct" => TypeDefKind.struct <$> ((← arr v).mapM decodeField)
    | "Variant" => TypeDefKind.variant <$> ((← arr v).mapM fun c => do
        return { name := ← str (← field c "name"), fields := ← (← arr (← field c "fields")).mapM decodeField })
    | "Atoms" => TypeDefKind.atoms <$> ((← arr v).mapM str)
    | "Abstract" => pure TypeDefKind.abstract
    | _ => throw s!"unknown TypeDefKind {k}"
  return { name := ← str (← field j "name"), kind }

def decodeLocal (j : Json) : D Local :=
  return { name := ← str (← field j "name"), ty := ← nat (← field j "ty") }

def decodeUnOp (j : Json) : D UnOp := do
  match ← str j with
  | "Not" => pure .not
  | "Neg" => pure .neg
  | k => throw s!"unknown UnOp {k}"

def binOps : List (String × BinOp) :=
  [("And", .and), ("Or", .or), ("Implies", .implies), ("Eq", .eq), ("Ne", .ne), ("Lt", .lt),
   ("Le", .le), ("Gt", .gt), ("Ge", .ge), ("Add", .add), ("Sub", .sub), ("Mul", .mul),
   ("Div", .div), ("Rem", .rem), ("Union", .union), ("Intersect", .intersect), ("Diff", .diff),
   ("In", .mem), ("Subset", .subset), ("Concat", .concat)]

def decodeBinOp (j : Json) : D BinOp := do
  let k ← str j
  match binOps.lookup k with
  | some op => pure op
  | none => throw s!"unknown BinOp {k}"

def builtins : List (String × Builtin) :=
  [("Len", .len), ("Keys", .keys), ("HasKey", .hasKey), ("Remove", .remove),
   ("RangeSet", .rangeSet), ("RangeSetExcl", .rangeSetExcl), ("UnionAll", .unionAll),
   ("Subsets", .subsets), ("Maps", .maps), ("Push", .push), ("Head", .head), ("Tail", .tail),
   ("Slice", .slice), ("Elements", .elements), ("Min", .min), ("Max", .max),
   ("ToNat", .toNat), ("Defined", .defined)]

def decodeBuiltin (j : Json) : D Builtin := do
  let (k, v) ← variant j
  if k == "BitVec" then return .bitvec v
  match builtins.lookup k with
  | some b => pure b
  | none => throw s!"unknown Builtin {k}"

partial def decodePattern (j : Json) : D Pattern := do
  let (k, v) ← variant j
  match k with
  | "Wild" => pure .wild
  | "Bind" => return .bind (← nat v)
  | "Bool" => return .bool (← bool v)
  | "Int" => return .int (← int v)
  | "Atom" => do let xs ← arr v; return .atom (← nat (← at_ xs 0)) (← nat (← at_ xs 1))
  | "Ctor" => do
    let xs ← arr v
    return .ctor (← nat (← at_ xs 0)) (← nat (← at_ xs 1)) (← (← arr (← at_ xs 2)).mapM decodePattern)
  | "Tuple" => return .tuple (← (← arr v).mapM decodePattern)
  | "Or" => return .or (← (← arr v).mapM decodePattern)
  | "BitVec" => pure (.bitvec v)
  | _ => throw s!"unknown Pattern {k}"

mutual
  partial def decodeExpr (j : Json) : D Expr := do
    return .mk (← decodeKind (← field j "kind")) (← nat (← field j "ty"))

  partial def decodeExprs (j : Json) : D (List Expr) := do (← arr j).mapM decodeExpr

  partial def decodeDomain (j : Json) : D Domain := do
    let (k, v) ← variant j
    match k with
    | "Set" => return .set (← decodeExpr v)
    | "Type" => return .type (← nat v)
    | "Seq" => return .seq (← decodeExpr v)
    | _ => throw s!"unknown Domain {k}"

  partial def decodeBinders (j : Json) : D (List (LocalId × Domain)) := do (← arr j).mapM fun b => do
      let xs ← arr b
      return (← nat (← at_ xs 0), ← decodeDomain (← at_ xs 1))

  partial def decodePathStep (j : Json) : D PathStep := do
    let (k, v) ← variant j
    match k with
    | "Field" => return .field (← nat v)
    | "Component" => return .component (← nat v)
    | "Index" => return .index (← decodeExpr v)
    | _ => throw s!"unknown PathStep {k}"

  partial def decodeKind (j : Json) : D ExprKind := do
    let (k, v) ← variant j
    match k with
    | "Bool" => return .bool (← bool v)
    | "Int" => return .int (← int v)
    | "Atom" => do let xs ← arr v; return .atom (← nat (← at_ xs 0)) (← nat (← at_ xs 1))
    | "Const" => return .const (← nat v)
    | "Local" => return .local_ (← nat v)
    | "Field" => do let xs ← arr v; return .field (← decodeExpr (← at_ xs 0)) (← nat (← at_ xs 1))
    | "Component" => do
      let xs ← arr v; return .component (← decodeExpr (← at_ xs 0)) (← nat (← at_ xs 1))
    | "Index" => do
      let xs ← arr v; return .index (← decodeExpr (← at_ xs 0)) (← decodeExpr (← at_ xs 1))
    | "Unary" => do
      let xs ← arr v; return .unary (← decodeUnOp (← at_ xs 0)) (← decodeExpr (← at_ xs 1))
    | "Binary" => do
      let xs ← arr v
      return .binary (← decodeBinOp (← at_ xs 0)) (← decodeExpr (← at_ xs 1)) (← decodeExpr (← at_ xs 2))
    | "Builtin" => do
      let xs ← arr v; return .builtin (← decodeBuiltin (← at_ xs 0)) (← decodeExprs (← at_ xs 1))
    | "Call" => do let xs ← arr v; return .call (← nat (← at_ xs 0)) (← decodeExprs (← at_ xs 1))
    | "If" => return .ite (← decodeExpr (← field v "cond")) (← decodeExpr (← field v "then")) (← decodeExpr (← field v "otherwise"))
    | "Match" => do
      let arms ← (← arr (← field v "arms")).mapM fun a => do
        let xs ← arr a; return (← decodePattern (← at_ xs 0), ← decodeExpr (← at_ xs 1))
      return .match_ (← decodeExpr (← field v "scrutinee")) arms
    | "Let" => return .let_ (← nat (← field v "local")) (← decodeExpr (← field v "value")) (← decodeExpr (← field v "body"))
    | "Struct" => do let xs ← arr v; return .struct (← nat (← at_ xs 0)) (← decodeExprs (← at_ xs 1))
    | "Ctor" => do
      let xs ← arr v
      return .ctor (← nat (← at_ xs 0)) (← nat (← at_ xs 1)) (← decodeExprs (← at_ xs 2))
    | "Tuple" => return .tuple (← decodeExprs v)
    | "Set" => return .set (← decodeExprs v)
    | "Seq" => return .seq (← decodeExprs v)
    | "Map" => return .map (← (← arr v).mapM fun p => do
        let xs ← arr p; return (← decodeExpr (← at_ xs 0), ← decodeExpr (← at_ xs 1)))
    | "Update" => do
      let ups ← (← arr (← field v "updates")).mapM fun u => do
        let xs ← arr u
        return (← (← arr (← at_ xs 0)).mapM decodePathStep, ← decodeExpr (← at_ xs 1))
      return .update (← decodeExpr (← field v "base")) ups
    | "Quant" => return .quant (← bool (← field v "exists")) (← decodeBinders (← field v "binders")) (← decodeExpr (← field v "body"))
    | "Choose" => return .choose (← nat (← field v "local")) (← decodeDomain (← field v "domain")) (← decodeExpr (← field v "body"))
    | "SumOf" => return .sumOf (← decodeBinders (← field v "binders")) (← decodeExpr (← field v "value"))
    | "SetOf" | "SeqOf" => do
      let filter ← match fieldOpt v "filter" with
        | some f => some <$> decodeExpr f
        | none => pure none
      let bs ← decodeBinders (← field v "binders")
      let val ← decodeExpr (← field v "value")
      return if k == "SetOf" then .setOf bs filter val else .seqOf bs filter val
    | "MapOf" => return .mapOf (← nat (← field v "local")) (← decodeDomain (← field v "domain")) (← decodeExpr (← field v "value"))
    | "Enabled" => do
      let xs ← arr v; return .enabled (← nat (← at_ xs 0)) (← decodeExprs (← at_ xs 1))
    | "BitVec" => pure (.bitvec v)
    | _ => throw s!"unknown ExprKind {k}"
end

partial def decodeStep (j : Json) : D Step := do
  let (k, v) ← variant j
  match k with
  | "Yield" => return .yield (← decodeExpr v)
  | "Stop" => pure .stop
  | "Let" => return .let_ (← nat (← field v "local")) (← decodeExpr (← field v "value")) (← decodeStep (← field v "then"))
  | "OneOf" => return .oneOf (← nat (← field v "local")) (← decodeDomain (← field v "domain")) (← decodeStep (← field v "then"))
  | "Any" => return .any (← (← arr v).mapM decodeStep)
  | "If" => return .ite (← decodeExpr (← field v "cond")) (← decodeStep (← field v "then")) (← decodeStep (← field v "otherwise"))
  | "Match" => do
    let arms ← (← arr (← field v "arms")).mapM fun a => do
      let xs ← arr a; return (← decodePattern (← at_ xs 0), ← decodeStep (← at_ xs 1))
    return .match_ (← decodeExpr (← field v "scrutinee")) arms
  | "Bind" => return .bind (← nat (← field v "local")) (← nat (← field v "action")) (← decodeExprs (← field v "args")) (← decodeStep (← field v "then"))
  | "Random" => return .random (← nat (← field v "local")) (← decodeDomain (← field v "domain")) (← decodeExpr (← field v "outcome"))
  | _ => throw s!"unknown Step {k}"

def decodeLocals (j : Json) : D (List Local) := do (← arr j).mapM decodeLocal

def decodeConst (j : Json) : D Const := do
  let value ← match fieldOpt j "value" with
    | some v => some <$> decodeExpr v
    | none => pure none
  return { name := ← str (← field j "name"), ty := ← nat (← field j "ty"),
           locals := ← decodeLocals (← field j "locals"), value }

def decodeFunction (j : Json) : D Function :=
  return { name := ← str (← field j "name"), params := ← nat (← field j "params"),
           locals := ← decodeLocals (← field j "locals"), ret := ← nat (← field j "ret"),
           body := ← decodeExpr (← field j "body"), recursive := ← bool (← field j "recursive") }

def decodeAction (j : Json) : D Action :=
  return { name := ← str (← field j "name"), params := ← nat (← field j "params"),
           locals := ← decodeLocals (← field j "locals"), body := ← decodeStep (← field j "body") }

def decodeFairness (j : Json) : D Fairness :=
  return { action := ← nat (← field j "action"), args := ← decodeExprs (← field j "args"),
           binders := ← decodeBinders (← field j "binders"),
           locals := (← arr (← field j "locals")).length, strong := ← bool (← field j "strong"),
           changes := ← natOpt j "changes" }

def decodeRefinement (j : Json) : D Refinement :=
  return { map := ← nat (← field j "map"), init := ← nat (← field j "init"),
           next := ← nat (← field j "next"),
           fairness := ← (← arr (← field j "fairness")).mapM decodeFairness }

def decodeModel (j : Json) : D Model := do
  -- IR older than F0014 may write fairness in another shape; the round trip and the walk
  -- diff don't read it, and the certificate loader checks that every condition decoded.
  let fair := match (← field j "fairness") with
    | .arr xs => (xs.toList.mapM decodeFairness).toOption.getD []
    | _ => []
  let refinements ← match fieldOpt j "refinements" with
    | some v => (← arr v).mapM decodeRefinement
    | none => pure []
  return {
    name := ← str (← field j "name"), init := ← nat (← field j "init"),
    next := ← nat (← field j "next"), hidden := ← natsOpt j "hidden", log := ← natOpt j "log",
    assumptions := ← nats (← field j "assumptions"), invariants := ← nats (← field j "invariants"),
    inductive_ := ← natsOpt j "inductive", stepProperties := ← nats (← field j "step_properties"),
    constraints := ← nats (← field j "constraints"),
    stepConstraints := ← nats (← field j "step_constraints"),
    properties := ← field j "properties", fairness := ← field j "fairness",
    symmetry := ← nats (← field j "symmetry"), view := ← natOpt j "view",
    deadlock := ← bool (← field j "deadlock"), terminal := ← natOpt j "terminal",
    fair, refinements }

def arrOf {α : Type} (j : Json) (k : String) (f : Json → D α) : D (Array α) := do
  return (← (← arr (← field j k)).mapM f).toArray

def decodeProgram (j : Json) : D Program := do
  return {
    tys := ← arrOf j "tys" decodeTy, types := ← arrOf j "types" decodeTypeDef,
    consts := ← arrOf j "consts" decodeConst, fns := ← arrOf j "fns" decodeFunction,
    actions := ← arrOf j "actions" decodeAction, state := ← nat (← field j "state"),
    model := ← decodeModel (← field j "model") }

/-! ## Encoding, for the round trip -/

def tag (k : String) (v : Json) : Json := Json.mkObj [(k, v)]
def jarr (xs : List Json) : Json := Json.arr xs.toArray
def jnat (n : Nat) : Json := toJson n
def jnats (xs : List Nat) : Json := jarr (xs.map jnat)

def encodeTy : Ty → Json
  | .bool => Json.str "Bool"
  | .int => Json.str "Int"
  | .nat => Json.str "Nat"
  | .range lo hi => tag "Range" (Json.mkObj [("lo", jnat lo), ("hi", jnat hi)])
  | .defn t => tag "Def" (jnat t)
  | .set e => tag "Set" (jnat e)
  | .map k v => tag "Map" (jnats [k, v])
  | .seq e => tag "Seq" (jnat e)
  | .tuple ts => tag "Tuple" (jnats ts)
  | .bitvec raw => tag "BitVec" raw

def encodeField (f : Field) : Json := Json.mkObj [("name", Json.str f.name), ("ty", jnat f.ty)]

def encodeTypeDef (t : TypeDef) : Json :=
  let kind := match t.kind with
    | .struct fs => tag "Struct" (jarr (fs.map encodeField))
    | .variant cs => tag "Variant" (jarr (cs.map fun c =>
        Json.mkObj [("name", Json.str c.name), ("fields", jarr (c.fields.map encodeField))]))
    | .atoms ns => tag "Atoms" (jarr (ns.map Json.str))
    | .abstract => Json.str "Abstract"
  Json.mkObj [("name", Json.str t.name), ("kind", kind)]

def encodeLocal (l : Local) : Json := Json.mkObj [("name", Json.str l.name), ("ty", jnat l.ty)]

def encodeUnOp : UnOp → Json
  | .not => Json.str "Not"
  | .neg => Json.str "Neg"

def encodeBinOp (op : BinOp) : Json :=
  match binOps.find? (fun p => p.2 == op) with
  | some (k, _) => Json.str k
  | none => Json.null

def encodeBuiltin : Builtin → Json
  | .bitvec raw => tag "BitVec" raw
  | .len => Json.str "Len" | .keys => Json.str "Keys" | .hasKey => Json.str "HasKey" | .remove => Json.str "Remove"
  | .rangeSet => Json.str "RangeSet" | .rangeSetExcl => Json.str "RangeSetExcl" | .unionAll => Json.str "UnionAll"
  | .subsets => Json.str "Subsets" | .maps => Json.str "Maps" | .push => Json.str "Push" | .head => Json.str "Head"
  | .tail => Json.str "Tail" | .slice => Json.str "Slice" | .elements => Json.str "Elements" | .min => Json.str "Min"
  | .max => Json.str "Max" | .toNat => Json.str "ToNat" | .defined => Json.str "Defined"

partial def encodePattern : Pattern → Json
  | .wild => Json.str "Wild"
  | .bind l => tag "Bind" (jnat l)
  | .bool b => tag "Bool" (toJson b)
  | .int n => tag "Int" (toJson n)
  | .atom t i => tag "Atom" (jnats [t, i])
  | .ctor t i ps => tag "Ctor" (jarr [jnat t, jnat i, jarr (ps.map encodePattern)])
  | .tuple ps => tag "Tuple" (jarr (ps.map encodePattern))
  | .or ps => tag "Or" (jarr (ps.map encodePattern))
  | .bitvec raw => tag "BitVec" raw

mutual
  partial def encodeExpr : Expr → Json
    | .mk k ty => Json.mkObj [("kind", encodeKind k), ("ty", jnat ty)]

  partial def encodeDomain : Domain → Json
    | .set e => tag "Set" (encodeExpr e)
    | .type t => tag "Type" (jnat t)
    | .seq e => tag "Seq" (encodeExpr e)

  partial def encodeBinders (bs : List (LocalId × Domain)) : Json :=
    jarr (bs.map fun (l, d) => jarr [jnat l, encodeDomain d])

  partial def encodePathStep : PathStep → Json
    | .field i => tag "Field" (jnat i)
    | .component i => tag "Component" (jnat i)
    | .index e => tag "Index" (encodeExpr e)

  partial def encodeKind : ExprKind → Json
    | .bool b => tag "Bool" (toJson b)
    | .int n => tag "Int" (toJson n)
    | .atom t i => tag "Atom" (jnats [t, i])
    | .const c => tag "Const" (jnat c)
    | .local_ l => tag "Local" (jnat l)
    | .field e i => tag "Field" (jarr [encodeExpr e, jnat i])
    | .component e i => tag "Component" (jarr [encodeExpr e, jnat i])
    | .index e k => tag "Index" (jarr [encodeExpr e, encodeExpr k])
    | .unary op e => tag "Unary" (jarr [encodeUnOp op, encodeExpr e])
    | .binary op a b => tag "Binary" (jarr [encodeBinOp op, encodeExpr a, encodeExpr b])
    | .builtin b args => tag "Builtin" (jarr [encodeBuiltin b, jarr (args.map encodeExpr)])
    | .call f args => tag "Call" (jarr [jnat f, jarr (args.map encodeExpr)])
    | .ite c t e => tag "If" (Json.mkObj
        [("cond", encodeExpr c), ("then", encodeExpr t), ("otherwise", encodeExpr e)])
    | .match_ s arms => tag "Match" (Json.mkObj [("scrutinee", encodeExpr s),
        ("arms", jarr (arms.map fun (p, e) => jarr [encodePattern p, encodeExpr e]))])
    | .let_ l v b => tag "Let" (Json.mkObj
        [("local", jnat l), ("value", encodeExpr v), ("body", encodeExpr b)])
    | .struct t fs => tag "Struct" (jarr [jnat t, jarr (fs.map encodeExpr)])
    | .ctor t i args => tag "Ctor" (jarr [jnat t, jnat i, jarr (args.map encodeExpr)])
    | .tuple es => tag "Tuple" (jarr (es.map encodeExpr))
    | .set es => tag "Set" (jarr (es.map encodeExpr))
    | .seq es => tag "Seq" (jarr (es.map encodeExpr))
    | .map es => tag "Map" (jarr (es.map fun (k, v) => jarr [encodeExpr k, encodeExpr v]))
    | .update b ups => tag "Update" (Json.mkObj [("base", encodeExpr b),
        ("updates", jarr (ups.map fun (p, e) => jarr [jarr (p.map encodePathStep), encodeExpr e]))])
    | .quant ex bs body => tag "Quant" (Json.mkObj
        [("exists", toJson ex), ("binders", encodeBinders bs), ("body", encodeExpr body)])
    | .choose l d body => tag "Choose" (Json.mkObj
        [("local", jnat l), ("domain", encodeDomain d), ("body", encodeExpr body)])
    | .setOf bs f v => tag "SetOf" (Json.mkObj [("binders", encodeBinders bs),
        ("filter", match f with | some f => encodeExpr f | none => Json.null),
        ("value", encodeExpr v)])
    | .seqOf bs f v => tag "SeqOf" (Json.mkObj [("binders", encodeBinders bs),
        ("filter", match f with | some f => encodeExpr f | none => Json.null),
        ("value", encodeExpr v)])
    | .sumOf bs v => tag "SumOf" (Json.mkObj [("binders", encodeBinders bs), ("value", encodeExpr v)])
    | .mapOf l d v => tag "MapOf" (Json.mkObj
        [("local", jnat l), ("domain", encodeDomain d), ("value", encodeExpr v)])
    | .enabled a args => tag "Enabled" (jarr [jnat a, jarr (args.map encodeExpr)])
    | .bitvec raw => tag "BitVec" raw
end

partial def encodeStep : Step → Json
  | .yield e => tag "Yield" (encodeExpr e)
  | .stop => Json.str "Stop"
  | .let_ l v k => tag "Let" (Json.mkObj
      [("local", jnat l), ("value", encodeExpr v), ("then", encodeStep k)])
  | .oneOf l d k => tag "OneOf" (Json.mkObj
      [("local", jnat l), ("domain", encodeDomain d), ("then", encodeStep k)])
  | .any bs => tag "Any" (jarr (bs.map encodeStep))
  | .ite c t e => tag "If" (Json.mkObj
      [("cond", encodeExpr c), ("then", encodeStep t), ("otherwise", encodeStep e)])
  | .match_ s arms => tag "Match" (Json.mkObj [("scrutinee", encodeExpr s),
      ("arms", jarr (arms.map fun (p, k) => jarr [encodePattern p, encodeStep k]))])
  | .bind l a args k => tag "Bind" (Json.mkObj [("local", jnat l), ("action", jnat a),
      ("args", jarr (args.map encodeExpr)), ("then", encodeStep k)])
  | .random l d o => tag "Random" (Json.mkObj
      [("local", jnat l), ("domain", encodeDomain d), ("outcome", encodeExpr o)])

def encodeLocals (ls : List Local) : Json := jarr (ls.map encodeLocal)

def optNat : Option Nat → Json
  | some n => jnat n
  | none => Json.null

def encodeModel (m : Model) : Json :=
  -- serde skips these when empty or `None`.
  let skippable : List (String × Json) :=
    (if m.hidden.isEmpty then [] else [("hidden", jnats m.hidden)]) ++
    (match m.log with | some a => [("log", jnat a)] | none => []) ++
    (if m.inductive_.isEmpty then [] else [("inductive", jnats m.inductive_)]) ++
    (match m.terminal with | some f => [("terminal", jnat f)] | none => [])
  Json.mkObj ([("name", Json.str m.name), ("init", jnat m.init), ("next", jnat m.next),
    ("assumptions", jnats m.assumptions), ("invariants", jnats m.invariants),
    ("step_properties", jnats m.stepProperties), ("constraints", jnats m.constraints),
    ("step_constraints", jnats m.stepConstraints), ("properties", m.properties),
    ("fairness", m.fairness), ("symmetry", jnats m.symmetry), ("view", optNat m.view),
    ("deadlock", toJson m.deadlock)] ++ skippable)

def encodeProgram (p : Program) : Json :=
  Json.mkObj [
    ("tys", jarr (p.tys.toList.map encodeTy)),
    ("types", jarr (p.types.toList.map encodeTypeDef)),
    ("consts", jarr (p.consts.toList.map fun c => Json.mkObj [("name", Json.str c.name), ("ty", jnat c.ty),
      ("locals", encodeLocals c.locals),
      ("value", match c.value with | some e => encodeExpr e | none => Json.null)])),
    ("fns", jarr (p.fns.toList.map fun f => Json.mkObj [("name", Json.str f.name), ("params", jnat f.params),
      ("locals", encodeLocals f.locals), ("ret", jnat f.ret), ("body", encodeExpr f.body),
      ("recursive", toJson f.recursive)])),
    ("actions", jarr (p.actions.toList.map fun a => Json.mkObj [("name", Json.str a.name),
      ("params", jnat a.params), ("locals", encodeLocals a.locals), ("body", encodeStep a.body)])),
    ("state", jnat p.state),
    ("model", encodeModel p.model)]

end SpockIR
