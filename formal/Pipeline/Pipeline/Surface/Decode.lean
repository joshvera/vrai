import SpockIR.Json
import Pipeline.Surface.Ast

/-!
# Reading the syntax tree `tools/spock/ast_dump.rs` writes

One decoder per node kind, in the shape `ast_dump.rs` writes: an enum is tagged as serde tags
it, a struct is an object, and `Option` is `null` or the value. The JSON helpers are
`SpockIR.Json`'s. A tag the decoder does not know is an error, never a default.
-/

namespace Pipeline.Surface

open Lean (Json)
open SpockIR (D variant field arr str bool nat int at_)

def strs (j : Json) : D (List String) := do (← arr j).mapM str

/-- `null` is `none`. -/
def optOf {α : Type} (f : Json → D α) : Json → D (Option α)
  | .null => pure none
  | j => some <$> f j

def listOf {α : Type} (f : Json → D α) (j : Json) : D (List α) := do (← arr j).mapM f

def decodeUnaryOp (j : Json) : D UnaryOp := do
  match ← str j with
  | "Not" => pure .not
  | "Neg" => pure .neg
  | s => throw s!"unknown unary operator {s}"

def binaryOps : List (String × BinaryOp) :=
  [("Implies", .implies), ("Or", .or), ("And", .and), ("Eq", .eq), ("Ne", .ne), ("Lt", .lt),
   ("Le", .le), ("Gt", .gt), ("Ge", .ge), ("In", .in_), ("Union", .union),
   ("Intersect", .intersect), ("Xor", .xor), ("Shl", .shl), ("Shr", .shr), ("Add", .add),
   ("Sub", .sub), ("Concat", .concat), ("Mul", .mul), ("Div", .div), ("Rem", .rem)]

def decodeBinaryOp (j : Json) : D BinaryOp := do
  let s ← str j
  match binaryOps.lookup s with
  | some op => pure op
  | none => throw s!"unknown binary operator {s}"

def decodeQuant (j : Json) : D Quant := do
  match ← str j with
  | "All" => pure .all
  | "Exists" => pure .exists_
  | "Choose" => pure .choose
  | "Sum" => pure .sum
  | s => throw s!"unknown quantifier {s}"

partial def decodePattern (j : Json) : D Pattern := do
  let (k, v) ← variant j
  match k with
  | "Wild" => pure .wild
  | "Path" => return .path (← strs v)
  | "Int" => return .int (← int v)
  | "BitVec" => return .bitvec (← str v)
  | "Bool" => return .bool (← bool v)
  | "Positional" => do
    let xs ← arr v
    return .positional (← strs (← at_ xs 0)) (← listOf decodePattern (← at_ xs 1))
  | "Named" => do
    let fields ← listOf (fun f => do
      let xs ← arr f
      return (← str (← at_ xs 0), ← optOf decodePattern (← at_ xs 1))) (← field v "fields")
    return .named (← strs (← field v "path")) fields (← bool (← field v "rest"))
  | "Tuple" => return .tuple (← listOf decodePattern v)
  | "Or" => return .or (← listOf decodePattern v)
  | _ => throw s!"unknown pattern {k}"

mutual
  partial def decodeTypeExpr (j : Json) : D TypeExpr := do
    let (k, v) ← variant j
    match k with
    | "Path" => do
      let xs ← arr v
      return .path (← strs (← at_ xs 0)) (← listOf decodeTypeExpr (← at_ xs 1))
    | "Tuple" => return .tuple (← listOf decodeTypeExpr v)
    | "Range" =>
      return .range (← decodeExpr (← field v "lo")) (← decodeExpr (← field v "hi"))
        (← bool (← field v "inclusive"))
    | _ => throw s!"unknown type {k}"

  partial def decodeBinder (j : Json) : D Binder := do
    let (k, v) ← variant (← field j "domain")
    let domain ← match k with
      | "In" => Domain.in_ <$> decodeExpr v
      | "Type" => Domain.type <$> decodeTypeExpr v
      | _ => throw s!"unknown domain {k}"
    return .mk (← decodePattern (← field j "pattern")) domain

  partial def decodeStmt (j : Json) : D Stmt := do
    let (k, v) ← variant j
    match k with
    | "Let" =>
      return .let_ (← decodePattern (← field v "pattern")) (← optOf decodeTypeExpr (← field v "ty"))
        (← decodeExpr (← field v "value"))
    | "Require" => return .require (← decodeExpr v)
    | "RequireLet" =>
      return .requireLet (← decodePattern (← field v "pattern")) (← decodeExpr (← field v "value"))
    | _ => throw s!"unknown statement {k}"

  partial def decodeBlock (j : Json) : D Block := do
    return .mk (← listOf decodeStmt (← field j "stmts")) (← decodeExpr (← field j "tail"))

  partial def decodeArg (j : Json) : D Arg := do
    return .mk (← optOf str (← field j "name")) (← decodeExpr (← field j "value"))

  partial def decodeParam (j : Json) : D Param := do
    return .mk (← str (← field j "name")) (← decodeTypeExpr (← field j "ty"))

  partial def decodeExpr (j : Json) : D Expr := do
    let (k, v) ← variant j
    match k with
    | "Bool" => return .bool (← bool v)
    | "Int" => return .int (← int v)
    | "BitVec" => return .bitvec (← str v)
    | "Path" => return .path (← strs v)
    | "SelfValue" => pure .selfValue
    | "Hole" => pure .hole
    | "Tuple" => return .tuple (← listOf decodeExpr v)
    | "Set" => return .set (← listOf decodeExpr v)
    | "SetOf" =>
      return .setOf (← decodeExpr (← field v "value")) (← listOf decodeBinder (← field v "binders"))
        (← optOf decodeExpr (← field v "filter"))
    | "Map" => do
      let entries ← listOf (fun p => do
        let xs ← arr p
        return (← decodeExpr (← at_ xs 0), ← decodeExpr (← at_ xs 1))) v
      return .map entries
    | "MapOf" =>
      return .mapOf (← decodeExpr (← field v "key")) (← decodeExpr (← field v "value"))
        (← listOf decodeBinder (← field v "binders"))
    | "Seq" => return .seq (← listOf decodeExpr v)
    | "SeqOf" =>
      return .seqOf (← decodeExpr (← field v "value")) (← listOf decodeBinder (← field v "binders"))
        (← optOf decodeExpr (← field v "filter"))
    | "Struct" => do
      let fields ← listOf (fun f => do
        let xs ← arr f
        return (← str (← at_ xs 0), ← optOf decodeExpr (← at_ xs 1))) (← field v "fields")
      return .struct (← strs (← field v "path")) fields (← optOf decodeExpr (← field v "base"))
    | "Call" =>
      return .call (← decodeExpr (← field v "callee")) (← listOf decodeArg (← field v "args"))
    | "Method" =>
      return .method (← decodeExpr (← field v "receiver")) (← str (← field v "method"))
        (← listOf decodeArg (← field v "args"))
    | "Field" => return .field (← decodeExpr (← field v "base")) (← str (← field v "field"))
    | "Component" => return .component (← decodeExpr (← field v "base")) (← nat (← field v "index"))
    | "Index" => return .index (← decodeExpr (← field v "base")) (← decodeExpr (← field v "index"))
    | "Unary" => return .unary (← decodeUnaryOp (← field v "op")) (← decodeExpr (← field v "operand"))
    | "Binary" =>
      return .binary (← decodeBinaryOp (← field v "op")) (← decodeExpr (← field v "lhs"))
        (← decodeExpr (← field v "rhs"))
    | "Range" =>
      return .range (← decodeExpr (← field v "lo")) (← decodeExpr (← field v "hi"))
        (← bool (← field v "inclusive"))
    | "If" =>
      return .if_ (← decodeExpr (← field v "cond")) (← decodeBlock (← field v "then"))
        (← optOf decodeExpr (← field v "otherwise"))
    | "Match" => do
      let arms ← listOf (fun a => do
        return Arm.mk (← decodePattern (← field a "pattern")) (← decodeExpr (← field a "body")))
        (← field v "arms")
      return .match_ (← decodeExpr (← field v "scrutinee")) arms
    | "Block" => return .block (← decodeBlock v)
    | "Within" => return .within (← nat (← field v "changes")) (← decodeBlock (← field v "body"))
    | "Quant" =>
      return .quant (← decodeQuant (← field v "quant")) (← listOf decodeBinder (← field v "binders"))
        (← decodeBlock (← field v "body"))
    | "Any" => do
      let (bk, bv) ← variant (← field v "body")
      let body ← match bk with
        | "Arms" => AnyBody.arms <$> listOf decodeExpr bv
        | "Block" => AnyBody.block <$> decodeBlock bv
        | _ => throw s!"unknown any body {bk}"
      return .any (← listOf decodeBinder (← field v "binders")) body
    | "Random" =>
      return .random (← str (← field v "name")) (← decodeExpr (← field v "set"))
        (← decodeBlock (← field v "outcome"))
    | "Closure" =>
      return .closure (← listOf decodeParam (← field v "params")) (← decodeExpr (← field v "body"))
    | _ => throw s!"unknown expression {k}"
end

def decodeFieldDecl (j : Json) : D FieldDecl :=
  return { name := ← str (← field j "name"), ty := ← decodeTypeExpr (← field j "ty") }

def decodeFnItem (j : Json) : D FnItem := do
  let kind ← match ← str (← field j "kind") with
    | "Fn" => pure FnKind.fn
    | "Action" => pure FnKind.action
    | s => throw s!"unknown function kind {s}"
  return { kind, name := ← str (← field j "name"), selfParam := ← bool (← field j "self_param"),
           params := ← listOf decodeParam (← field j "params"),
           ret := ← decodeTypeExpr (← field j "ret"), body := ← decodeBlock (← field j "body") }

def decodeModelEntry (j : Json) : D ModelEntry := do
  let (k, v) ← variant j
  match k with
  | "Atoms" => return .atoms (← str (← field v "ty")) (← strs (← field v "atoms"))
  | "Const" => return .const (← str (← field v "name")) (← decodeExpr (← field v "value"))
  | "Set" => return .set (← str (← field v "key")) (← decodeExpr (← field v "value"))
  | "Spec" => return .spec (← strs v)
  | "Refines" =>
    return .refines (← listOf (fun r => do
      return { spec := ← strs (← field r "spec"), map := ← strs (← field r "map") }) v)
  | "Handler" => return .handler (← str (← field v "iface")) (← str (← field v "handler"))
  | _ => throw s!"unknown model entry {k}"

def decodeTypeDef (j : Json) : D TypeDef := do
  let (k, v) ← variant j
  match k with
  | "Atoms" => pure .atoms
  | "Alias" => return .alias (← decodeTypeExpr v)
  | "Variant" =>
    return .variant (← listOf (fun c => do
      let (pk, pv) ← variant (← field c "payload")
      let payload ← match pk with
        | "None" => pure Payload.none
        | "Positional" => Payload.positional <$> listOf decodeTypeExpr pv
        | "Named" => Payload.named <$> listOf decodeFieldDecl pv
        | _ => throw s!"unknown payload {pk}"
      return { name := ← str (← field c "name"), payload }) v)
  | _ => throw s!"unknown type definition {k}"

def decodeGiven (j : Json) : D Given := do
  let (k, v) ← variant j
  match k with
  | "Type" => return .type (← str (← field v "name")) (← decodeTypeExpr (← field v "ty"))
  | "Const" => return .const (← str (← field v "name")) (← decodeExpr (← field v "value"))
  | _ => throw s!"unknown given {k}"

def decodeItem (j : Json) : D Item := do
  let (k, v) ← variant j
  match k with
  | "Use" =>
    return .use (← strs (← field v "module")) (← optOf str (← field v "alias"))
      (← listOf decodeGiven (← field v "givens"))
  | "Const" =>
    return .const (← str (← field v "name")) (← decodeTypeExpr (← field v "ty"))
      (← optOf decodeExpr (← field v "value"))
  | "Type" => return .type (← str (← field v "name")) (← decodeTypeDef (← field v "def"))
  | "Struct" =>
    return .struct (← str (← field v "name")) (← listOf decodeFieldDecl (← field v "fields"))
      (← listOf decodeFnItem (← field v "derived"))
  | "Impl" => return .impl (← str (← field v "ty")) (← listOf decodeFnItem (← field v "items"))
  | "Fn" => return .fn (← decodeFnItem v)
  | "Spec" => return .spec (← str (← field v "name")) (← listOf decodeModelEntry (← field v "entries"))
  | "Model" =>
    return .model (← str (← field v "name")) (← optOf str (← field v "base"))
      (← listOf decodeModelEntry (← field v "entries"))
  | "Interface" =>
    return .interface (← str (← field v "name")) (← listOf (fun o => do
      return { name := ← str (← field o "name"), selfParam := ← bool (← field o "self_param"),
               params := ← listOf decodeParam (← field o "params"),
               ret := ← decodeTypeExpr (← field o "ret") }) (← field v "ops"))
  | _ => throw s!"unknown item {k}"

/-- The file `ast_dump` wrote: `{"spec": path, "items": [..]}`. -/
def decodeFile (j : Json) : D File :=
  return { items := ← listOf decodeItem (← field j "items") }

end Pipeline.Surface
