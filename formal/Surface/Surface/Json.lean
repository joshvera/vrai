import Lean.Data.Json
import Surface.Syntax

/-!
# Reading and writing the surface syntax as JSON

`ast_dump` (`spock/crates/spock_types/examples/ast_dump.rs`) writes the parser's tree with
serde: enums are tagged externally (a unit variant is a string, any other a one-key object whose
payload is the value of a newtype variant, an array for a tuple variant, an object for a struct
variant), `Option` is `null` or the value, tuples are arrays. Lean's derived `FromJson` uses
another shape, so the codec is written by hand, as `SpockIR.Json` is. `encode` writes exactly
what serde writes; `surface roundtrip` checks `encode ∘ decode = id` on every corpus file.
-/

namespace Surface

open Lean (Json JsonNumber)

abbrev D := Except String

def variant (j : Json) : D (String × Json) :=
  match j with
  | .str s => pure (s, Json.null)
  | _ => do
    let o ← j.getObj?
    match o.toList with
    | [(k, v)] => pure (k, v)
    | _ => throw s!"expected a one-key object, got {j.compress.take 200}"

def fld (j : Json) (k : String) : D Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"missing field {k} in {j.compress.take 200}"

def arr (j : Json) : D (List Json) := do return (← j.getArr?).toList
def str (j : Json) : D String := j.getStr?
def nat (j : Json) : D Nat := j.getNat?
def int (j : Json) : D Int := j.getInt?
def bool (j : Json) : D Bool := j.getBool?
def opt {α} (f : Json → D α) : Json → D (Option α)
  | .null => pure none
  | j => some <$> f j
def list {α} (f : Json → D α) (j : Json) : D (List α) := do (← arr j).mapM f
/-- A list field that the dump leaves out when empty (`skip_serializing_if = "Vec::is_empty"`). -/
def listD {α} (f : Json → D α) (j : Json) (k : String) : D (List α) :=
  match j.getObjVal? k with
  | .ok v => list f v
  | .error _ => pure []
def pair {α β} (f : Json → D α) (g : Json → D β) (j : Json) : D (α × β) := do
  match ← arr j with
  | [a, b] => return (← f a, ← g b)
  | _ => throw "expected a pair"
def at_ (xs : List Json) (i : Nat) : D Json :=
  match xs[i]? with
  | some x => pure x
  | none => throw s!"missing element {i}"

/-! ## Decoding -/

def decodeSpan (j : Json) : D Span := return ⟨← nat (← fld j "lo"), ← nat (← fld j "hi")⟩
def decodeIdent (j : Json) : D Ident :=
  return ⟨← str (← fld j "text"), ← decodeSpan (← fld j "span")⟩
def decodePath (j : Json) : D Path :=
  return ⟨← list decodeIdent (← fld j "segments"), ← decodeSpan (← fld j "span")⟩

def decodeUnary (j : Json) : D UnaryOp := do
  match ← str j with
  | "Not" => pure .not | "Neg" => pure .neg
  | k => throw s!"unknown UnaryOp {k}"

def binaryOps : List (String × BinaryOp) :=
  [("Implies", .implies), ("Or", .or), ("And", .and), ("Eq", .eq), ("Ne", .ne), ("Lt", .lt), ("Le", .le), ("Gt", .gt), ("Ge", .ge), ("In", .in_), ("Union", .union), ("Intersect", .intersect), ("Xor", .xor), ("Shl", .shl), ("Shr", .shr), ("Add", .add), ("Sub", .sub), ("Concat", .concat), ("Mul", .mul), ("Div", .div), ("Rem", .rem)]

def decodeBinary (j : Json) : D BinaryOp := do
  let k ← str j
  match binaryOps.lookup k with
  | some op => pure op
  | none => throw s!"unknown BinaryOp {k}"

def quants : List (String × Quant) :=
  [("All", .all), ("Exists", .exists_), ("Choose", .choose), ("Sum", .sum)]

def decodeQuant (j : Json) : D Quant := do
  let k ← str j
  match quants.lookup k with
  | some q => pure q
  | none => throw s!"unknown Quant {k}"

mutual
  partial def decodeTypeExprKind (k : String) (v : Json) : D TypeExprKind :=
    match k with
      | "Path" => do
        let xs ← arr v
        pure (.path (← decodePath (← at_ xs 0)) (← list decodeTypeExpr (← at_ xs 1)))
      | "AnyTrait" => do
        let xs ← arr v
        pure (.anyTrait (← decodePath (← at_ xs 0)) (← list decodeTypeExpr (← at_ xs 1)))
      | "Fn" => return .fnType (← list decodeTypeExpr (← fld v "params")) (← decodeTypeExpr (← fld v "ret"))
      | "Tuple" => return .tuple (← list decodeTypeExpr v)
      | "Range" => return .range (← decodeExpr (← fld v "lo")) (← decodeExpr (← fld v "hi")) (← bool (← fld v "inclusive"))
      | _ => throw s!"unknown TypeExprKind {k}"

  partial def decodeTypeExpr (j : Json) : D TypeExpr := do
    let (k, v) ← variant (← fld j "kind")
    let span ← decodeSpan (← fld j "span")
    return .mk (← decodeTypeExprKind k v) span


  partial def decodeBinder (j : Json) : D Binder := do
    let (k, v) ← variant (← fld j "domain")
    let dom ← match k with
      | "In" => Domain.in_ <$> decodeExpr v
      | "Type" => Domain.type <$> decodeTypeExpr v
      | _ => throw s!"unknown Domain {k}"
    return .mk (← decodePattern (← fld j "pattern")) dom (← decodeSpan (← fld j "span"))

  partial def decodeArg (j : Json) : D Arg :=
    return .mk (← opt decodeIdent (← fld j "name")) (← decodeExpr (← fld j "value"))

  partial def decodeParam (j : Json) : D Param :=
    return .mk (← decodeIdent (← fld j "name")) (← decodeTypeExpr (← fld j "ty")) (← decodeSpan (← fld j "span"))

  partial def decodeArm (j : Json) : D (Arm × Option Expr) := do
    let arm := Arm.mk (← decodePattern (← fld j "pattern")) (← decodeExpr (← fld j "body"))
      (← decodeSpan (← fld j "span"))
    -- Old graphs predate the guard field. A malformed present guard must fail decoding.
    let guardExpr ← opt decodeExpr ((j.getObjVal? "guard").toOption.getD .null)
    return (arm, guardExpr)

  partial def decodeClosureParam (j : Json) : D ClosureParam := do
    let pat ← decodePattern (← fld j "pattern")
    let ty ← opt decodeTypeExpr (← fld j "ty")
    if let .ok nameJson := j.getObjVal? "name" then
      let .mk (.path ⟨[n], _⟩) _ := pat | throw "closure name without a simple pattern"
      unless ty.isSome && (← decodeIdent nameJson) == n do throw "inconsistent closure parameter name"
    return .mk pat ty (← decodeSpan (← fld j "span"))

  partial def decodeStmt (j : Json) : D Stmt := do
    let (k, v) ← variant j
    let span ← decodeSpan (← fld v "span")
    match k with
    | "Let" => return .let_ (← decodePattern (← fld v "pattern")) (← opt decodeTypeExpr (← fld v "ty")) (← decodeExpr (← fld v "value")) span
    | "Require" => return .require (← decodeExpr (← fld v "cond")) span
    | "RequireLet" => return .requireLet (← decodePattern (← fld v "pattern")) (← decodeExpr (← fld v "value")) span
    | _ => throw s!"unknown Stmt {k}"

  partial def decodeBlock (j : Json) : D Block :=
    return .mk (← list decodeStmt (← fld j "stmts")) (← decodeExpr (← fld j "tail")) (← decodeSpan (← fld j "span"))

  partial def decodePatternKind (k : String) (v : Json) : D PatternKind :=
    match k with
      | "Wild" => pure .wild
      | "Path" => PatternKind.path <$> decodePath v
      | "Int" => PatternKind.int <$> int v
      | "BitVec" => PatternKind.bitVec <$> str v
      | "Bool" => PatternKind.bool <$> bool v
      | "Positional" => do
        let xs ← arr v
        pure (.positional (← decodePath (← at_ xs 0)) (← list decodePattern (← at_ xs 1)))
      | "Named" => return .named (← decodePath (← fld v "path")) (← list (pair decodeIdent (opt decodePattern)) (← fld v "fields")) (← bool (← fld v "rest"))
      | "Tuple" => PatternKind.tuple <$> list decodePattern v
      | "Or" => PatternKind.or <$> list decodePattern v
      | _ => throw s!"unknown PatternKind {k}"

  partial def decodePattern (j : Json) : D Pattern := do
    let (k, v) ← variant (← fld j "kind")
    let span ← decodeSpan (← fld j "span")
    return .mk (← decodePatternKind k v) span


  partial def decodeExprKind (k : String) (v : Json) : D ExprKind := do
    let e := decodeExpr
    let binders := fun (x : Json) => do list decodeBinder (← fld x "binders")
    match k with
      | "Bool" => ExprKind.bool <$> bool v
      | "Int" => ExprKind.int <$> int v
      | "Float" => ExprKind.floatLit <$> str v
      | "Char" =>
        let [c] := (← str v).toList | throw "expected one character"
        return .charLit c
      | "Str" => ExprKind.strLit <$> str v
      | "BitVec" => ExprKind.bitVec <$> str v
      | "Path" => ExprKind.path <$> decodePath v
      | "GenericPath" => return .genericPath (← decodePath (← fld v "path")) (← list decodeTypeExpr (← fld v "type_args")) (← opt decodeIdent (← fld v "member"))
      | "SelfValue" => pure .selfValue
      | "Hole" => pure .hole
      | "Tuple" => ExprKind.tuple <$> list e v
      | "Set" => ExprKind.set <$> list e v
      | "SetOf" => return .setOf (← e (← fld v "value")) (← binders v) (← opt e (← fld v "filter"))
      | "Map" => ExprKind.map <$> list (pair e e) v
      | "MapOf" => return .mapOf (← e (← fld v "key")) (← e (← fld v "value")) (← binders v)
      | "Seq" => ExprKind.seq <$> list e v
      | "SeqOf" => return .seqOf (← e (← fld v "value")) (← binders v) (← opt e (← fld v "filter"))
      | "Struct" => return .struct (← decodePath (← fld v "path")) (← list decodeTypeExpr (← fld v "type_args")) (← list (pair decodeIdent (opt e)) (← fld v "fields")) (← opt e (← fld v "base"))
      | "Call" => return .call (← e (← fld v "callee")) (← list decodeArg (← fld v "args"))
      | "Method" => return .method (← e (← fld v "receiver")) (← decodeIdent (← fld v "method")) (← list decodeArg (← fld v "args"))
      | "Field" => return .field (← e (← fld v "base")) (← decodeIdent (← fld v "field"))
      | "Component" => return .component (← e (← fld v "base")) (← nat (← fld v "index")) (← decodeSpan (← fld v "index_span"))
      | "Index" => return .index (← e (← fld v "base")) (← e (← fld v "index"))
      | "Unary" => return .unary (← decodeUnary (← fld v "op")) (← e (← fld v "operand"))
      | "Binary" => return .binary (← decodeBinary (← fld v "op")) (← e (← fld v "lhs")) (← e (← fld v "rhs"))
      | "Range" => return .range (← e (← fld v "lo")) (← e (← fld v "hi")) (← bool (← fld v "inclusive"))
      | "If" => return .if_ (← e (← fld v "cond")) (← decodeBlock (← fld v "then")) (← opt e (← fld v "otherwise"))
      | "Try" => return .try_ (← e v)
      | "Match" => do
        let scrutinee ← e (← fld v "scrutinee")
        let arms ← list decodeArm (← fld v "arms")
        if arms.any (fun a => a.2.isSome) then return .guardedMatch scrutinee arms
        return .match_ scrutinee (arms.map Prod.fst)
      | "Block" => ExprKind.block <$> decodeBlock v
      | "Within" => return .within (← nat (← fld v "changes")) (← decodeBlock (← fld v "body"))
      | "Quant" => return .quant (← decodeQuant (← fld v "quant")) (← binders v) (← decodeBlock (← fld v "body"))
      | "Any" => do
        let (bk, bv) ← variant (← fld v "body")
        let body ← match bk with
          | "Arms" => AnyBody.arms <$> list e bv
          | "Block" => AnyBody.block <$> decodeBlock bv
          | _ => throw s!"unknown AnyBody {bk}"
        return .any (← binders v) body
      | "Random" => return .random (← decodeIdent (← fld v "name")) (← e (← fld v "set")) (← decodeBlock (← fld v "outcome"))
      | "Closure" => do
        let body ← e (← fld v "body")
        let args ← fld v "params"
        match v.getObjVal? "style" with
        | .error _ =>
          -- The pre-0.18 shape has neither patterns nor a result annotation.
          if (v.getObjVal? "ret").isOk || (← arr args).any (fun p => (p.getObjVal? "pattern").isOk) then
            throw "missing closure style"
          return .closure (← list decodeParam args) body
        | .ok style =>
          let style ← match ← str style with
            | "Fn" => pure ClosureStyle.fn
            | "Pipe" => pure ClosureStyle.pipe
            | other => throw s!"unknown closure style {other}"
          let ps ← list decodeClosureParam args
          let ret ← opt decodeTypeExpr (← fld v "ret")
          if style == .fn && ret.isNone then
            let plain : Option (List Param) := ps.mapM fun
              | .mk (.mk (.path ⟨[n], pathSpan⟩) patSpan) (some t) sp =>
                if pathSpan == n.span && patSpan == n.span then some (Param.mk n t sp) else none
              | _ => none
            if let some params := plain then return .closure params body
          return .lambda style ps ret body
      | _ => throw s!"unknown ExprKind {k}"

  partial def decodeExpr (j : Json) : D Expr := do
    let (k, v) ← variant (← fld j "kind")
    let span ← decodeSpan (← fld j "span")
    return .mk (← decodeExprKind k v) span

end

def decodeFieldDecl (j : Json) : D FieldDecl :=
  return ⟨← decodeIdent (← fld j "name"), ← decodeTypeExpr (← fld j "ty"), ← decodeSpan (← fld j "span")⟩

def decodeFnKind (j : Json) : D FnKind := do
  match ← str j with
  | "Fn" => pure .fn | "Action" => pure .action
  | k => throw s!"unknown FnKind {k}"

def decodeSelfParam (j : Json) : D SelfParam := do
  let mode ← match ← str (← fld j "mode") with
    | "Move" => pure SelfMode.move | "Borrow" => pure .borrow
    | k => throw s!"unknown SelfMode {k}"
  return { mode, span := ← decodeSpan (← fld j "span") }

def decodeFnItem (j : Json) : D FnItem :=
  return { typeParams := ← listD decodeIdent j "type_params",
           isSpec := ← bool (← fld j "is_spec"), kind := ← decodeFnKind (← fld j "kind"), name := ← decodeIdent (← fld j "name"), selfParam := ← opt decodeSelfParam (← fld j "self_param"), params := ← list decodeParam (← fld j "params"), ret := ← decodeTypeExpr (← fld j "ret"), body := ← decodeBlock (← fld j "body"), span := ← decodeSpan (← fld j "span") }

def decodeModelEntry (j : Json) : D ModelEntry := do
  let (k, v) ← variant j
  let span ← decodeSpan (← fld v "span")
  match k with
  | "Atoms" => return .atoms (← decodeIdent (← fld v "ty")) (← list decodeIdent (← fld v "atoms")) span
  | "Const" => return .const (← decodeIdent (← fld v "name")) (← decodeExpr (← fld v "value")) span
  | "Set" => return .set (← decodeIdent (← fld v "key")) (← decodeExpr (← fld v "value")) span
  | "Spec" => return .spec (← decodePath (← fld v "spec")) span
  | "Refines" =>
    let r := fun x => return ({ spec := ← decodePath (← fld x "spec"), map := ← decodePath (← fld x "map"), span := ← decodeSpan (← fld x "span") } : Refinement)
    return .refines (← list r (← fld v "refinements")) span
  | "Type" => return .type (← decodePath (← fld v "ty")) (← list decodeTypeExpr (← fld v "ty_args")) (← decodeTypeExpr (← fld v "target")) span
  | _ => throw s!"unknown ModelEntry {k}"

partial def decodeTestValue (j : Json) : D TestValue := do
  let (k, v) ← variant j
  match k with
  | "Str" => do
    let (x, sp) ← pair str decodeSpan v
    return .str x sp
  | "Int" => do
    let (x, sp) ← pair int decodeSpan v
    return .int x sp
  | "Bool" => do
    let (x, sp) ← pair bool decodeSpan v
    return .bool x sp
  | "Path" => return .path (← decodePath v)
  | "Call" =>
    let callee ← decodeIdent (← fld v "callee")
    let arg ← decodePath (← fld v "arg")
    return .call callee arg (← decodeSpan (← fld v "span"))
  | "Map" =>
    let entries ← list (pair decodeIdent decodeTestValue) (← fld v "entries")
    return .map entries (← decodeSpan (← fld v "span"))
  | "List" =>
    let items ← list decodeTestValue (← fld v "items")
    return .list items (← decodeSpan (← fld v "span"))
  | _ => throw s!"unknown TestValue {k}"

def decodeTestEntry (j : Json) : D TestEntry :=
  return ⟨← decodeIdent (← fld j "key"), ← decodeTestValue (← fld j "value"),
    ← decodeSpan (← fld j "span")⟩

def decodeItem (j : Json) : D Item := do
  let (k, v) ← variant j
  let span ← decodeSpan (← fld v "span")
  match k with
  | "Use" =>
    let m ← fld v "module"
    let module : ModulePath := { dirs := ← list decodeIdent (← fld m "dirs"), file := ← decodeIdent (← fld m "file"), span := ← decodeSpan (← fld m "span") }
    let given := fun g => do
      let (gk, gv) ← variant g
      let gs ← decodeSpan (← fld gv "span")
      match gk with
      | "Type" => return Given.type (← decodeIdent (← fld gv "name")) (← decodeTypeExpr (← fld gv "ty")) gs
      | "Const" => return Given.const (← decodeIdent (← fld gv "name")) (← decodeExpr (← fld gv "value")) gs
      | _ => throw s!"unknown Given {gk}"
    let sel := fun x => return ({ name := ← decodeIdent (← fld x "name"), alias := ← opt decodeIdent (← fld x "alias"), span := ← decodeSpan (← fld x "span") } : UseSelect)
    let (ik, iv) ← variant (← fld v "imports")
    let imports ← match ik with
      | "Path" => pure UseImports.path
      | "Glob" => pure UseImports.glob
      | "List" => UseImports.list <$> list sel iv
      | _ => throw s!"unknown UseImports {ik}"
    return .use { module, alias := ← opt decodeIdent (← fld v "alias"), imports, givens := ← list given (← fld v "givens"), span }
  | "Const" => return .const { name := ← decodeIdent (← fld v "name"), ty := ← decodeTypeExpr (← fld v "ty"), value := ← opt decodeExpr (← fld v "value"), span }
  | "Type" =>
    let (dk, dv) ← variant (← fld v "def")
    let ctor := fun c => do
      let (pk, pv) ← variant (← fld c "payload")
      let payload ← match pk with
        | "None" => pure Payload.none
        | "Positional" => Payload.positional <$> list decodeTypeExpr pv
        | "Named" => Payload.named <$> list decodeFieldDecl pv
        | _ => throw s!"unknown Payload {pk}"
      return ({ name := ← decodeIdent (← fld c "name"), payload, span := ← decodeSpan (← fld c "span") } : CtorDecl)
    let def_ ← match dk with
      | "Atoms" => pure TypeDef.atoms
      | "Variant" => TypeDef.variant <$> list ctor dv
      | "Alias" => TypeDef.alias <$> decodeTypeExpr dv
      | _ => throw s!"unknown TypeDef {dk}"
    return .type { name := ← decodeIdent (← fld v "name"), typeParams := ← list decodeIdent (← fld v "type_params"), def_, span }
  | "Struct" => return .struct { name := ← decodeIdent (← fld v "name"), typeParams := ← list decodeIdent (← fld v "type_params"), fields := ← list decodeFieldDecl (← fld v "fields"), derived := ← list decodeFnItem (← fld v "derived"), span }
  | "Trait" =>
    let m := fun x => return ({ isSpec := ← bool (← fld x "is_spec"), kind := ← decodeFnKind (← fld x "kind"), name := ← decodeIdent (← fld x "name"), selfParam := ← opt decodeSelfParam (← fld x "self_param"), params := ← list decodeParam (← fld x "params"), ret := ← decodeTypeExpr (← fld x "ret"), span := ← decodeSpan (← fld x "span") } : TraitMethod)
    let keyword ← match v.getObjVal? "keyword" with
      | .ok (.str "effect") => pure TraitKeyword.effect
      | .ok j => throw s!"unknown TraitKeyword {j}"
      | .error _ => pure .trait
    return .trait { keyword, name := ← decodeIdent (← fld v "name"), typeParams := ← list decodeIdent (← fld v "type_params"), items := ← list m (← fld v "items"), laws := ← listD decodeFnItem v "laws", span }
  | "Impl" =>
    let b := fun x => return ({ param := ← decodeIdent (← fld x "param"), traits := ← list decodePath (← fld x "traits") } : Bound)
    return .impl { typeParams := ← list decodeIdent (← fld v "type_params"), bounds := ← listD b v "bounds", traitPath := ← opt decodePath (← fld v "trait_path"), traitArgs := ← list decodeTypeExpr (← fld v "trait_args"), ty := ← decodeIdent (← fld v "ty"), tyArgs := ← list decodeTypeExpr (← fld v "ty_args"), items := ← list decodeFnItem (← fld v "items"), span }
  | "Fn" => Item.fn <$> decodeFnItem v
  | "Test" =>
    let name ← decodeIdent (← fld v "name")
    let base ← opt decodeIdent (← fld v "base")
    let entries ← list decodeTestEntry (← fld v "entries")
    return .test { name, base, entries, span }
  | "Spec" => return .spec { name := ← decodeIdent (← fld v "name"), entries := ← list decodeModelEntry (← fld v "entries"), span }
  | "Model" => return .model { name := ← decodeIdent (← fld v "name"), base := ← opt decodeIdent (← fld v "base"), entries := ← list decodeModelEntry (← fld v "entries"), span }
  | "Interface" =>
    let op := fun o => return ({ name := ← decodeIdent (← fld o "name"), kind := ← decodeFnKind (← fld o "kind"), selfParam := ← opt decodeSpan (← fld o "self_param"), read := ← bool (← fld o "read"), spec := ← bool (← fld o "spec"), params := ← list decodeParam (← fld o "params"), ret := ← decodeTypeExpr (← fld o "ret"), span := ← decodeSpan (← fld o "span") } : OpDecl)
    return .interface { name := ← decodeIdent (← fld v "name"), ops := ← list op (← fld v "ops"), span }
  | _ => throw s!"unknown Item {k}"

def decodeFile (j : Json) : D File := return ⟨← list decodeItem (← fld j "items")⟩

def decodeGraph (j : Json) : D Graph := do
  let sf := fun f => return ({ path := ← str (← fld f "path"), module := ← opt str (← fld f "module"),
                               ast := ← decodeFile (← fld f "ast") } : SourceFile)
  return { entry := ← str (← fld j "entry"), root := ← str (← fld j "root"),
           models := ← list str (← fld j "models"),
           lowered := ← ((← (← fld j "lowered").getObj?).toList).mapM
             (fun (k, v) => return (k, ← opt str v)),
           files := ← list sf (← fld j "files") }

/-! ## Encoding, exactly as serde writes it -/

def obj (kvs : List (String × Json)) : Json := Json.mkObj kvs
def tag (k : String) (v : Json) : Json := obj [(k, v)]
def jnat (n : Nat) : Json := .num (JsonNumber.fromNat n)
def jint (n : Int) : Json := .num (JsonNumber.fromInt n)
def jopt {α} (f : α → Json) : Option α → Json
  | none => .null
  | some a => f a
/-- `[(k, v)]` unless `xs` is empty: a field the dump leaves out when empty. -/
def nonEmpty {α} (k : String) (v : Json) (xs : List α) : List (String × Json) :=
  if xs.isEmpty then [] else [(k, v)]
def jlist {α} (f : α → Json) (xs : List α) : Json := .arr (xs.map f).toArray

def encSpan (s : Span) : Json := obj [("lo", jnat s.lo), ("hi", jnat s.hi)]
def encIdent (i : Ident) : Json := obj [("text", .str i.text), ("span", encSpan i.span)]
def encPath (p : Path) : Json := obj [("segments", jlist encIdent p.segments), ("span", encSpan p.span)]
def encUnary : UnaryOp → Json | .not => "Not" | .neg => "Neg"
def encBinary (op : BinaryOp) : Json :=
  .str ((binaryOps.find? (·.2 == op)).map (·.1) |>.getD "?")
def encQuant (q : Quant) : Json := .str ((quants.find? (·.2 == q)).map (·.1) |>.getD "?")

mutual
  partial def encTypeExpr : TypeExpr → Json
    | .mk k s =>
      let kind := match k with
        | .path p args => tag "Path" (.arr #[encPath p, jlist encTypeExpr args])
        | .anyTrait p args => tag "AnyTrait" (.arr #[encPath p, jlist encTypeExpr args])
        | .fnType ps ret => tag "Fn" (obj [("params", jlist encTypeExpr ps), ("ret", encTypeExpr ret)])
        | .tuple xs => tag "Tuple" (jlist encTypeExpr xs)
        | .range lo hi inc => tag "Range" (obj [("lo", encExpr lo), ("hi", encExpr hi), ("inclusive", .bool inc)])
      obj [("kind", kind), ("span", encSpan s)]

  partial def encBinder : Binder → Json
    | .mk p d s =>
      let dom := match d with
        | .in_ e => tag "In" (encExpr e)
        | .type t => tag "Type" (encTypeExpr t)
      obj [("pattern", encPattern p), ("domain", dom), ("span", encSpan s)]

  partial def encArg : Arg → Json
    | .mk n v => obj [("name", jopt encIdent n), ("value", encExpr v)]

  partial def encParam : Param → Json
    | .mk n t s => obj [("name", encIdent n), ("ty", encTypeExpr t), ("span", encSpan s)]

  partial def encArm : Arm × Option Expr → Json
    | (.mk p b s, g) => obj [("pattern", encPattern p), ("guard", jopt encExpr g),
        ("body", encExpr b), ("span", encSpan s)]

  -- The graph exporter adds the compatibility name per parameter, even in a mixed list.
  partial def encClosureParam (noRet : Bool) : ClosureParam → Json
    | .mk p t s =>
      let extra := match p with
        | .mk (.path ⟨[n], _⟩) _ => if noRet && t.isSome then [("name", encIdent n)] else []
        | _ => []
      obj <| extra ++ [("pattern", encPattern p), ("ty", jopt encTypeExpr t), ("span", encSpan s)]

  partial def encNamedParam : Param → Json
    | .mk n t s =>
      let p := Pattern.mk (.path ⟨[n], n.span⟩) n.span
      encClosureParam true (.mk p (some t) s)

  partial def encStmt : Stmt → Json
    | .let_ p t v s => tag "Let" (obj [("pattern", encPattern p), ("ty", jopt encTypeExpr t),
        ("value", encExpr v), ("span", encSpan s)])
    | .require c s => tag "Require" (obj [("cond", encExpr c), ("span", encSpan s)])
    | .requireLet p v s => tag "RequireLet" (obj [("pattern", encPattern p), ("value", encExpr v),
        ("span", encSpan s)])

  partial def encBlock : Block → Json
    | .mk ss t s => obj [("stmts", jlist encStmt ss), ("tail", encExpr t), ("span", encSpan s)]

  partial def encPattern : Pattern → Json
    | .mk k s =>
      let kind := match k with
        | .wild => "Wild"
        | .path p => tag "Path" (encPath p)
        | .int n => tag "Int" (jint n)
        | .bitVec l => tag "BitVec" (.str l)
        | .bool b => tag "Bool" (.bool b)
        | .positional p xs => tag "Positional" (.arr #[encPath p, jlist encPattern xs])
        | .named p fs r => tag "Named" (obj [("path", encPath p),
            ("fields", jlist (fun (i, q) => .arr #[encIdent i, jopt encPattern q]) fs), ("rest", .bool r)])
        | .tuple xs => tag "Tuple" (jlist encPattern xs)
        | .or xs => tag "Or" (jlist encPattern xs)
      obj [("kind", kind), ("span", encSpan s)]

  partial def encExpr : Expr → Json
    | .mk k s =>
      let e := encExpr
      let bs := jlist encBinder
      let kind := match k with
        | .bool b => tag "Bool" (.bool b)
        | .int n => tag "Int" (jint n)
        | .floatLit raw => tag "Float" (.str raw)
        | .charLit c => tag "Char" (.str (String.singleton c))
        | .strLit x => tag "Str" (.str x)
        | .bitVec l => tag "BitVec" (.str l)
        | .path p => tag "Path" (encPath p)
        | .genericPath p ts m => tag "GenericPath" (obj [("path", encPath p), ("type_args", jlist encTypeExpr ts), ("member", jopt encIdent m)])
        | .selfValue => "SelfValue"
        | .hole => "Hole"
        | .tuple xs => tag "Tuple" (jlist e xs)
        | .set xs => tag "Set" (jlist e xs)
        | .setOf v b f => tag "SetOf" (obj [("value", e v), ("binders", bs b), ("filter", jopt e f)])
        | .map xs => tag "Map" (jlist (fun (a, b) => .arr #[e a, e b]) xs)
        | .mapOf k v b => tag "MapOf" (obj [("key", e k), ("value", e v), ("binders", bs b)])
        | .seq xs => tag "Seq" (jlist e xs)
        | .seqOf v b f => tag "SeqOf" (obj [("value", e v), ("binders", bs b), ("filter", jopt e f)])
        | .struct p ts fs b => tag "Struct" (obj [("path", encPath p), ("type_args", jlist encTypeExpr ts),
            ("fields", jlist (fun (i, x) => .arr #[encIdent i, jopt e x]) fs), ("base", jopt e b)])
        | .call c a => tag "Call" (obj [("callee", e c), ("args", jlist encArg a)])
        | .method r m a => tag "Method" (obj [("receiver", e r), ("method", encIdent m), ("args", jlist encArg a)])
        | .field b f => tag "Field" (obj [("base", e b), ("field", encIdent f)])
        | .component b i is => tag "Component" (obj [("base", e b), ("index", jnat i), ("index_span", encSpan is)])
        | .index b i => tag "Index" (obj [("base", e b), ("index", e i)])
        | .unary op x => tag "Unary" (obj [("op", encUnary op), ("operand", e x)])
        | .binary op a b => tag "Binary" (obj [("op", encBinary op), ("lhs", e a), ("rhs", e b)])
        | .range lo hi inc => tag "Range" (obj [("lo", e lo), ("hi", e hi), ("inclusive", .bool inc)])
        | .if_ c t o => tag "If" (obj [("cond", e c), ("then", encBlock t), ("otherwise", jopt e o)])
        | .try_ x => tag "Try" (e x)
        | .match_ x arms => tag "Match" (obj [("scrutinee", e x),
            ("arms", jlist (fun a => encArm (a, none)) arms)])
        | .guardedMatch x arms => tag "Match" (obj [("scrutinee", e x), ("arms", jlist encArm arms)])
        | .block b => tag "Block" (encBlock b)
        | .within n b => tag "Within" (obj [("changes", jnat n), ("body", encBlock b)])
        | .quant q b body => tag "Quant" (obj [("quant", encQuant q), ("binders", bs b), ("body", encBlock body)])
        | .any b body =>
          let bj := match body with
            | .arms xs => tag "Arms" (jlist e xs)
            | .block bl => tag "Block" (encBlock bl)
          tag "Any" (obj [("binders", bs b), ("body", bj)])
        | .random n x o => tag "Random" (obj [("name", encIdent n), ("set", e x), ("outcome", encBlock o)])
        | .closure ps b => tag "Closure" (obj [("style", .str "Fn"),
            ("params", jlist encNamedParam ps), ("ret", .null), ("body", e b)])
        | .lambda style ps ret b => tag "Closure" (obj [
            ("style", .str (if style == .fn then "Fn" else "Pipe")),
            ("params", jlist (encClosureParam ret.isNone) ps), ("ret", jopt encTypeExpr ret), ("body", e b)])
      obj [("kind", kind), ("span", encSpan s)]
end

def encFieldDecl (f : FieldDecl) : Json :=
  obj [("name", encIdent f.name), ("ty", encTypeExpr f.ty), ("span", encSpan f.span)]

def encFnKind : FnKind → Json | .fn => "Fn" | .action => "Action"

def encSelfParam (p : SelfParam) : Json :=
  obj [("mode", match p.mode with | .move => "Move" | .borrow => "Borrow"), ("span", encSpan p.span)]

def encFnItem (f : FnItem) : Json :=
  obj [("type_params", jlist encIdent f.typeParams), ("is_spec", .bool f.isSpec), ("kind", encFnKind f.kind), ("name", encIdent f.name),
       ("self_param", jopt encSelfParam f.selfParam), ("params", jlist encParam f.params),
       ("ret", encTypeExpr f.ret), ("body", encBlock f.body), ("span", encSpan f.span)]

def encModelEntry : ModelEntry → Json
  | .atoms t a s => tag "Atoms" (obj [("ty", encIdent t), ("atoms", jlist encIdent a), ("span", encSpan s)])
  | .const n v s => tag "Const" (obj [("name", encIdent n), ("value", encExpr v), ("span", encSpan s)])
  | .set k v s => tag "Set" (obj [("key", encIdent k), ("value", encExpr v), ("span", encSpan s)])
  | .spec p s => tag "Spec" (obj [("spec", encPath p), ("span", encSpan s)])
  | .refines rs s => tag "Refines" (obj [("refinements", jlist (fun r =>
      obj [("spec", encPath r.spec), ("map", encPath r.map), ("span", encSpan r.span)]) rs), ("span", encSpan s)])
  | .type t args target s => tag "Type" (obj [("ty", encPath t), ("ty_args", jlist encTypeExpr args),
      ("target", encTypeExpr target), ("span", encSpan s)])

partial def encTestValue : TestValue → Json
  | .str x s => tag "Str" (.arr #[.str x, encSpan s])
  | .int x s => tag "Int" (.arr #[jint x, encSpan s])
  | .bool x s => tag "Bool" (.arr #[.bool x, encSpan s])
  | .path p => tag "Path" (encPath p)
  | .call n p s => tag "Call" (obj [("callee", encIdent n), ("arg", encPath p), ("span", encSpan s)])
  | .map es s => tag "Map" (obj [("entries", jlist (fun (n, x) => .arr #[encIdent n, encTestValue x]) es),
      ("span", encSpan s)])
  | .list xs s => tag "List" (obj [("items", jlist encTestValue xs), ("span", encSpan s)])

def encItem : Item → Json
  | .test t => tag "Test" (obj [("name", encIdent t.name), ("base", jopt encIdent t.base),
      ("entries", jlist (fun a => obj [("key", encIdent a.key), ("value", encTestValue a.value),
        ("span", encSpan a.span)]) t.entries), ("span", encSpan t.span)])
  | .use u => tag "Use" (obj [("module", obj [("dirs", jlist encIdent u.module.dirs),
        ("file", encIdent u.module.file), ("span", encSpan u.module.span)]),
      ("alias", jopt encIdent u.alias),
      ("imports", match u.imports with
        | .path => "Path"
        | .glob => "Glob"
        | .list xs => tag "List" (jlist (fun x => obj [("name", encIdent x.name), ("alias", jopt encIdent x.alias),
            ("span", encSpan x.span)]) xs)),
      ("givens", jlist (fun
        | .type n t s => tag "Type" (obj [("name", encIdent n), ("ty", encTypeExpr t), ("span", encSpan s)])
        | .const n v s => tag "Const" (obj [("name", encIdent n), ("value", encExpr v), ("span", encSpan s)])) u.givens),
      ("span", encSpan u.span)])
  | .const c => tag "Const" (obj [("name", encIdent c.name), ("ty", encTypeExpr c.ty),
      ("value", jopt encExpr c.value), ("span", encSpan c.span)])
  | .type t =>
    let def_ := match t.def_ with
      | .atoms => "Atoms"
      | .variant cs => tag "Variant" (jlist (fun c =>
          let p := match c.payload with
            | .none => "None"
            | .positional ts => tag "Positional" (jlist encTypeExpr ts)
            | .named fs => tag "Named" (jlist encFieldDecl fs)
          obj [("name", encIdent c.name), ("payload", p), ("span", encSpan c.span)]) cs)
      | .alias ty => tag "Alias" (encTypeExpr ty)
    tag "Type" (obj [("name", encIdent t.name), ("type_params", jlist encIdent t.typeParams), ("def", def_), ("span", encSpan t.span)])
  | .struct s => tag "Struct" (obj [("name", encIdent s.name), ("type_params", jlist encIdent s.typeParams), ("fields", jlist encFieldDecl s.fields),
      ("derived", jlist encFnItem s.derived), ("span", encSpan s.span)])
  | .trait t => tag "Trait" (obj <| (if t.keyword == .effect then [("keyword", Json.str "effect")] else []) ++ [("name", encIdent t.name), ("type_params", jlist encIdent t.typeParams),
      ("items", jlist (fun m => obj [("is_spec", .bool m.isSpec), ("kind", encFnKind m.kind), ("name", encIdent m.name),
        ("self_param", jopt encSelfParam m.selfParam), ("params", jlist encParam m.params), ("ret", encTypeExpr m.ret),
        ("span", encSpan m.span)]) t.items)] ++ nonEmpty "laws" (jlist encFnItem t.laws) t.laws ++ [("span", encSpan t.span)])
  | .impl i => tag "Impl" (obj <| [("type_params", jlist encIdent i.typeParams)] ++
      nonEmpty "bounds" (jlist (fun b => obj [("param", encIdent b.param), ("traits", jlist encPath b.traits)]) i.bounds) i.bounds ++
      [("trait_path", jopt encPath i.traitPath),
      ("trait_args", jlist encTypeExpr i.traitArgs), ("ty", encIdent i.ty), ("ty_args", jlist encTypeExpr i.tyArgs), ("items", jlist encFnItem i.items), ("span", encSpan i.span)])
  | .fn f => tag "Fn" (encFnItem f)
  | .spec s => tag "Spec" (obj [("name", encIdent s.name), ("entries", jlist encModelEntry s.entries),
      ("span", encSpan s.span)])
  | .model m => tag "Model" (obj [("name", encIdent m.name), ("base", jopt encIdent m.base),
      ("entries", jlist encModelEntry m.entries), ("span", encSpan m.span)])
  | .interface i => tag "Interface" (obj [("name", encIdent i.name), ("ops", jlist (fun o =>
      obj [("name", encIdent o.name), ("kind", encFnKind o.kind), ("self_param", jopt encSpan o.selfParam),
           ("read", .bool o.read), ("spec", .bool o.spec), ("params", jlist encParam o.params),
           ("ret", encTypeExpr o.ret), ("span", encSpan o.span)]) i.ops), ("span", encSpan i.span)])

def encFile (f : File) : Json := obj [("items", jlist encItem f.items)]

def encGraph (g : Graph) : Json :=
  obj [("entry", .str g.entry), ("root", .str g.root), ("models", jlist .str g.models),
       ("lowered", obj (g.lowered.map fun (m, v) => (m, jopt .str v))),
       ("files", jlist (fun f => obj [("path", .str f.path), ("module", jopt .str f.module),
         ("ast", encFile f.ast)]) g.files)]

end Surface
