import Lean.Elab.Term
import Surface.Syntax

/-! # Experimental #273, total reader for the scalar export format

The production JSON parser and recursive Surface codec are partial.
This small reader consumes the compact, ordered ASCII format of the two
scalar exports. It fails on unsupported forms, including extra fields.
It knows no witness names, spans, file paths or expected literal values.
It handles one module and one inventory entry, lists of up to eight
elements, words of up to 31 plain characters, nonnegative numbers of
up to nine digits and expression depth up to 16. These limits apply
only to this reader. There is no change to Fragment.Valid.
-/

namespace Pipeline.Surface.Tr.Fragment.ScalarExport
open _root_.Surface

/-- Cache characters with a kernel-checked equation to the spelling.
This avoids reducing UTF-8 decoding on thousands of characters. -/
structure Chunk where
  text : String
  chars : List Char
  spelling : text = String.ofList chars

open Lean in
scoped elab "chunk% " s:str : term => do
  let v := s.getString
  return mkApp3 (mkConst ``Chunk.mk) (mkStrLit v) (toExpr v.toList) (← Meta.mkEqRefl (mkStrLit v))

def text (xs : List Chunk) := String.join (xs.map Chunk.text)

theorem characters (xs : List Chunk) : (text xs).toList = xs.flatMap Chunk.chars := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [text,List.map_cons,String.toList_join,List.flatMap_cons,x.spelling,
      String.toList_ofList] at ih ⊢
    rw [ih]

/-- Inventory is a sibling of the graph fields in an --inventory dump.
Keep the nonempty request data separate from Graph. -/
structure Export where
  graph : Graph
  model : String
  invariant : String

namespace Reader

abbrev Read := StateT (List Char) Option

private def consume : List Char → List Char → Option (Unit × List Char)
  | [], rest => some ((),rest)
  | a :: as, b :: bs => if a.toNat == b.toNat then consume as bs else none
  | _, [] => none

private def token (s : Chunk) : Read Unit := consume s.chars

private def peek : Read Char
  | [] => none
  | c :: cs => some (c,c :: cs)

private def pop : Read Char
  | [] => none
  | c :: cs => some (c,cs)

private def digits : Nat → Nat → Read Nat
  | 0, _ => failure
  | n+1, acc => do
    let c ← peek
    if c.isDigit then
      discard pop
      digits n (10*acc + (c.toNat - 48))
    else return acc

private def number : Read Nat := do
  let c ← pop
  guard c.isDigit
  if c.toNat == 48 then return 0
  digits 9 (c.toNat - 48)

private def word : Nat → List Char → Read String
  | 0, _ => failure
  | n+1, cs => do
    let c ← pop
    if c.toNat == 34 then return String.ofList cs.reverse
    guard (c.isAlphanum || c == '_' || c == '.' || c == ':')
    word n (c :: cs)

private def quoted : Read String := do
  token (chunk% "\"")
  word 32 []

private def more (item : Read α) : Nat → Read (List α)
  | 0 => failure
  | n+1 => do
    if (← peek) == ']' then
      discard pop
      return []
    token (chunk% ",")
    return (← item) :: (← more item n)

private def arrayOf (item : Read α) : Read (List α) := do
  token (chunk% "[")
  if (← peek) == ']' then
    discard pop
    return []
  return (← item) :: (← more item 8)

private def span : Read Span := do
  token (chunk% "{\"hi\":")
  let hi ← number
  token (chunk% ",\"lo\":")
  let lo ← number
  token (chunk% "}")
  return ⟨lo,hi⟩

private def endSpan : Read Span := do
  token (chunk% ",\"span\":")
  let p ← span
  token (chunk% "}")
  return p

private def ident : Read Ident := do
  token (chunk% "{\"span\":")
  let p ← span
  token (chunk% ",\"text\":")
  let x ← quoted
  token (chunk% "}")
  return ⟨x,p⟩

private def path : Read Path := do
  token (chunk% "{\"segments\":")
  return ⟨← arrayOf ident,← endSpan⟩

private def ty : Read TypeExpr := do
  token (chunk% "{\"kind\":{\"Path\":[")
  let p ← path
  token (chunk% ",[]]}")
  return .mk (.path p []) (← endSpan)

private def kind (sub : Read Expr) : Read ExprKind := do
  if (← peek) == '"' then
    token (chunk% "\"SelfValue\"")
    return .selfValue
  token (chunk% "{")
  let tag ← quoted
  token (chunk% ":")
  let k ← match tag with
    | "Int" => pure (ExprKind.int (.ofNat (← number)))
    | "Bool" => do
      if (← peek) == 't' then
        token (chunk% "true")
        pure (.bool true)
      else
        token (chunk% "false")
        pure (.bool false)
    | "Path" => pure (.path (← path))
    | "Seq" => pure (.seq (← arrayOf sub))
    | "Field" => do
      token (chunk% "{\"base\":")
      let base ← sub
      token (chunk% ",\"field\":")
      let field ← ident
      token (chunk% "}")
      pure (.field base field)
    | "Binary" => do
      token (chunk% "{\"lhs\":")
      let l ← sub
      token (chunk% ",\"op\":")
      let op ← match ← quoted with
        | "Add" => pure BinaryOp.add
        | "Lt" => pure BinaryOp.lt
        | _ => failure
      token (chunk% ",\"rhs\":")
      let r ← sub
      token (chunk% "}")
      pure (.binary op l r)
    | "Struct" => do
      token (chunk% "{\"base\":null,\"fields\":[[")
      let name ← ident
      token (chunk% ",")
      let value ← sub
      token (chunk% "]],\"path\":")
      let p ← path
      token (chunk% ",\"type_args\":[]}")
      pure (.struct p [] [(name,some value)] none)
    | _ => failure
  token (chunk% "}")
  return k

private def expr : Nat → Read Expr
  | 0 => failure
  | d+1 => do
    token (chunk% "{\"kind\":")
    return .mk (← kind (expr d)) (← endSpan)

private def stmt : Read Stmt := do
  token (chunk% "{\"Let\":{\"pattern\":{\"kind\":{\"Path\":")
  let pat ← path
  token (chunk% "}")
  let pos ← endSpan
  token (chunk% ",\"span\":")
  let s ← span
  token (chunk% ",\"ty\":null,\"value\":")
  let value ← expr 16
  token (chunk% "}}")
  return .let_ (.mk (.path pat) pos) none value s

private def method : Read FnItem := do
  token (chunk% "{\"body\":{\"span\":")
  let p ← span
  token (chunk% ",\"stmts\":")
  let ss ← arrayOf stmt
  token (chunk% ",\"tail\":")
  let tail ← expr 16
  token (chunk% "},\"is_spec\":false,\"kind\":")
  let k ← match ← quoted with
    | "Action" => pure FnKind.action
    | "Fn" => pure FnKind.fn
    | _ => failure
  token (chunk% ",\"name\":")
  let x ← ident
  token (chunk% ",\"params\":[],\"ret\":")
  let ret ← ty
  token (chunk% ",\"self_param\":")
  let self ← if (← peek) == 'n' then do
      token (chunk% "null")
      pure none
    else do
      token (chunk% "{\"mode\":\"Move\"")
      pure (some (SelfParam.mk .move (← endSpan)))
  token (chunk% ",\"span\":")
  let extent ← span
  -- The pinned exports predate function type parameters. In 0.18 only
  -- the empty list represents the same monomorphic declaration.
  if (← peek) == ',' then
    token (chunk% ",\"type_params\":[]")
  token (chunk% "}")
  return ⟨false,k,x,self,[],ret,.mk ss tail p,extent,[]⟩

private def ctor : Read CtorDecl := do
  token (chunk% "{\"name\":")
  let x ← ident
  token (chunk% ",\"payload\":\"None\"")
  return ⟨x,.none,← endSpan⟩

private def fieldDecl : Read FieldDecl := do
  token (chunk% "{\"name\":")
  let x ← ident
  token (chunk% ",\"span\":")
  let p ← span
  token (chunk% ",\"ty\":")
  let t ← ty
  token (chunk% "}")
  return ⟨x,t,p⟩

private def entry : Read ModelEntry := do
  token (chunk% "{")
  match ← quoted with
  | "Spec" =>
    token (chunk% ":{\"span\":")
    let p ← span
    token (chunk% ",\"spec\":")
    let x ← path
    token (chunk% "}}")
    return .spec x p
  | "Set" =>
    token (chunk% ":{\"key\":")
    let k ← ident
    token (chunk% ",\"span\":")
    let p ← span
    token (chunk% ",\"value\":")
    let v ← expr 16
    token (chunk% "}}")
    return .set k v p
  | _ => failure

private def item : Read Item := do
  token (chunk% "{")
  let tag ← quoted
  let i ← match tag with
    | "Type" => do
      token (chunk% ":{\"def\":{\"Variant\":")
      let ctors ← arrayOf ctor
      token (chunk% "},\"name\":")
      let x ← ident
      token (chunk% ",\"span\":")
      let p ← span
      token (chunk% ",\"type_params\":[]}")
      pure (Item.type ⟨x,[],.variant ctors,p⟩)
    | "Struct" => do
      token (chunk% ":{\"derived\":[],\"fields\":")
      let fields ← arrayOf fieldDecl
      token (chunk% ",\"name\":")
      let x ← ident
      token (chunk% ",\"span\":")
      let p ← span
      token (chunk% ",\"type_params\":[]}")
      pure (.struct ⟨x,[],fields,[],p⟩)
    | "Impl" => do
      token (chunk% ":{\"items\":")
      let fs ← arrayOf method
      token (chunk% ",\"span\":")
      let p ← span
      token (chunk% ",\"trait_args\":[],\"trait_path\":null,\"ty\":")
      let x ← ident
      token (chunk% ",\"ty_args\":[],\"type_params\":[]}")
      pure (.impl {
        ty := x, items := fs, span := p, typeParams := [], traitArgs := []
        traitPath := none, tyArgs := []})
    | "Spec" => do
      token (chunk% ":{\"entries\":")
      let es ← arrayOf entry
      token (chunk% ",\"name\":")
      let x ← ident
      pure (.spec ⟨x,es,← endSpan⟩)
    | "Model" => do
      token (chunk% ":{\"base\":null,\"entries\":")
      let es ← arrayOf entry
      token (chunk% ",\"name\":")
      let x ← ident
      pure (.model ⟨x,none,es,← endSpan⟩)
    | _ => failure
  token (chunk% "}")
  return i

def read : Read Export := do
  token (chunk% "{\"entry\":")
  let file ← quoted
  token (chunk% ",\"files\":[{\"ast\":{\"items\":")
  let items ← arrayOf item
  token (chunk% "},\"module\":")
  let mod ← quoted
  token (chunk% ",\"path\":")
  let name ← quoted
  token (chunk% "}],\"inventory\":[{\"fairness\":0,\"invariant\":[")
  let inv ← quoted
  token (chunk% "],\"model\":")
  let model ← quoted
  token (chunk% ",\"refinement\":[],\"step_property\":[],\"temporal\":[]}]")
  token (chunk% ",\"lowered\":{")
  let low ← quoted
  token (chunk% ":null},\"models\":[")
  let m ← quoted
  token (chunk% "],\"root\":")
  let root ← quoted
  token (chunk% "}\n")
  return ⟨⟨file,root,[m],[(low,none)],[⟨name,some mod,⟨items⟩⟩]⟩,model,inv⟩

end Reader

def decode (input : String) : Option Export :=
  match Reader.read.run input.toList with
  | some (out,[]) => some out
  | _ => none

end Pipeline.Surface.Tr.Fragment.ScalarExport
