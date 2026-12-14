import Pipeline.Surface.Tr.FragmentScalarReader
import SpockIR.Syntax

/-! # Experimental #249/#273, total reader for compact scalar IR

Read the ordered JSON subset below with no whitespace or trailing data.
Lists have at most eight items, expressions and steps at most eight levels,
unescaped words at most 31 characters and unsigned decimals at most nine
digits. Spans and files are consumed but absent from SpockIR.Program.
Reading constructs syntax only. It does not validate indices or types.

Use the source reader's checked character chunks and state type. Its
lexical helpers are private, so the corresponding rules are local here.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.IRReader
open ScalarExport (Chunk)
open ScalarExport.Reader (Read)
open scoped ScalarExport
open SpockIR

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

private def boolean : Read Bool := do
  if (← peek) == 't' then
    token (chunk% "true")
    return true
  token (chunk% "false")
  return false

private def span : Read Unit := do
  token (chunk% ",\"span\":{\"file\":")
  discard number
  token (chunk% ",\"hi\":")
  discard number
  token (chunk% ",\"lo\":")
  discard number
  token (chunk% "}")

private def typedEnd : Read Nat := do
  span
  token (chunk% ",\"ty\":")
  let t ← number
  token (chunk% "}")
  return t

private def exprKind (sub : Read Expr) : Read ExprKind := do
  token (chunk% "{\"kind\":{")
  let tag ← quoted
  token (chunk% ":")
  match tag with
  | "Int" => return .int (.ofNat (← number))
  | "Bool" => return .bool (← boolean)
  | "Local" => return .local_ (← number)
  | "Field" => do
    token (chunk% "[")
    let base ← sub
    token (chunk% ",")
    let i ← number
    token (chunk% "]")
    return .field base i
  | "Struct" => do
    token (chunk% "[")
    let id ← number
    token (chunk% ",")
    let fields ← arrayOf sub
    token (chunk% "]")
    return .struct id fields
  | "Binary" => do
    token (chunk% "[")
    let op ← match ← quoted with
      | "Add" => pure BinOp.add
      | "Lt" => pure BinOp.lt
      | _ => failure
    token (chunk% ",")
    let l ← sub
    token (chunk% ",")
    let r ← sub
    token (chunk% "]")
    return .binary op l r
  | _ => failure

private def expr : Nat → Read Expr
  | 0 => failure
  | d+1 => do
    let k ← exprKind (expr d)
    token (chunk% "}")
    return .mk k (← typedEnd)

private def step : Nat → Read Step
  | 0 => failure
  | d+1 => do
    token (chunk% "{")
    match ← quoted with
    | "Yield" => do
      token (chunk% ":")
      let v ← expr 8
      token (chunk% "}")
      return .yield v
    | "Let" => do
      token (chunk% ":{\"local\":")
      let i ← number
      token (chunk% ",\"then\":")
      let body ← step d
      token (chunk% ",\"value\":")
      let v ← expr 8
      token (chunk% "}}")
      return .let_ i v body
    | _ => failure

private def field : Read Field := do
  token (chunk% "{\"name\":")
  return ⟨← quoted,← typedEnd⟩

private def locals : Read (List Local) := do
  token (chunk% ",\"locals\":")
  return (← arrayOf field).map fun f => ⟨f.name,f.ty⟩

private def nameParams : Read (String × Nat) := do
  token (chunk% ",\"name\":")
  let name ← quoted
  token (chunk% ",\"params\":")
  return (name,← number)

private def action : Read Action := do
  token (chunk% "{\"body\":")
  let body ← step 8
  let ls ← locals
  let (name,n) ← nameParams
  span
  token (chunk% "}")
  return ⟨name,n,ls,body⟩

private def function : Read SpockIR.Function := do
  token (chunk% "{\"body\":")
  let body ← expr 8
  let ls ← locals
  let (name,n) ← nameParams
  token (chunk% ",\"recursive\":")
  let recFlag ← boolean
  token (chunk% ",\"ret\":")
  let ret ← number
  span
  token (chunk% "}")
  return ⟨name,n,ls,ret,body,recFlag⟩

private def endName : Read String := do
  token (chunk% ",\"name\":")
  let name ← quoted
  span
  token (chunk% "}")
  return name

private def ctor : Read Ctor := do
  token (chunk% "{\"fields\":")
  let fs ← arrayOf field
  return ⟨← endName,fs⟩

private def typeDef : Read TypeDef := do
  token (chunk% "{\"kind\":{")
  let tag ← quoted
  token (chunk% ":")
  let k ← match tag with
    | "Variant" => pure (TypeDefKind.variant (← arrayOf ctor))
    | "Struct" => pure (.struct (← arrayOf field))
    | _ => failure
  token (chunk% "}")
  return ⟨← endName,k⟩

private def ty : Read Ty := do
  if (← peek) == '{' then
    token (chunk% "{\"Def\":")
    let i ← number
    token (chunk% "}")
    return .defn i
  match ← quoted with
  | "Int" => return .int
  | "Bool" => return .bool
  | _ => failure

/-- Only the empty fairness and property arrays and null view are supported.
Optional fields absent in this grammar take their empty or absent values. -/
private def model : Read SpockIR.Model := do
  token (chunk% "{\"assumptions\":")
  let assumptions ← arrayOf number
  token (chunk% ",\"constraints\":")
  let constraints ← arrayOf number
  token (chunk% ",\"deadlock\":")
  let deadlock ← boolean
  token (chunk% ",\"fairness\":[],\"init\":")
  let init ← number
  token (chunk% ",\"invariants\":")
  let invariants ← arrayOf number
  token (chunk% ",\"name\":")
  let name ← quoted
  token (chunk% ",\"next\":")
  let next ← number
  token (chunk% ",\"properties\":[]")
  span
  token (chunk% ",\"step_constraints\":")
  let stepConstraints ← arrayOf number
  token (chunk% ",\"step_properties\":")
  let stepProperties ← arrayOf number
  token (chunk% ",\"symmetry\":")
  let symmetry ← arrayOf number
  token (chunk% ",\"view\":null}")
  return {
    name, init, next, assumptions, invariants, constraints, deadlock, symmetry,
    stepConstraints, stepProperties, hidden := [], log := none, inductive_ := [],
    properties := .arr ⟨[]⟩, fairness := .arr ⟨[]⟩, view := none, terminal := none,
    fair := [], refinements := [] }

def read : Read Program := do
  token (chunk% "{\"actions\":")
  let actions ← arrayOf action
  token (chunk% ",\"consts\":[],\"files\":")
  discard (arrayOf quoted)
  token (chunk% ",\"fns\":")
  let fns ← arrayOf function
  token (chunk% ",\"model\":")
  let m ← model
  token (chunk% ",\"state\":")
  let state ← number
  token (chunk% ",\"types\":")
  let types ← arrayOf typeDef
  token (chunk% ",\"tys\":")
  let tys ← arrayOf ty
  token (chunk% "}")
  return ⟨⟨tys⟩,⟨types⟩,⟨[]⟩,⟨fns⟩,⟨actions⟩,state,m⟩

private def parse (s : String) : Option Program := do
  let (p,[]) ← read.run s.toList | none
  return p

def decode (bytes : ByteArray) : Option Program :=
  (String.fromUTF8? bytes).bind parse

theorem decode_of_read {xs : List Chunk} {p : Program}
    (run : read.run (xs.flatMap Chunk.chars) = some (p,[])) :
    decode (ScalarExport.text xs).toUTF8 = some p := by
  unfold decode String.fromUTF8?
  rw [dite_eq_left (show (ScalarExport.text xs).toUTF8.IsValidUTF8 from
    (ScalarExport.text xs).isValidUTF8)]
  change parse (ScalarExport.text xs) = some p
  unfold parse
  rw [ScalarExport.characters,run]
  rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.IRReader
