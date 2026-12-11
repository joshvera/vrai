/-
Diffo Lean adapter for the `ops` target (ci/diffo/ops): spock's integer operators as the Lean
reference evaluator (`SpockIR.eval`) answers them. One JSON request per line on stdin, one
answer per line on stdout, in Diffo's tagged wire format (docs/system-design.md of
pae-labs/Diffo). The operands are locals 0 and 1 of the expression, so the evaluator's own
`unary`/`binary` cases run; the adapter only converts values.
-/
import SpockIR.Eval

open Lean (Json)
open SpockIR

namespace DiffoOps

def tagged (k : String) (v : Json) : Json := Json.mkObj [(k, v)]

/-- The expression of a unit over locals 0 (`a`) and 1 (`b`). -/
def unitExpr (unit : String) : Option Expr :=
  let v (l : Nat) : Expr := .mk (.local_ l) 0
  let bin (op : BinOp) : Option Expr := some (.mk (.binary op (v 0) (v 1)) 0)
  match unit with
  | "add" => bin .add | "sub" => bin .sub | "mul" => bin .mul
  | "div" => bin .div | "rem" => bin .rem | "lt" => bin .lt | "le" => bin .le
  | "neg" => some (.mk (.unary .neg (v 0)) 0)
  | _ => none

def emptyProgram : Program :=
  { tys := #[.int], types := #[], consts := #[], fns := #[], actions := #[], state := 0,
    model := { name := "diffo", init := 0, next := 0, hidden := [], log := none,
               assumptions := [], invariants := [], inductive_ := [], stepProperties := [],
               constraints := [], stepConstraints := [], properties := Json.null,
               fairness := Json.null, symmetry := [], view := none, deadlock := false,
               terminal := none, fair := [], refinements := [] } }

def i64 (n : Int) : Bool := i64min ≤ n && n ≤ i64max

/-- A `{"int": "..."}` value. -/
def intOf (j : Json) : Except String Int := do
  let s ← (← j.getObjVal? "int").getStr?
  match s.toInt? with
  | some n => pure n
  | none => throw s!"not an integer: {s}"

/-- The evaluator's error, named the way both drivers name it. -/
def errorText : Err → Option String
  | .undefined m =>
    if m.startsWith "integer overflow" then some "Overflow: integer overflow"
    else if m == "division by zero" then some "DivisionByZero: division by zero"
    else some s!"Undefined: {m}"
  | _ => none

def answer (v : Val) : Except String Json :=
  match v with
  | .int n => pure (tagged "int" (.str (toString n)))
  | .bool b => pure (tagged "bool" (.bool b))
  | _ => throw "a result that is neither Int nor Bool"

def dispatch (req : Json) : Except String Json := do
  let op ← (← req.getObjVal? "op").getStr?
  let value ← req.getObjVal? "value"
  if op == "echo" then return tagged "ok" value
  unless op == "run" || op == "check_q" do throw s!"unknown op {op}"
  if op == "check_q" then
    return Json.mkObj [("q", "unchecked"), ("why", "no theorem is evaluated per input")]
  let unit ← (← req.getObjVal? "theorem").getStr?
  let some e := unitExpr unit | throw s!"unknown theorem {unit}"
  let fields ← value.getObjVal? "record"
  let a ← intOf (← fields.getObjVal? "a")
  let b ← match fields.getObjVal? "b" with
    | Except.ok j => intOf j
    | Except.error _ => pure 0
  unless i64 a && i64 b do return tagged "rejected" "type"
  let c : Ctx := { prog := emptyProgram, consts := #[] }
  match eval c maxDepth #[.int a, .int b] e with
  | .ok v => return tagged "ok" (← answer v)
  | .error err => match errorText err with
    | some t => return tagged "error" (.str t)
    | none => throw s!"the evaluator gave up: {err.msg}"

end DiffoOps

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if line.all Char.isWhitespace then continue
    let out := match Json.parse line >>= DiffoOps.dispatch with
      | .ok j => j
      | .error e => DiffoOps.tagged "protocol_error" (.str e)
    stdout.putStrLn out.compress
    stdout.flush
  return 0
