import Surface.Check.Model

/-!
F0026 step 1, experimental. Evaluate the checked admission expression from
the parser graph. No Rust types, counts or verdicts are used. This is an
executable observation, with no summary or theorem for callers.
-/
namespace Surface.Check.Contracts

private def magnitude (raw : String) : Option Int :=
  ((raw.takeWhile fun c => c != 'u' && c != 'i').toString.replace "_" "").toInt?

/-- The ordinary surface checker records a suffix's type but leaves its
range to translation. This pass has no translator. Check scalar literals
before evaluation, including skipped branches and the unevaluated promise. -/
private def checkLiterals (depth : Nat) (e : Expr) : Except String Unit := do
  let depth + 1 := depth | throw "contract literal nesting limit"
  let visit := checkLiterals depth
  match e.k with
  | .bitVec raw =>
    let some t := bvLiteral? raw | throw "invalid integer suffix"
    let some n := magnitude raw | throw "invalid fixed-width integer"
    unless bvFits t n do
      let suffix := raw.dropWhile fun c => c != 'u' && c != 'i'
      throw s!"integer {n} does not fit in {suffix} at {e.sp.lo}-{e.sp.hi}"
  | .binary _ a b => visit a; visit b
  | .unary _ a => visit a
  | .method a _ args | .call a args =>
    visit a
    for .mk _ b in args do visit b
  | .if_ a yes no =>
    visit a
    visit (.mk (.block yes) e.sp)
    if let some b := no then visit b
  | .block (.mk stmts tail _) =>
    for stmt in stmts do
      match stmt with
      | .let_ _ _ v _ | .require v _ | .requireLet _ v _ => visit v
    visit tail
  | _ => pure ()

private def checkDeclarations (st : St) : Except String Unit := do
  for (_, (f, _)) in st.fnDefs do
    if f.kind == .fn then checkLiterals checkDepth (.mk (.block f.body) f.span)
  for (_, c) in st.consts do
    if let some v := c.value then checkLiterals checkDepth v

private inductive Scalar where
  | byte (n : Nat)
  | bool (b : Bool)
  deriving BEq

private inductive Failure where
  | undefined (span : Span)
  | unsupported

private abbrev Result := Except Failure Scalar

private def byte (n : Int) (sp : Span) : Result :=
  if bvFits (.bv false 8) n then .ok (.byte n.toNat) else .error (.undefined sp)

private def binary (op : BinaryOp) (l r : Scalar) (sp : Span) : Result := do
  if op == .eq then return .bool (l == r)
  if op == .ne then return .bool (l != r)
  let (.byte x, .byte y) := (l, r) | throw .unsupported
  match op with
  | .lt => return .bool (x < y)
  | .le => return .bool (x ≤ y)
  | .gt => return .bool (x > y)
  | .ge => return .bool (x ≥ y)
  | .add => byte (x + y) sp
  | .sub => byte (Int.ofNat x - Int.ofNat y) sp
  | .mul => byte (x * y) sp
  | .div | .rem =>
    if y == 0 then throw (.undefined sp)
    return .byte (if op == .div then x / y else x % y)
  | _ => throw .unsupported

private def eval (st : St) (unit : Nat) (input : Option (String × Nat))
    (e : Expr) (depth : Nat) : Result := do
  let depth + 1 := depth | throw .unsupported
  let sub := fun a => eval st unit input a depth
  let key := (unit, e.sp.lo, e.sp.hi)
  match e.k with
  | .bool b => return .bool b
  | .int n =>
    unless st.tyAt.get? key == some (.bv false 8) do throw .unsupported
    byte n e.sp
  | .bitVec raw =>
    unless bvLiteral? raw == some (.bv false 8) do throw .unsupported
    let some n := magnitude raw | throw .unsupported
    byte n e.sp
  | .path p =>
    match st.resAt.get? (unit, p.span.lo, p.span.hi) with
    | some (.local_ name) =>
      let some (arg, n) := input | throw .unsupported
      if name != arg then throw .unsupported
      return .byte n
    | some (.const name) =>
      let some c := st.consts.get? name | throw .unsupported
      let some v := c.value | throw .unsupported
      eval st c.valueUnit none v depth
    | _ => throw .unsupported
  | .unary .not a =>
    let .bool b ← sub a | throw .unsupported
    return .bool (!b)
  | .if_ cond (.mk [] yes _) (some no) =>
    let .bool b ← sub cond | throw .unsupported
    sub (if b then yes else no)
  | .block (.mk [] a _) => sub a
  | .binary op a b =>
    let left ← sub a
    match op, left with
    | .and, .bool false => return .bool false
    | .or, .bool true | .implies, .bool false => return .bool true
    | .and, _ | .or, _ | .implies, _ => sub b
    | _, _ => binary op left (← sub b) e.sp
  | .method a m [.mk none b] =>
    let .byte x ← sub a | throw .unsupported
    let .byte y ← sub b | throw .unsupported
    let val : Int ← match m.text with
      | "wrapping_add" | "saturating_add" => pure (x + y)
      | "wrapping_sub" | "saturating_sub" => pure (Int.ofNat x - Int.ofNat y)
      | "wrapping_mul" | "saturating_mul" => pure (x * y)
      | _ => throw .unsupported
    byte (if m.text.startsWith "wrapping_" then val % 256 else max 0 (min 255 val)) e.sp
  | _ => throw .unsupported

private def predicate (st : St) (name : String) (x : Option Nat) : Except Failure Bool := do
  let some (f, u) := st.fnDefs.get? name | throw .unsupported
  let .mk [] e _ := f.body | throw .unsupported
  let input ← match f.params, x with
    | [], none => pure none
    | [.mk n _ _], some v => pure (some (n.text, v))
    | _, _ => throw .unsupported
  let .bool b ← eval st u input e 128 | throw .unsupported
  return b

private def enumerate (st : St) (c : Contract) (limit : Nat) : IO UInt32 := do
  let name := s!"{st.model.name.text} ({c.subject}, {c.admission}, {c.promise})"
  let mut admitted := 0
  let mut witness := none
  for x in [0:limit] do
    match predicate st c.admission (some x) with
    | .ok true =>
      admitted := admitted + 1
      if witness.isNone then witness := some x
    | .ok false => pure ()
    | .error (.undefined sp) =>
      IO.println s!"{name} evaluation error input={x}"
      IO.eprintln s!"undefined operation at {sp.lo}-{sp.hi}"
      return 150
    | .error .unsupported =>
      IO.println s!"{name} unsupported input={x}"
      return 150
  let (status, code) : String × UInt32 :=
    if limit < 256 then ("unknown", 20) else if witness.isNone then ("empty", 1) else ("feasible", 0)
  let first := (witness.map toString).getD "none"
  IO.println s!"{name} {status} checked={limit} admitted={admitted} witness={first}"
  return code

def check (g : Graph) (model : String) (enabled : Bool) (limit : Nat) : IO UInt32 := do
  if limit > 256 then return 2
  match checkModelInfo g model true enabled with
  | .error d => IO.eprintln d.msg; return 150
  | .ok (info, st) =>
    if info.contracts.isEmpty then IO.eprintln "model has no contracts"; return 150
    if let .error msg := checkDeclarations st then IO.eprintln msg; return 150
    for a in info.assumptions do
      unless predicate st a none matches .ok true do
        IO.eprintln s!"cannot establish model assumption {a}"
        return 150
    let mut code := 0
    for c in info.contracts do
      code := max code (← enumerate st c limit)
    return code

end Surface.Check.Contracts
