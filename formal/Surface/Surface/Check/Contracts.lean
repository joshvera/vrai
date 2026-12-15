import Surface.Check.Model

/-!
F0026, experimental. Evaluate admissions and optional provider duties from
the parser graph. No Rust types, counts or verdicts are used. This is an
executable observation, with no summary or theorem for callers.
-/
namespace Surface.Check.Contracts

/-- Source decimal syntax from bitvec/codec.rs. A sign can precede the
magnitude, and each underscore must separate two nonempty digit runs. -/
private def magnitude (raw : String) : Option Int := do
  let text := (raw.takeWhile fun c => c != 'u' && c != 'i').toString
  let digits := (text.dropPrefix "-").toString
  let parts := digits.splitOn "_"
  guard (parts.all fun s => !s.isEmpty && s.toList.all Char.isDigit)
  let n ← (String.join parts).toNat?
  return if text.startsWith "-" then -Int.ofNat n else Int.ofNat n

private def checkLiteral (raw : String) (sp : Span) : Except String Unit := do
  let some t := bvLiteral? raw | throw "invalid integer suffix"
  let some n := magnitude raw | throw "invalid fixed-width decimal integer"
  unless bvFits t n do
    let suffix := raw.dropWhile fun c => c != 'u' && c != 'i'
    throw s!"integer {n} does not fit in {suffix} at {sp.lo}-{sp.hi}"

private def checkPattern (depth : Nat) (p : Pattern) : Except String Unit := do
  let depth + 1 := depth | throw "contract pattern nesting limit"
  let .mk kind sp := p
  match kind with
  | .bitVec raw => checkLiteral raw sp
  | .positional _ ps | .tuple ps | .or ps => ps.forM (checkPattern depth)
  | .named _ fields _ => (fields.filterMap Prod.snd).forM (checkPattern depth)
  | .wild | .path _ | .int _ | .bool _ => pure ()

/-- Surface ordinarily leaves suffixed magnitudes to translation. This pass
has no translator. Visit every expression and pattern, even in unevaluated
branches and promises. Type-level expressions are recorded in boundExprs. -/
private def checkLiterals (depth : Nat) (e : Expr) : Except String Unit := do
  let depth + 1 := depth | throw "contract literal nesting limit"
  let visit := checkLiterals depth
  let block := fun b => visit (.mk (.block b) e.sp)
  let binders := fun (bs : List Binder) => do
    for .mk p domain _ in bs do
      checkPattern depth p
      if let .in_ v := domain then visit v
  match e.k with
  | .guardedMatch .. => throw "unsupported guarded match in contract"
  | .try_ .. => throw "unsupported try expression in contract"
  | .lambda .. => throw "unsupported closure form in contract"
  | .floatLit _ | .charLit _ | .strLit _ => throw "unsupported scalar literal in contract"
  | .bitVec raw => checkLiteral raw e.sp
  | .bool _ | .int _ | .path _ | .genericPath .. | .selfValue | .hole => pure ()
  | .tuple xs | .set xs | .seq xs => xs.forM visit
  | .setOf v bs f | .seqOf v bs f => visit v; binders bs; f.forM visit
  | .map kvs => for (k, v) in kvs do visit k; visit v
  | .mapOf k v bs => visit k; visit v; binders bs
  | .struct _ _ fields base => (fields.filterMap Prod.snd).forM visit; base.forM visit
  | .binary _ a b | .index a b | .range a b _ => visit a; visit b
  | .unary _ a | .field a _ | .component a _ _ | .closure _ a => visit a
  | .method a _ args | .call a args =>
    visit a
    for .mk _ b in args do visit b
  | .if_ a yes no => visit a; block yes; no.forM visit
  | .match_ a arms =>
    visit a
    for .mk p b _ in arms do checkPattern depth p; visit b
  | .block (.mk stmts tail _) =>
    for stmt in stmts do
      match stmt with
      | .let_ p _ v _ | .requireLet p v _ => checkPattern depth p; visit v
      | .require v _ => visit v
    visit tail
  | .within _ b => block b
  | .quant _ bs b | .any bs (.block b) => binders bs; block b
  | .any bs (.arms xs) => binders bs; xs.forM visit
  | .random _ a b => visit a; block b

private def checkDeclarations (st : St) : Except String Unit := do
  for (_, (f, _)) in st.fnDefs do
    checkLiterals checkDepth (.mk (.block f.body) f.span)
  for (_, c) in st.consts do
    if let some v := c.value then checkLiterals checkDepth v
  for (_, (e, _, _)) in st.boundExprs do checkLiterals checkDepth e
  -- Inline properties and fairness clauses need not have a named function.
  for entry in st.model.entries do
    match entry with
    | .set _ v _ => checkLiterals checkDepth v
    | .spec p _ =>
      let ((spec, _), _) ← ((findSpec p).run st).mapError (·.msg)
      for e in spec.entries do
        if let .set _ v _ := e then checkLiterals checkDepth v
    | _ => pure ()
  for r in st.refined do
    for (_, v) in r.settings do checkLiterals checkDepth v

private inductive Scalar where
  | byte (n : Nat)
  | bool (b : Bool)
  deriving BEq

private inductive Failure where
  | undefined (span : Span) (reason : String)
  | unsupported

private abbrev Result := Except Failure Scalar

private def byte (n : Int) (sp : Span) : Result :=
  if bvFits (.bv false 8) n then .ok (.byte n.toNat) else .error (.undefined sp "fixed-width integer overflow")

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
    if y == 0 then throw (.undefined sp "division by zero")
    return .byte (if op == .div then x / y else x % y)
  | _ => throw .unsupported

private abbrev Constants := Std.HashMap String Scalar

private def eval (st : St) (constants : Constants) (unit : Nat) (locals : List (String × Scalar))
    (e : Expr) (depth : Nat) : Result := do
  let depth + 1 := depth | throw .unsupported
  let sub := fun a => eval st constants unit locals a depth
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
      let some value := locals.lookup name | throw .unsupported
      return value
    | some (.const name) =>
      let some v := constants.get? name | throw .unsupported
      return v
    | _ => throw .unsupported
  | .unary .neg (.mk (.int n) _) =>
    -- exprBody assigns the contextual byte type to the whole signed literal.
    unless st.tyAt.get? key == some (.bv false 8) do throw .unsupported
    byte (-n) e.sp
  | .unary .not a =>
    let .bool b ← sub a | throw .unsupported
    return .bool (!b)
  | .if_ cond yes no =>
    let .bool b ← sub cond | throw .unsupported
    if b then
      let .mk [] value _ := yes | throw .unsupported
      sub value
    else
      let some value := no | throw .unsupported
      sub value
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

/-- F0019 §9. declareConsts has already sorted the effective definitions.
Range bounds are implicit Int constants, outside the scalar pilot. -/
private def initConstants (st : St) : Except String Constants := do
  let mut constants : Constants := {}
  for name in st.constOrder do
    let msg := s!"cannot initialize constant {name}"
    let some c := st.consts.get? name | throw msg
    let some v := c.value | throw msg
    match eval st constants c.valueUnit [] v 128 with
    | .ok value => constants := constants.insert name value
    | .error (.undefined sp _) => throw s!"{msg}: undefined operation at {sp.lo}-{sp.hi}"
    | .error .unsupported => throw s!"{msg}: unsupported expression"
  unless st.boundExprs.isEmpty do
    throw "cannot initialize constant for range bound: unsupported expression"
  return constants

private def call (st : St) (constants : Constants) (name : String) (args : List Scalar) : Result := do
  let some (f, u) := st.fnDefs.get? name | throw .unsupported
  let .mk [] e _ := f.body | throw .unsupported
  unless f.params.length == args.length do throw .unsupported
  let names := f.params.map fun (.mk n _ _) => n.text
  eval st constants u (names.zip args) e 128

private inductive Verdict where
  | success | incomplete | failed | specError

private def Verdict.combine : Verdict → Verdict → Verdict
  | .specError, _ | _, .specError => .specError
  | .failed, _ | _, .failed => .failed
  | .incomplete, _ | _, .incomplete => .incomplete
  | .success, .success => .success

private def Verdict.exitCode : Verdict → UInt32
  | .success => 0
  | .incomplete => 20
  | .failed => 1
  | .specError => 150

private def enumerate (st : St) (constants : Constants) (c : Contract) (provider : Bool)
    (limit : Nat) : IO Verdict := do
  let name := s!"{st.model.name.text} ({c.subject}, {c.admission}, {c.promise})"
  let report := fun (x : Nat) (clause : String) (failure : Failure) => do
    let detail := if provider then s!" clause={clause}" else ""
    match failure with
    | .undefined sp reason =>
      let cause := if provider then s!": {reason}" else ""
      IO.println s!"{name} evaluation error input={x}{detail}{cause}"
      IO.eprintln s!"undefined operation at {sp.lo}-{sp.hi}"
    | .unsupported => IO.println s!"{name} unsupported input={x}{detail}"
    return Verdict.specError
  let mut admitted := 0
  let mut returns := 0
  let mut witness := none
  for x in [0:limit] do
    let input := Scalar.byte x
    match call st constants c.admission [input] with
    | .ok (.bool false) => continue
    | .ok (.bool true) =>
      admitted := admitted + 1
      if witness.isNone then witness := some x
    | .ok _ => return ← report x "admission" .unsupported
    | .error e => return ← report x "admission" e
    if provider then
      let result ← match call st constants c.subject [input] with
        | .ok value => pure value
        | .error e => return ← report x "body" e
      match call st constants c.promise [input, result] with
      | .ok (.bool true) => returns := returns + 1
      | .ok (.bool false) =>
        let value := match result with
          | .byte n => s!"{n}u8"
          | .bool b => toString b
        IO.println s!"{name} postcondition failed input={x} result={value}"
        if let some (f, _) := st.fnDefs.get? c.promise then
          let .mk _ e _ := f.body
          IO.eprintln s!"postcondition at {e.sp.lo}-{e.sp.hi}"
        return .failed
      | .ok _ => return ← report x "postcondition" .unsupported
      | .error e => return ← report x "postcondition" e
  let (status, verdict) : String × Verdict :=
    if limit < 256 then ("unknown", .incomplete)
    else if witness.isNone then ("empty", .failed)
    else if provider then ("enumerated", .success)
    else ("feasible", .success)
  let first := (witness.map toString).getD "none"
  let evidence := if provider then s!" returns={returns}" else ""
  IO.println s!"{name} {status} checked={limit} admitted={admitted} witness={first}{evidence}"
  return verdict

/-- As in expand_models_units, the order of bindings follows first use
in the state, including nested structs. Inspect the original field types
before effect substitution, starting at the checked state type. -/
private def stateTraits (file : File) (st : St) : Except Diag (List String) := do
  let some (.def_ id) := st.stateTy | return []
  let some root := st.types[id]? | return []
  let structs := file.items.filterMap fun | .struct s => some (s.name.text, s.fields) | _ => none
  let mut todo := (structs.lookup root.name).getD [] |>.map (·.ty)
  let mut seen := [root.name]
  let mut traits := []
  for _ in [0:checkDepth] do
    let t :: rest := todo | return traits
    todo := rest
    match t with
    | .mk (.anyTrait p []) _ =>
      let name := pathText p
      unless traits.contains name do traits := traits ++ [name]
    | .mk (.path p args) _ =>
      todo := args ++ todo
      let name := pathText p
      unless seen.contains name do
        seen := name :: seen
        todo := ((structs.lookup name).getD []).map (·.ty) ++ todo
    | .mk (.tuple ts) _ => todo := ts ++ todo
    | _ => pure ()
  throw { span := default, msg := "contract state nesting limit" }

/-- Select only concrete instances, independently of the dump's model list.
For Surface's local, non-generic effect traits, pin each requested handler in
a child of the effective model so ordinary effect resolution performs the
substitution. Check the complete ordered selector before returning evidence. -/
private def selectedModel (g : Graph) (model : String) (enabled : Bool) :
    Except Diag (ModelInfo × St) := do
  let invalid : Diag := { span := default, msg := s!"no model named {model}" }
  let entry :: rest := g.files | throw invalid
  let file := entry.ast
  let base := (model.takeWhile (· != '[')).toString
  let rm ← resolveModel file base
  let each := rm.entries.filterMap fun
    | .type p [] (.mk (.anyTrait _ []) _) _ => some (pathText p, p)
    | _ => none
  if model == base && each.isEmpty then return ← checkModelInfo g model true enabled
  let mut bindings := []
  let mut pins := []
  if model != base then
    unless model.endsWith "]" do throw invalid
    if model.contains ':' || model.contains '<' then
      throw { span := rm.span, msg := "experimental contract bindings require local, non-generic effect traits" }
    let suffix := ((model.drop (base.length + 1)).dropEnd 1).toString
    for part in suffix.splitOn ", " do
      let [name, handler] := part.splitOn "=" | throw invalid
      let some p := each.lookup name | throw invalid
      let some h := (file.items.findSome? fun
        | .impl i => if i.traitArgs.isEmpty && i.traitPath.map pathText == some name &&
            i.ty.text == handler then some i.ty else none
        | _ => none)
        | throw invalid
      bindings := bindings ++ [name]
      pins := pins ++ [ModelEntry.type p [] (.mk (.path ⟨[h], h.span⟩ []) h.span) p.span]
  let child : ModelItem := { name := { rm.name with text := model }, base := some rm.name,
                             entries := pins, span := rm.span }
  let ast := if pins.isEmpty then file else { items := file.items ++ [.model child] }
  let (info, st) ← checkModelInfo { g with files := { entry with ast } :: rest } model true enabled
  let used ← stateTraits file st
  unless bindings == used.filter (fun name => (each.lookup name).isSome) do throw invalid
  return (info, st)

def check (g : Graph) (model : String) (enabled provider : Bool) (limit : Nat) : IO UInt32 := do
  if limit > 256 then return 2
  match selectedModel g model enabled with
  | .error d => IO.eprintln d.msg; return 150
  | .ok (info, st) =>
    if info.contracts.isEmpty then IO.eprintln "model has no contracts"; return 150
    if let .error msg := checkDeclarations st then IO.eprintln msg; return 150
    let constants ← match initConstants st with
      | .ok values => pure values
      | .error msg => IO.eprintln msg; return 150
    for a in info.assumptions do
      unless call st constants a [] matches .ok (.bool true) do
        IO.eprintln s!"cannot establish model assumption {a}"
        return 150
    let mut verdict := Verdict.success
    for c in info.contracts do
      verdict := verdict.combine (← enumerate st constants c provider limit)
    return verdict.exitCode

end Surface.Check.Contracts
