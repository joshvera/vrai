import Surface.Check.Base

/-!
# Types, expressions, patterns and steps (F0019 S2)

One mutual block, as in `lower.rs`, since a type's range bounds are expressions and an
expression names types. Each definition carries the name of the `Lowerer` method it follows.
-/

namespace Surface.Check
open Surface

def _root_.Surface.Expr.k : Expr → ExprKind | .mk k _ => k
def _root_.Surface.Pattern.sp : Pattern → Span | .mk _ s => s
def _root_.Surface.TypeExpr.sp : TypeExpr → Span | .mk _ s => s

instance : Inhabited Arm := ⟨.mk default default default⟩
instance : Inhabited Binder := ⟨.mk default (.in_ default) default⟩

def opText : BinaryOp → String
  | .implies => "==>" | .or => "||" | .and => "&&" | .eq => "==" | .ne => "!="
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .in_ => "in" | .union => "|"
  | .intersect => "&" | .xor => "^" | .shl => "<<" | .shr => ">>" | .add => "+" | .sub => "-"
  | .concat => "++" | .mul => "*" | .div => "/" | .rem => "%"

/-- A pattern as `lower.rs` lowers it, for the exhaustiveness check. -/
inductive IPat where
  | wild | bind | int | bv
  | bool (b : Bool)
  | ctor (index : Nat) (subs : List IPat)
  | tuple (subs : List IPat)
  | or (alts : List IPat)
  deriving Inhabited

def IPat.isWild : IPat → Bool
  | .wild | .bind => true
  | _ => false

def IPat.flatten : IPat → List IPat
  | .or alts => alts.flatMap IPat.flatten
  | p => [p]

inductive HeadKind | bool (b : Bool) | ctor (i : Nat) | tuple

structure Head where
  kind : HeadKind
  name : String
  fields : List (String × Ty)

/-- What an action call is: its key, the types it takes, the state it returns. -/
structure ActionCall where
  key : String
  params : List Ty
  state : Ty

/-- An opaque receiver selects its own trait even if the concrete type also
has an inherent method with this name, or implements several such traits. -/
def methodKey (ty name : String) (v : V) : M String := do
  if let .iface i := v.plain then return s!"{implOwner ty i}::{name}"
  let key := s!"{ty}::{name}"
  let st ← get
  if st.callables.contains key then return key
  let candidates := st.plain.filterMap fun (i, t) =>
    let k := s!"{implOwner t i}::{name}"
    if t == ty && st.callables.contains k then some k else none
  if let [k] := candidates then return k
  return key

def ctxIsModelConst : Ctx → Bool
  | .const true => true
  | _ => false

def isSetOrSeq : Ty → Bool
  | .set _ | .seq _ => true
  | _ => false

def arithmeticTy (op : BinaryOp) (l r : V) : Ty :=
  let keeps := match op with | .add | .mul | .div | .rem => true | _ => false
  if keeps && (l.ty == .nat || r.ty == .nat) && l.natural && r.natural then .nat else .int

/-- `bitvec::binary`: the op on fixed-width integers, and whether it compares. -/
def bvBinary : BinaryOp → Option Bool
  | .add | .sub | .mul | .div | .rem | .intersect | .union | .xor | .shl | .shr => some false
  | .lt | .le | .gt | .ge => some true
  | _ => none

def bvModifier (name : String) : Option Unit :=
  let strip (pre : String) : Option String :=
    if name.startsWith pre then some (name.drop pre.length).toString else none
  match strip "wrapping_" with
  | some n => if ["add", "sub", "mul", "shl", "shr"].contains n then some () else none
  | none => match strip "saturating_" with
    | some n => if ["add", "sub", "mul"].contains n then some () else none
    | none => none

/-- `lower.rs` `heads`. -/
def heads (t : Ty) : M (Option (List Head)) := do
  if let some (id, fs) ← structFields t then
    return some [⟨.tuple, (← defOf id).name, fs.map fun f => (f.name, f.ty)⟩]
  match t with
  | .bool => return some [⟨.bool false, "false", []⟩, ⟨.bool true, "true", []⟩]
  | .tuple ts => return some [⟨.tuple, "", (List.range ts.length).zip ts |>.map fun (i, t) => (toString i, t)⟩]
  | _ => match ← variantCtors t with
    | some cs => return some ((List.range cs.length).zip cs |>.map fun (i, c) =>
        ⟨.ctor i, c.name, c.fields.map fun f => (f.name, f.ty)⟩)
    | none => return none

/-- Maranget's usefulness of a row of wildcards (`lower.rs` `uncovered`): values no row matches,
written as patterns, if there are any. -/
def uncoveredAt (depth : Nat) (tys : List Ty) (rows : List (List IPat)) : M (Option (List String)) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let uncovered := uncoveredAt depth
    do
      match tys with
      | [] => return if rows.isEmpty then some [] else none
      | t :: rest =>
        let split := rows.flatMap fun row => (row.head!.flatten).map fun alt => alt :: row.tail
        if !split.isEmpty && split.all (·.head!.isWild) then
          return (← uncovered rest (split.map (·.tail))).map ("_" :: ·)
        match ← heads t with
        | none =>
          let rows := split.filter (·.head!.isWild) |>.map (·.tail)
          return (← uncovered rest rows).map ("_" :: ·)
        | some hs =>
          for h in hs do
            let arity := h.fields.length
            let rows := split.filterMap fun row =>
              let sub : Option (List IPat) := match row.head!, h.kind with
                | p, _ => if p.isWild then some (List.replicate arity .wild) else match p, h.kind with
                  | .bool b, .bool hb => if b == hb then some [] else none
                  | .ctor c subs, .ctor hc => if c == hc then some subs else none
                  | .tuple items, .tuple => some items
                  | _, _ => none
              sub.map (· ++ row.tail)
            if let some w ← uncovered (h.fields.map (·.2) ++ rest) rows then
              let mine := w.take arity
              let text := if arity == 0 then h.name else s!"{h.name}({", ".intercalate mine})"
              return some (text :: w.drop arity)
          return none

def uncovered := uncoveredAt checkDepth

def missing (t : Ty) (pats : List IPat) : M (Option String) := do
  return (← uncovered [t] (pats.map ([·]))).map fun w => w.head!

def exhaustive (t : Ty) (pats : List IPat) (span : Span) : M Unit := do
  if let some m ← missing t pats then
    let m := if m == "_" then "every value" else s!"`{m}`"
    bad span s!"this `match` doesn't cover {m}; add an arm or `_`"

/-- `lower.rs` `used_ctor`: `name` can only be a constructor of a used file's type. -/
def usedCtor (name : String) : M Bool := do
  let s ← get
  let pre := s.units[s.cur]!.pre
  let here := pre ++ name
  return (← lookup name).isNone && !s.consts.contains here && !s.ctors.contains here
    && s.units.any fun u => u.pre != pre && s.ctors.contains (u.pre ++ name)

def usedCtorPath (p : Path) : M Bool := do
  match p.segments with
  | [n] => usedCtor n.text
  | _ => return false

/-- `lower.rs` `needs_context`: an expression whose type comes only from where it is. -/
def needsContextAt (depth : Nat) (e : Expr) : M Bool :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let needsContext := needsContextAt depth
    do
      match e.k with
      | .path p => return pathText p == "None" || (← usedCtorPath p)
      | .struct p _ _ _ => usedCtorPath p
      | .set xs | .seq xs => xs.allM needsContext
      | .call (.mk (.path p) _) args =>
        if ["Ok", "Err", "Result::Ok", "Result::Err"].contains (pathText p) then return true
        if pathText p == "Some" then
          match args with
          | [.mk _ v] => needsContext v
          | _ => return false
        else usedCtorPath p
      | .if_ _ (.mk _ t _) (some o) => return (← needsContext t) && (← needsContext o)
      | .block (.mk [] t _) => needsContext t
      | _ => return false

def needsContext := needsContextAt checkDepth

def positional (args : List Arg) : M Unit := do
  for a in args do
    if let .mk (some n) _ := a then bad n.span "this call takes no named arguments"

def derivedField (owner : Nat) (name : String) : M (Option (String × Ty)) := do
  return (← get).derived.findSome? fun (o, n, k, t) => if o == owner && n == name then some (k, t) else none

def tupleTys? : Ty → Option (List Ty)
  | .tuple ts => some ts
  | _ => none

/-- The operands of a left-nested chain of `op`: the leftmost, and the rest left to right with
their spans. -/
def chain (op : BinaryOp) (lhs rhs : Expr) (span : Span) : Expr × List (Expr × Span) :=
  let rec go (cur : Expr) (tail : List (Expr × Span)) : Expr × List (Expr × Span) :=
    match cur with
    | .mk (.binary op2 l2 r2) s2 => if op2 == op then go l2 ((r2, s2) :: tail) else (cur, tail)
    | _ => (cur, tail)
  go lhs [(rhs, span)]


set_option linter.unusedVariables false in
/-- `expected`: `e`, checked against `want` already, checked against `want` and coerced. -/
def expectedV (e : Expr) (v : V) (want : Option Ty) : M V := do
  let some w := want | return v
  if let .set [_] := e.k then
    if !compatible v.ty w && !(match w with | .set _ => true | _ => false) then
      err e.sp s!"expected {← showQ w}, found {← showQ v.ty}: braces around one value make a set; group with parentheses"
  expectTy v.ty w e.sp
  if w == .nat then
    if let some n := v.negative then err e.sp s!"expected `Nat`, found {n}: a `Nat` is never negative"
  -- `nat_boundary` retypes a literal `>= 0` in place; any other coercion is recorded where
  -- it happens (`wantAt`, or `monoWant` inside a function instance).
  let lit := narrowsToNat v.ty w && ((v.lit.map fun n => decide (n ≥ 0)).getD false)
  let s ← get
  if !s.record then return coerce v w
  if s.inMono || s.synthetic then
    if let some k := s.within then
      let key := (k, s.cur, e.sp.lo, e.sp.hi)
      if lit then
        set { s with monoTy := s.monoTy.insert key .nat,
                     typeClash := s.afterType .expression (some k) e.sp v.ty }
      else if needsCoerce v.ty w then
        set { s with monoWant := s.monoWant.insertIfNew key w,
                     typeClash := s.afterType .coercion (some k) e.sp w }
  else if lit then
    let path := (← unit).path
    modify fun s =>
      let t := if (s.typed.back?.map (·.2.1 == e.sp)).getD false then s.typed.pop else s.typed
      { s with typed := t.push (path, e.sp, .nat), tyAt := s.tyAt.insert (s.cur, e.sp.lo, e.sp.hi) .nat,
               typeClash := s.afterType .expression none e.sp v.ty }
  else if needsCoerce v.ty w then
    set { s with wantAt := s.wantAt.insert (s.cur, e.sp.lo, e.sp.hi) w,
                 typeClash := s.afterType .coercion none e.sp w }
  return coerce v w

/-- `pair_checked`: a lowered pair's right operand against its left's type, both coerced. -/
def pairCheckedV (l r : V) (rhsSp : Span) : M (V × V) := do
  let context := siblingTy l.ty
  expectTy r.ty context rhsSp
  if needsCoerce r.ty l.ty || needsCoerce l.ty r.ty then
    let common := erase l.ty
    return (coerce l common, coerce r common)
  return (l, r)

/-- Resolve a struct pattern nominally. Bind in source order, but retain
the field indices for coverage and the layout of the value. -/
def structPattern (id : Nat) (fs : List Field) (path : Path)
    (fields : List (Ident × Option Pattern)) (rest : Bool) (span : Span) :
    M (List (Nat × Pattern × Ty)) := do
  let key ← qualify path
  let s ← get
  let name := (← defOf id).name
  let actual ← if pathText path == "Self" then do
      let some (.def_ owner) := s.selfTy? | err path.span "`Self` is only available inside an `impl` or `trait`"
      pure owner
    else if (s.monoOrigin.get? id).map (·.1) == some key then pure id
    else do
      let some (.def_ owner) := s.names.get? key | err path.span s!"there's no struct {pathText path}"
      pure owner
  if actual != id then err span s!"{pathText path} isn't a {name}"
  unless s.plain.isEmpty do bad span "unsupported struct pattern with plain trait selections"
  let mut out := #[]
  let mut seen := fs.toArray.map fun _ => false
  for (f, sub) in fields do
    let some j := fs.findIdx? (·.name == f.text) | err f.span s!"{name} has no field {f.text}"
    if seen[j]! then err f.span s!"field {f.text} is matched twice"
    if f.text.startsWith "#" then err f.span "unsupported ghost fields"
    seen := seen.set! j true
    out := out.push (j, sub.getD (.mk (.path ⟨[f], f.span⟩) f.span), fs[j]!.ty)
  if !rest then
    if let some j := (List.range seen.size).find? (!seen[·]!) then
      err span s!"this pattern doesn't say field {fs[j]!.name}; add it or `..`"
  return out.toList

/-- Like lower.rs result(), intern each pair once. The reserved key
distinguishes the builtin from user variants with the same constructor names. -/
def resultTy (ok failure : Ty) : M Ty := do
  let key := ("$Result", [ok, failure])
  if let some t := (← get).monoTypes.lookup key then return t
  let name := s!"Result<{← showTy ok}, {← showTy failure}>"
  let id := (← get).types.size
  let cs : List Ctor := [⟨"Ok", [⟨"0", ok⟩]⟩, ⟨"Err", [⟨"0", failure⟩]⟩]
  modify fun s => { s with
    types := s.types.push ⟨name, .variant cs⟩
    typeUnits := s.typeUnits.push s.cur
    monoTypes := (key, .def_ id) :: s.monoTypes
    monoOrigin := s.monoOrigin.insert id key }
  return .def_ id

mutual

-- ### Types

/-- `ty`. -/
def tyAt (depth : Nat) (t : TypeExpr) : M Ty :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      match t with
      | .mk (.tuple items) _ => return .tuple (← items.mapM ty)
      | .mk (.fnType ..) sp => err sp "unsupported function type"
      | .mk (.anyTrait p args) sp =>
        if (← get).cur == 0 && args.isEmpty then
          if let some t := (← get).plain.lookup (pathText p) then
            return ← namedType ⟨t, p.span⟩
        err sp s!"`any {pathText p}` has no local non-generic implementation selected for this model"
      | .mk (.range lo hi inclusive) _ =>
        return .range (← boundConst lo false) (← boundConst hi (!inclusive))
      | .mk (.path p args) sp =>
        let (u, rest) ← scopedPath p
        if rest.length != 1 then err p.span s!"there's no type {pathText p}"
        let qkey := (← get).units[u]!.pre ++ rest.head!.text
        if u == (← get).cur && args.isEmpty then
          if let some t := (← get).tySubst.lookup rest.head!.text then return t
        if (← get).genericStructs.contains qkey || (← get).genericTypes.contains qkey then
          return ← instGenericAt depth qkey args sp
        if u != (← get).cur then
          unless args.isEmpty do bad sp s!"{pathText p} takes no type arguments"
          return ← typeNamed (← qualify p) ⟨pathText p, p.span⟩
        let name := rest.head!
        let arity (n : Nat) : M Unit := do
          unless args.length == n do bad sp s!"{name.text} takes {n} type arguments"
        if name.text == "Self" && args.isEmpty then
          match (← get).selfTy? with
          | some t => return t
          | none => err name.span "`Self` is the type of a `trait` or `impl`, and this isn't in one"
        if let some b := bvType? name.text then
          arity 0; return b
        if name.text == "Result" && !(← get).names.contains qkey then
          arity 2
          return ← resultTy (← ty args[0]!) (← ty args[1]!)
        match name.text with
        | "Bool" => arity 0; return .bool
        | "Int" => arity 0; return .int
        | "Nat" => arity 0; return .nat
        | "Set" => arity 1; return .set (← ty args.head!)
        | "Seq" => arity 1; return .seq (← ty args.head!)
        | "Option" => arity 1; return .option (← ty args.head!)
        | "Map" => arity 2; return .map (← ty args[0]!) (← ty args[1]!)
        | "Temporal" | "Fairness" =>
          err sp s!"only a function a model uses as a property returns `{name.text}`"
        | _ => arity 0; namedType name

def namedTypeAt (depth : Nat) (name : Ident) : M Ty :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do typeNamed (← q name.text) name

/-- `bare_alias_step`. -/
def bareAliasStepAt (depth : Nat) (t : TypeExpr) : M (Option (String × Ident)) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      match t with
      | .mk (.path p []) _ =>
        let (u, rest) ← scopedPath p
        if rest.length != 1 then return none
        if u != (← get).cur then return some (← qualify p, ⟨pathText p, p.span⟩)
        let name := rest.head!
        if builtinTypes.contains name.text || (bvType? name.text).isSome then return none
        if (← scalarType? name.text).isSome then return none
        return some (← q name.text, name)
      | _ => return none

/-- `type_named`: follows alias chains, memoized, rejecting a cycle. -/
def typeNamedAt (depth : Nat) (key : String) (name : Ident) : M Ty :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let mut curKey := key
      let mut curName := name
      let mut visited : List String := []
      let mut result : Option Ty := none
      let mut loopDone := false
      for _ in [0:checkDepth] do
        match (← get).names.get? curKey with
        | some (.def_ id) => result := some (.def_ id); loopDone := true; break
        | some (.alias target u) =>
          if let some t := (← get).aliasTys.get? curKey then
            result := some t; loopDone := true; break
          if (← get).aliasStack.contains curKey then
            err curName.span s!"type {curName.text} is defined in terms of itself"
          modify fun s => { s with aliasStack := curKey :: s.aliasStack }
          visited := curKey :: visited
          match ← inDeclaration u [] (bareAliasStep target) with
          | some (k, n) => curKey := k; curName := n
          | none => result := some (← inDeclaration u [] (ty target)); loopDone := true; break
        | none =>
          -- Scalar spellings are a fallback only for unqualified names in
          -- this unit. Built-ins, declarations and aliases keep their lookup.
          if curKey == (← q curName.text) then
            if let some t ← scalarType? curName.text then
              result := some t; loopDone := true; break
          err curName.span s!"there's no type {curName.text}"
      unless loopDone do throw { span := default, msg := "check: a loop ran past checkDepth rounds" }
      let t := result.get!
      modify fun s => { s with
        aliasStack := s.aliasStack.filter (!visited.contains ·),
        aliasTys := visited.foldl (fun m k => m.insert k t) s.aliasTys }
      return t

/-- `bound_const`: check an Int endpoint and intern its effective bound. -/
def boundConstAt (depth : Nat) (e : Expr) (minusOne : Bool) : M String :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let v ← withBody (freshBody (.const false)) (expr e (some .int))
      let name ← match v.lit.bind boundPred?, minusOne with
        | some pred, true => pure (toString pred)
        | _, _ => boundText e minusOne
      let s ← get
      let (key, after) ← liftM <| recordBound s (boundPayload e s.cur minusOne) name
      set after
      return key

/-- `const_ty`: a constant's type, checked when first asked for. -/
def constTyAt (depth : Nat) (key : String) (span : Span) : M Ty :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      if let some t := (← get).constTys.get? key then return t
      if (← get).constStack.contains key then err span s!"constant {key}'s type depends on itself"
      let some d := (← get).consts.get? key | err span s!"internal: no constant {key}"
      modify fun s => { s with constStack := key :: s.constStack }
      let t ← inDeclaration d.unit [] (ty d.item.ty)
      modify fun s => { s with constStack := s.constStack.tail, constTys := s.constTys.insert key t }
      return t

-- ### Expressions

/-- `expr`: an expression against an expected type. -/
def exprAt (depth : Nat) (e : Expr) (want : Option Ty) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      expectedV e (← exprInner e want) want

/-- `expr_inner`: an expression's own type, recorded for D0.5. -/
def exprInnerAt (depth : Nat) (e : Expr) (want : Option Ty) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let v ← exprBody e want
      if (← get).record && ((← get).inMono || (← get).synthetic) then
        let s ← get
        if let some k := s.within then
          let key := (k, s.cur, e.sp.lo, e.sp.hi)
          match s.monoTy.get? key with
          | some t => if t != v.ty then set { s with monoClash := s.monoClash.insert key }
          | none => set { s with monoTy := s.monoTy.insert key v.ty }
      if (← get).record && !(← get).synthetic then
        let path := (← unit).path
        let s ← get
        if s.inMono then set { s with typed := s.typed.push (path, e.sp, v.ty) }
        else
          if let some t := s.tyAt.get? (s.cur, e.sp.lo, e.sp.hi) then
            if t != v.ty then err e.sp "check: two expressions at this span have different types"
          set { s with typed := s.typed.push (path, e.sp, v.ty), tyAt := s.tyAt.insert (s.cur, e.sp.lo, e.sp.hi) v.ty }
      return v

/-- `expr_inner_body`. -/
def exprBodyAt (depth : Nat) (e : Expr) (want : Option Ty) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let span := e.sp
      -- A guard sees the same pattern locals as the body. It can always
      -- fail, so only unguarded patterns witness coverage (lower.rs).
      let checkMatch (s : Expr) (arms : List (Arm × Option Expr)) : M V := do
        let sv ← expr s none
        let mut t := want
        let mut first : Option Ty := none
        let mut order := List.range arms.length
        if want.isNone then
          if let some i ← (List.range arms.length).findM? fun i => do
              let .mk _ body _ := arms[i]!.1
              return !(← needsContext body) then
            order := i :: order.filter (· != i)
        let mut out : List (Nat × IPat × V) := []
        for i in order do
          let (.mk pat body _, guardExpr) := arms[i]!
          let (pv, bvv) ← scope do
            let pv ← pattern pat sv.ty none
            if let some g := guardExpr then
              discard <| expr g (some .bool)
            let bvv ← expr body t
            return (pv, bvv)
          if t.isNone then
            first := some bvv.ty
            t := some (siblingTy bvv.ty)
          out := out ++ [(i, pv, bvv)]
        if let some f := first then
          t := some (joinSiblings f (out.map (·.2.2.ty)))
        let sorted := (List.range arms.length).filterMap fun i => out.find? (·.1 == i)
        let unguarded := sorted.filter fun a => arms[a.1]!.2.isNone
        exhaustive sv.ty (unguarded.map (·.2.1)) span
        let some rt := t | err span "a `match` needs an arm"
        -- Rust uses the first source arm even if type inference visited another first.
        return { ty := rt, plain := (sorted.head?.map (·.2.2.plain)).getD .none }
      match e.k with
      | .bool _ => return { ty := .bool }
      | .int n =>
        if let some t ← bvWant n want span then return { ty := t }
        return { ty := .int, lit := some n }
      | .floatLit raw =>
        unless (← get).staticOnly do bad span "unsupported float literal"
        let some t := decimalType? raw want | err span "invalid decimal literal"
        return { ty := t }
      | .charLit _ =>
        unless (← get).staticOnly do bad span "unsupported char literal"
        return { ty := .char }
      | .strLit _ =>
        unless (← get).staticOnly do bad span "unsupported string literal"
        return { ty := .str }
      | .bitVec raw => match bvLiteral? raw with
        | some t => return { ty := t }
        | none => err span "expected a fixed-width integer type (u8..u64 or i8..i64)"
      | .hole => err span "`_` isn't a value: it stands for one a trace doesn't know, in traces"
      | .genericPath p targs mem =>
        let key ← qualify p
        if let some m := mem then
          if (← get).genericTypes.contains key then
            let vt ← instGenericAt depth key targs span
            let some cs ← variantCtors vt | err span s!"{pathText p} is not a variant type"
            let some i := cs.findIdx? (·.name == m.text) | err m.span s!"{pathText p} has no constructor {m.text}"
            unless cs[i]!.fields.isEmpty do bad span s!"{m.text} takes fields: `{m.text}(..)` or `{m.text} \{ .. }`"
            noteRes p.span (.ctor vt i)
            return { ty := vt }
        err span s!"`{pathText p}::<..>` is outside the Lean surface checker (generic traits)"
      | .selfValue =>
        let b := (← get).body
        unless b.hasSelf do bad span "`self` exists only in a method that takes it"
        return { ty := b.selfTy }
      | .path p => pathExpr p want
      | .tuple items =>
        let wants : List (Option Ty) := match want with
          | some (.tuple ts) => if ts.length == items.length then ts.map some else items.map fun _ => none
          | _ => items.map fun _ => none
        let vs ← (items.zip wants).mapM fun (i, w) => expr i w
        return { ty := .tuple (vs.map (·.ty)), plain := .pack (vs.map (·.plain)) }
      | .set items =>
        let elem := match want with | some (.set t) => some t | _ => none
        if items.isEmpty then
          match want with
          | some w@(.map ..) => return { ty := w }
          | some w => return { ty := w }
          | none => err span "an empty set needs a type here, such as a field's"
        let (_, t) ← sameType items elem
        return { ty := .set t }
      | .seq items =>
        let elem := match want with | some (.seq t) => some t | _ => none
        if items.isEmpty then
          match want with
          | some w => return { ty := w }
          | none => err span "an empty sequence needs a type here, such as a field's"
        let (_, t) ← sameType items elem
        return { ty := .seq t }
      | .map pairs =>
        let (kw, vw) := match want with | some (.map k v) => (some k, some v) | _ => (none, none)
        let mut kt := kw
        let mut vt := vw
        let mut out : List (V × V) := []
        for (k, v) in pairs do
          let kv ← expr k kt
          let vv ← expr v vt
          kt := kt.orElse fun _ => some (siblingTy kv.ty)
          vt := vt.orElse fun _ => some (siblingTy vv.ty)
          out := out ++ [(kv, vv)]
        match out.head?, want with
        | some (k0, v0), none =>
          return { ty := .map (joinSiblings k0.ty (out.map (·.1.ty))) (joinSiblings v0.ty (out.map (·.2.ty))) }
        | _, _ => match kt, vt with
          | some k, some v => return { ty := .map k v }
          | _, _ => err span "internal: a map literal without pairs or a type"
      | .setOf value bs filter => scope do
        let _ ← binders bs false
        if let some f := filter then let _ ← expr f (some .bool)
        let elem := match want with | some (.set t) => some t | _ => none
        let v ← expr value elem
        return { ty := .set v.ty }
      | .seqOf value bs filter => scope do
        let _ ← binders bs true
        if let some f := filter then let _ ← expr f (some .bool)
        let elem := match want with | some (.seq t) => some t | _ => none
        let v ← expr value elem
        return { ty := .seq v.ty }
      | .mapOf key value bs => mapOf key value bs want span
      | .struct p targs fields base => structExpr p targs fields base want span
      | .call callee args => callExpr callee args want span
      | .method recv m args => methodExpr recv m args span
      | .field base f =>
        let bv ← expr base none
        let some (owner, fs) ← structFields bv.ty | err f.span s!"a {← showQ bv.ty} has no fields"
        match fs.find? (·.name == f.text) with
        | some fd => return { ty := fd.ty, plain := (← get).plainFields.getD (owner, f.text) .none }
        | none =>
          if let some (k, t) ← derivedField owner f.text then
            noteRes f.span (.fn k)
            return { ty := t }
          err f.span s!"{← showQ bv.ty} has no field {f.text}"
      | .component base i isp =>
        let bv ← expr base none
        let some items := tupleTys? bv.ty | err isp s!"a {← showQ bv.ty} has no components"
        match items[i]? with
        | some t => return { ty := t, plain := bv.plain.component i }
        | none => err isp s!"a {← showQ bv.ty} has {items.length} components"
      | .index base idx =>
        let bv ← expr base none
        match bv.ty with
        | .map k v => let _ ← expr idx (some k); return { ty := v }
        | .seq t => let _ ← expr idx (some .int); return { ty := t }
        | t => err base.sp s!"a {← showQ t} can't be indexed"
      | .unary op x =>
        -- `-128` where an `i8` is expected is the literal `-128i8`, which `128i8` isn't.
        if op == .neg then
          if let .int n := x.k then
            if let some t ← bvWant (-n) want span then return { ty := t }
        let want := match op with | .not => Ty.bool | .neg => Ty.int
        let ov ← expr x none
        if isBv ov.ty || (op == .neg && isDecimal ov.ty) then return { ty := ov.ty }
        expectTy ov.ty want x.sp
        let ov := coerce ov want
        let negLit := if op == .neg then (ov.lit.bind fun n => if n > 0 then some (-n) else none) else none
        return { ty := want, negLit }
      | .binary op l r => binary op l r want span
      | .range lo hi _ =>
        let _ ← expr lo (some .int)
        let _ ← expr hi (some .int)
        return { ty := .set .int }
      | .if_ .. => ifExpr e want
      | .match_ s arms => checkMatch s (arms.map (·, none))
      | .guardedMatch s arms =>
        if (← get).body.ctx == .action then
          err span "unsupported action match guards"
        checkMatch s arms
      | .block b => block b want
      | .quant .sum bs body => scope do
        let _ ← binders bs true
        let v ← block body none
        unless isInt v.ty do
          let hint := if isBv v.ty then "; convert it with `.to_int()`" else ""
          bad (match body with | .mk _ _ s => s) s!"`sum` adds an `Int` or a `Nat`, not a {← showQ v.ty}{hint}"
        return { ty := if v.ty == .nat then .nat else .int }
      | .quant qu bs body => scope do
        let (tys, _) ← binders bs false
        let _ ← block body (some .bool)
        match qu with
        | .choose => return { ty := tys.head! }
        | _ => return { ty := .bool }
      | .any [] _ => err span "`any { .. }` chooses between steps, in an action; for booleans write `||`"
      | .any .. => err span "`any` chooses steps, in an action; for a Boolean quantifier write `exists x: T { .. }`"
      | .random .. => err span "`random` is a terminal step of the model's next action, not a pure expression"
      | .within .. => err span "within(k) bounds a temporal property, not a value"
      | .try_ .. => err span "unsupported try expression"
      | .lambda .. => err span "unsupported closure form"
      | .closure .. => err span "a closure is a predicate of a temporal property or a fairness"

/-- `same_type`: items of one type, `want` or the one they share. -/
def sameTypeAt (depth : Nat) (items : List Expr) (want : Option Ty) : M (List V × Ty) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let mut t := want
      let mut first : Option Ty := none
      let mut pre : Option (Nat × V) := none
      if t.isNone then
        if let some i ← (List.range items.length).findM? fun i => do return !(← needsContext items[i]!) then
          let v ← expr items[i]! none
          first := some v.ty
          t := some (siblingTy v.ty)
          pre := some (i, v)
      let mut out : List V := []
      for i in List.range items.length do
        let v ← match pre with
          | some (j, v) => if j == i then pure v else expr items[i]! t
          | none => expr items[i]! t
        t := t.orElse fun _ => some v.ty
        out := out ++ [v]
      if let some f := first then
        let joined := joinSiblings f (out.map (·.ty))
        return (out.map (coerce · joined), joined)
      return (out, t.get!)

/-- `path_expr`. -/
def pathExprAt (depth : Nat) (p : Path) (want : Option Ty) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let span := p.span
      if let [n] := p.segments then
        if let some (t, plain) ← lookup n.text then
          noteRes span (.local_ n.text)
          return { ty := t, plain }
      let (u, rest) ← scopedPath p
      if let [n] := rest then
        let key := (← get).units[u]!.pre ++ n.text
        if (← get).consts.contains key then
          noteRes span (.const key)
          return { ty := ← constTy key n.span }
      if let [n] := p.segments then
        if ctxIsModelConst (← get).body.ctx then
          if let some as_ := (← get).atoms.get? n.text then
            let atom : Option (Nat × Nat) := match want with
              | some (.def_ id) => as_.find? (fun (a : Nat × Nat) => a.1 == id)
              | _ => if as_.length == 1 then as_.head? else none
            if let some (tid, i) := atom then
              noteRes span (.atom tid i)
              return { ty := .def_ tid }
      if let some (vt, i) ← resolveCtor p want then
        let cs := (← variantCtors vt).getD []
        let c := cs[i]!
        unless c.fields.isEmpty do bad span s!"{c.name} takes fields: `{c.name}(..)` or `{c.name} \{ .. }`"
        noteRes span (.ctor vt i)
        return { ty := vt }
      let text := pathText p
      if (← get).callables.contains (← qualify p) then err span s!"{text} is a function; call it: `{text}(..)`"
      if p.segments.length == 1 && (← get).atoms.contains text then
        err span s!"{text} is an atom of the model; a spec can't name atoms"
      if p.segments.length == 1 && (← usedCtor text) then
        err span s!"{text} needs a type here, such as a field's or a parameter's"
      err span s!"there's no {text} here"

/-- `resolve_ctor`: the constructor a path names, as its variant type and index. -/
def resolveCtorAt (depth : Nat) (p : Path) (want : Option Ty) : M (Option (Ty × Nat)) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let (u, rest) ← scopedPath p
      let pre := (← get).units[u]!.pre
      match rest with
      | [name] =>
        if let some w := want then
          if let some cs ← variantCtors w then
            if let some i := cs.findIdx? (·.name == name.text) then return some (w, i)
        if name.text == "None" || name.text == "Some" then
          err p.span s!"{name.text} needs a type here, such as a field's or a parameter's"
        match (← get).ctors.get? (pre ++ name.text) with
        | some [(id, i)] => return some (.def_ id, i)
        | some (_ :: _ :: _) => err p.span s!"{name.text} is a constructor of several types"
        | _ =>
          if p.segments.length == 1 && (name.text == "Ok" || name.text == "Err") then
            err p.span s!"{name.text} needs a `Result<T, E>` type here, such as a return type or `let` annotation"
          return none
      | [tn, name] =>
        let key := pre ++ tn.text
        if (← get).genericTypes.contains key then
          if let some (.def_ id) := want then
            if ((← get).monoOrigin.get? id).map (·.1) == some key then
              if let some cs ← variantCtors (.def_ id) then
                match cs.findIdx? (·.name == name.text) with
                | some i => return some (.def_ id, i)
                | none => err name.span s!"{tn.text} has no constructor {name.text}"
        let vt? : Option Ty ← match (← get).names.get? key with
          | some (.def_ id) => pure (some (.def_ id))
          | some (.alias ..) => pure (some (← typeNamed key tn))
          | none => pure none
        let some vt := vt? | return none
        let some cs ← variantCtors vt | return none
        match cs.findIdx? (·.name == name.text) with
        | some i => return some (vt, i)
        | none => err name.span s!"{tn.text} has no constructor {name.text}"
      | _ => return none

/-- `struct_expr`: a struct, a struct update, or a constructor with named fields. -/
def structExprAt (depth : Nat) (p : Path) (targs : List TypeExpr) (fields : List (Ident × Option Expr)) (base : Option Expr)
    (want : Option Ty) (span : Span) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let valueOf (name : Ident) (value : Option Expr) (fty : Ty) : M V := do
        match value with
        | some v => expr v (some fty)
        | none =>
          let pv ← pathExpr ⟨[name], name.span⟩ (some fty)
          expectTy pv.ty fty name.span
          return coerce pv fty
      let selfName : Option Ident := match p.segments with
        | [n] => if n.text == "Self" then some n else none
        | _ => none
      let this : Option (Nat × Ident) ← match selfName with
        | some n => do
          let some (.def_ id) := (← get).body.owner
            | err p.span "`Self` is the type of an `impl`, and this isn't in one"
          pure (some (id, n))
        | none => pure none
      let named : Option (Nat × Ident) ← match this with
        | some f => pure (some f)
        | none => do
          match ← scopedPath p with
          | (u, [n]) =>
            let key := (← get).units[u]!.pre ++ n.text
            if (← get).genericStructs.contains key then
              if !targs.isEmpty then
                match ← instGenericAt depth key targs p.span with
                | .def_ id => pure (some (id, n))
                | _ => pure none
              else
                let origin : Option Nat ← match want with
                  | some (.def_ id) => pure (if ((← get).monoOrigin.get? id).map (·.1) == some key then some id else none)
                  | _ => pure none
                match origin with
                | some id => pure (some (id, n))
                | none => err p.span s!"{pathText p} needs type arguments here: write `{pathText p}::<..> \{ .. }`"
            else
              unless targs.isEmpty do err span "type arguments on a struct literal are outside the Lean surface checker"
              match (← get).names.get? key with
              | some (.def_ id) => pure (some (id, n))
              | _ => pure none
          | _ => pure none
      if let some (id, name) := named then
        if let .struct decls := (← defOf id).kind then
          let mut given : List String := []
          for (f, v) in fields do
            let some d := decls.find? (·.name == f.text) | do
              if (← derivedField id f.text).isSome then
                err f.span s!"{f.text} is derived from {name.text}'s other fields, so a struct doesn't give it"
              err f.span s!"{name.text} has no field {f.text}"
            if given.contains f.text then err f.span s!"field {f.text} is given twice"
            let _ ← valueOf f v d.ty
            given := f.text :: given
          if let some b := base then
            let _ ← expr b (some (.def_ id))
            return { ty := .def_ id }
          if let some d := decls.find? (!given.contains ·.name) then
            err span s!"{name.text} needs field {d.name}, or `..base` for the rest: `{name.text} \{ ..base, f: e }`"
          return { ty := .def_ id }
      let some (vt, i) ← resolveCtor p want | err p.span s!"there's no struct or constructor {pathText p}"
      if base.isSome then err span "`..base` is for structs, not constructors"
      let c := ((← variantCtors vt).getD [])[i]!
      let mut given : List String := []
      for (f, v) in fields do
        let some d := c.fields.find? (·.name == f.text) | err f.span s!"{c.name} has no field {f.text}"
        if given.contains f.text then err f.span s!"field {f.text} is given twice"
        let _ ← valueOf f v d.ty
        given := f.text :: given
      if let some d := c.fields.find? (!given.contains ·.name) then
        err span s!"{c.name} needs field {d.name}"
      -- Reusing the inferred type as an expectation can resolve a different name.
      noteRes p.span (.ctor vt i)
      return { ty := vt }

/-- `call_args`. -/
def callArgsAt (depth : Nat) (args : List Arg) (params : List Ty) (name : String) (span : Span) : M (List V) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      positional args
      if args.length != params.length then
        err span s!"{name} takes {params.length} arguments, not {args.length}"
      (args.zip params).mapM fun (.mk _ v, t) => expr v (some t)

/-- `call_expr`. -/
def callExprAt (depth : Nat) (callee : Expr) (args : List Arg) (want : Option Ty) (span : Span) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      if let .genericPath p targs (some mem) := callee.k then
        let key ← qualify p
        let label := s!"{pathText p}::<..>::{mem.text}"
        if (← get).genericTypes.contains key then
          let vt ← instGenericAt depth key targs callee.sp
          let some cs ← variantCtors vt | err callee.sp s!"{pathText p} is not a variant type"
          let some i := cs.findIdx? (·.name == mem.text) | err mem.span s!"{pathText p} has no constructor {mem.text}"
          let _ ← callArgs args (cs[i]!.fields.map (·.ty)) cs[i]!.name span
          noteRes p.span (.ctor vt i)
          return { ty := vt }
        if (← get).genericStructs.contains key then
          let .def_ id ← instGenericAt depth key targs callee.sp | err callee.sp s!"there's no function {label}"
          ensureMonoAt depth id
          let k := s!"{(← defOf id).name}::{mem.text}"
          match (← get).callables.get? k with
          | some (.fn params ret) =>
            let _ ← callArgs args params label span
            addRef k
            noteRes p.span (.fn k)
            return { ty := ret }
          | some (.action ..) => err span s!"{label} is an action: it takes a step, in an action"
          | _ => err callee.sp s!"there's no function {label}"
        err callee.sp s!"there's no generic type or trait {pathText p}"
      let .path p := callee.k | err callee.sp "only a named function can be called"
      let text := pathText p
      if (text == "Rational::new" || text == "Rational::from_int") &&
          ((← unit).uses.lookup "Rational").isNone && (← scalarType? "Rational") == some .rational then
        let params := if text == "Rational::new" then [Ty.int, .int] else [.int]
        let _ ← callArgs args params text span
        return { ty := .rational }
      match text with
      | "maps" =>
        positional args
        let [.mk _ ks, .mk _ vs] := args | err span "maps takes a set of keys and a set of values"
        let kv ← expr ks none
        let vv ← expr vs none
        match kv.ty, vv.ty with
        | .set k, .set v => return { ty := .set (.map k v) }
        | _, _ => err span "maps takes a set of keys and a set of values"
      | "enabled" =>
        positional args
        let [.mk _ a] := args | err span "enabled takes one action call"
        let some c ← actionCall a | err a.sp "enabled takes an action call: `enabled(self.step(p))`"
        addRef c.key
        return { ty := .bool }
      | "steps_to" =>
        positional args
        let [.mk _ c, .mk _ target] := args | err span "steps_to takes an action call and a state"
        let some call ← actionCall c | err c.sp "steps_to takes an action call: `steps_to(self.step(p), next)`"
        let tv ← expr target (some call.state)
        expectTy tv.ty call.state target.sp
        addRef call.key
        return { ty := .bool }
      | "one_of" => err span "one_of chooses in an action: `let x = one_of(s);`"
      | "always" | "eventually" | "leads_to" | "weakly_fair" | "strongly_fair" =>
        err span s!"{text} makes a formula, in a function to `Temporal` or a model's fairness"
      | _ => pure ()
      let wantOption := match want with | some (.option _) => true | _ => false
      if (text == "Some" || text == "Option::Some") && !wantOption then
        positional args
        let [.mk _ a] := args | err span "Some takes one value"
        let v ← expr a none
        return { ty := .option v.ty }
      let key ← qualify p
      if !(← get).callables.contains key then
        if let some (vt, i) ← resolveCtor p want then
          let c := ((← variantCtors vt).getD [])[i]!
          let _ ← callArgs args (c.fields.map (·.ty)) c.name span
          noteRes p.span (.ctor vt i)
          return { ty := vt }
      match (← get).callables.get? key with
      | some (.fn params ret) =>
        let _ ← callArgs args params text span
        addRef key
        noteRes p.span (.fn key)
        return { ty := ret, plain := (← get).plainReturns.getD key .none }
      | some (.action ..) => err span s!"{text} is an action: it takes a step, in an action"
      | some (.formula ..) => err span s!"{text} is a formula, for a model's properties or fairness"
      | none => err p.span s!"there's no function {text}"

/-- The name `Type::Def` has in `lower.rs`, where an `Option` is a def too. -/
def defKey?At (depth : Nat) (t : Ty) : M (Option String) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      match t with
      | .def_ id => return some (← defOf id).name
      | .option _ => return some (← showTy t)
      | _ => return none

/-- `method_expr`. -/
def methodExprAt (depth : Nat) (recv : Expr) (m : Ident) (args : List Arg) (span : Span) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let r ← expr recv none
      let name := m.text
      if let some dn ← defKey? r.ty then
        if let .def_ id := r.ty then ensureMonoAt depth id
        let key ← methodKey dn name r
        match (← get).callables.get? key with
        | some (.fn params ret) =>
          if params.head? == some r.ty then
            let _ ← callArgs args params.tail key span
            addRef key
            noteRes m.span (.fn key)
            return { ty := ret, plain := (← get).plainReturns.getD key .none }
          err m.span s!"{← showQ r.ty} has no method {name}"
        | some (.action ..) =>
          err span s!"{key} is an action: it takes a step, in an action, `enabled(..)` or `steps_to(..)`"
        | _ =>
          if let some k ← pureMethodAt depth r.ty name then
            if let some v ← selfCallAt depth r m k args span then return v
          err m.span s!"{← showQ r.ty} has no method {name}"
      let builtin (params : List Ty) (ret : Ty) : M V := do
        let _ ← callArgs args params name span
        return { ty := ret }
      -- `bitvec_method`.
      let fixed := isBv r.ty
      if fixed || isInt r.ty then
        let cast := if name.startsWith "to_" then bvType? (name.drop 3).toString else none
        if let some t := cast then return ← builtin [] t
        if fixed && name == "to_int" then return ← builtin [] .int
        if fixed && (bvModifier name).isSome then return ← builtin [r.ty] r.ty
        if fixed then err m.span s!"{← showQ r.ty} has no method {name}"
      if (← get).staticOnly then
        if isInt r.ty && name == "to_rational" then return ← builtin [] .rational
        if name == "closure" || name == "reachable" then
          if let .set (.tuple [a, b]) := r.ty then
            expectTy b a m.span
            if name == "closure" then return ← builtin [] r.ty
            positional args
            let [.mk _ start] := args | err span "reachable takes a starting node or set of nodes"
            let hint := match start.k with | .set [] => some (Ty.set a) | _ => none
            let sv ← expr start hint
            unless compatible sv.ty (.set a) do expectTy sv.ty a start.sp
            return { ty := .set a }
      match r.ty, name with
      | .rational, "floor" => builtin [] .int
      | .float _, "is_nan" | .float _, "is_infinite" => builtin [] .bool
      | .str, "chars" => builtin [] (.seq .char)
      | .set _, "len" | .map .., "len" | .seq _, "len" => builtin [] .int
      | .set _, "is_empty" | .map .., "is_empty" | .seq _, "is_empty" => builtin [] .bool
      | .set _, "subsets" => builtin [] (.set r.ty)
      | .set inner, "flatten" => match inner with
        | .set _ => builtin [] inner
        | _ => err m.span "flatten is for a set of sets"
      | .set inner, "min" | .set inner, "max" =>
        if isInt inner then builtin [] (if inner == .nat then inner else .int)
        else err m.span s!"{← showQ r.ty} has no method {name}"
      | .int, "to_nat" | .range .., "to_nat" => builtin [] .nat
      | .map k _, "keys" => builtin [] (.set k)
      | .map k _, "contains_key" => builtin [probeTy k] .bool
      | .map k _, "remove" => builtin [probeTy k] r.ty
      | .map k v, "update" => builtin [k, v] r.ty
      | .seq t, "update" => builtin [.int, t] r.ty
      | .seq t, "push" => builtin [t] r.ty
      | .seq t, "head" => builtin [] t
      | .seq _, "tail" => builtin [] r.ty
      | .seq _, "slice" => builtin [.int, .int] r.ty
      | .seq t, "elements" => builtin [] (.set t)
      | _, _ =>
        if let some k ← pureMethodAt depth r.ty name then
          if let some v ← selfCallAt depth r m k args span then return v
        err m.span s!"{← showQ r.ty} has no method {name}"

/-- `binary`. -/
def binaryAt (depth : Nat) (op : BinaryOp) (lhs rhs : Expr) (want : Option Ty) (span : Span) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let lhsSame := match lhs.k with | .binary op2 _ _ => op2 == op | _ => false
      match op with
      | .and | .or =>
        let (cur, tail) := chain op lhs rhs span
        let _ ← expr cur (some .bool)
        for (r, _) in tail do let _ ← expr r (some .bool)
        return { ty := .bool }
      | .add | .mul | .div | .rem =>
        if lhsSame then
          let (cur, tail) := chain op lhs rhs span
          let mut acc ← expr cur none
          let operand ← if isBv acc.ty || isDecimal acc.ty then pure acc.ty else do
            expectTy acc.ty .int cur.sp
            pure Ty.int
          for (r, s) in tail do
            let rv ← expr r (some operand)
            acc ← binaryValues op acc rv s
          return acc
        else defaultBinary op lhs rhs want span
      | .sub | .union | .intersect | .concat =>
        if lhsSame then typedChain op lhs rhs want span
        else defaultBinary op lhs rhs want span
      | .implies =>
        let _ ← expr lhs (some .bool)
        let _ ← expr rhs (some .bool)
        return { ty := .bool }
      | .in_ =>
        if literalSet rhs then
          -- `x in {1, 8}`: literals take `x`'s fixed-width type, else they are `Int`s.
          let l ← exprInner lhs (some (probeTy .int))
          let elem ← if isBv l.ty then pure l.ty else do
            let _ ← expectedV lhs l (some (probeTy .int))
            pure Ty.int
          let _ ← expr rhs (some (.set elem))
        else if ← needsContext rhs then
          let l ← expr lhs none
          let _ ← expr rhs (some (.set l.ty))
        else
          let r ← expr rhs none
          let .set elem := r.ty | err rhs.sp s!"`in` takes a set, not a {← showQ r.ty}"
          let _ ← expr lhs (some (probeTy elem))
        return { ty := .bool }
      | _ => defaultBinary op lhs rhs want span

def defaultBinaryAt (depth : Nat) (op : BinaryOp) (lhs rhs : Expr) (want : Option Ty) (span : Span) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let keeps := (match op with | .union | .intersect | .sub | .concat => true | _ => false)
        && (want.map isSetOrSeq).getD false
      let (l, r) ← if keeps then do
          let l ← expr lhs (want.map (operandTy op))
          let r ← expr rhs (some (operandTy op l.ty))
          pure (l, r)
        else pair lhs rhs
      binaryValues op l r span

/-- `typed_chain`: a left-nested `-`, `|`, `&` or `++` chain. -/
def typedChainAt (depth : Nat) (op : BinaryOp) (lhs rhs : Expr) (want : Option Ty) (span : Span) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let keeps := (want.map isSetOrSeq).getD false
      let (cur, tail) := chain op lhs rhs span
      let (firstRhs, firstSpan) := tail.head!
      let (l, r) ← if keeps then do
          let l ← expr cur (want.map (operandTy op))
          let r ← expr firstRhs (some (operandTy op l.ty))
          pure (l, r)
        else pair cur firstRhs
      let mut acc ← binaryValues op l r firstSpan
      for (rAst, s) in tail.tail do
        let (l, r) ← if keeps then do
            let r ← expr rAst (some (operandTy op acc.ty))
            pure (acc, r)
          else pairRhs acc rAst
        acc ← binaryValues op l r s
      return acc

/-- `binary_values` and `resolve_binary_op`. -/
def binaryValuesAt (depth : Nat) (op : BinaryOp) (l r : V) (span : Span) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      if isBv l.ty then
        if let some cmp := bvBinary op then return { ty := if cmp then .bool else l.ty }
      if isDecimal l.ty then
        match op with
        | .add | .sub | .mul | .div => return { ty := l.ty }
        | .rem => if let .float _ := l.ty then return { ty := l.ty }
        | .lt | .le | .gt | .ge => return { ty := .bool }
        | _ => pure ()
      let failOp : M Ty := do err span s!"`{opText op}` doesn't apply to a {← showQ l.ty}"
      let numeric := isInt l.ty
      let isSet := match l.ty with | .set _ => true | _ => false
      let isSeq := match l.ty with | .seq _ => true | _ => false
      let t ← match op with
        | .eq | .ne => pure Ty.bool
        | .le => if isSet || numeric then pure Ty.bool else failOp
        | .lt | .gt | .ge => if numeric then pure Ty.bool else failOp
        | .sub => if isSet then pure l.ty else if numeric then pure Ty.int else failOp
        | .union | .intersect => if isSet then pure l.ty else failOp
        | .concat => if isSeq then pure l.ty else failOp
        | .add | .mul | .div | .rem => if numeric then pure Ty.int else failOp
        | _ => failOp
      if isInt t then return { ty := arithmeticTy op l r }
      if (op == .union || op == .concat) && l.ty != r.ty then return { ty := siblingTy t }
      return { ty := t }

/-- `pair`: two operands of one type, the one that says its type first. -/
def pairAt (depth : Nat) (lhs rhs : Expr) : M (V × V) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      if untypedLiteral lhs && !untypedLiteral rhs && !(← needsContext rhs) then
        -- `0 == x`: a literal on the left takes a fixed-width type from the right.
        let r ← expr rhs none
        if isBv r.ty then return (← expr lhs (some r.ty), r)
        let l ← expr lhs none
        return ← pairCheckedV l r rhs.sp
      if (← needsContext lhs) && !(← needsContext rhs) then
        let r ← expr rhs none
        let l ← expr lhs (some r.ty)
        return (l, r)
      let l ← expr lhs none
      pairRhs l rhs

/-- `pair_rhs`. -/
def pairRhsAt (depth : Nat) (l : V) (rhs : Expr) : M (V × V) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let context := siblingTy l.ty
      let r ← exprInner rhs (some context)
      pairCheckedV l r rhs.sp

/-- `if_expr` and `lower_if_branches`. -/
def ifExprAt (depth : Nat) (root : Expr) (want : Option Ty) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let mut branches : Array (Expr × Block) := #[]
      -- The `else if`s of the chain: they have the chain's type.
      let mut nested : Array Span := #[]
      let mut cur := root
      let mut loopDone := false
      for _ in [0:checkDepth] do
        match cur.k with
        | .if_ c t o =>
          let some o := o | err cur.sp "an `if` that has a value needs an `else`"
          if !branches.isEmpty then nested := nested.push cur.sp
          branches := branches.push (c, t)
          cur := o
        | _ => do loopDone := true; break
      unless loopDone do throw { span := default, msg := "check: a loop ran past checkDepth rounds" }
      let finalElse := match cur.k with
        | .block (.mk [] t _) => t
        | _ => cur
      let tail (b : Block) : Expr := match b with | .mk _ t _ => t
      let mut t := want
      let mut first : Option Ty := none
      let mut thens : Array (Option V) := branches.map fun _ => none
      let mut elseV : Option V := none
      if t.isNone && (← needsContext (tail branches[0]!.2)) then
        let idx ← (List.range branches.size).findM? fun i => do return !(← needsContext (tail branches[i]!.2))
        match idx with
        | some i =>
          let v ← block branches[i]!.2 none
          first := some v.ty; t := some (siblingTy v.ty); thens := thens.set! i (some v)
        | none =>
          if !(← needsContext finalElse) then
            let v ← expr finalElse none
            first := some v.ty; t := some (siblingTy v.ty); elseV := some v
      for i in List.range branches.size do
        let _ ← expr branches[i]!.1 (some .bool)
        if thens[i]!.isNone then
          let v ← block branches[i]!.2 t
          if t.isNone then first := some v.ty; t := some (siblingTy v.ty)
          thens := thens.set! i (some v)
      let mut acc ← match elseV with
        | some v => pure v
        | none => expr finalElse t
      let mut vs := thens.toList.filterMap id
      if let some f := first then
        let joined := joinSiblings f ((vs ++ [acc]).map (·.ty))
        vs := vs.map (coerce · joined)
        acc := coerce acc joined
      let mut outTy := vs.head!.ty
      for b in vs ++ [acc] do
        if b.ty != outTy && isInt outTy && isInt b.ty then outTy := .int
      if (← get).record then
        for sp in nested do
          let s ← get
          if s.inMono || s.synthetic then
            if let some k := s.within then
              set { s with monoTy := s.monoTy.insertIfNew (k, s.cur, sp.lo, sp.hi) outTy,
                           typeClash := s.afterType .expression (some k) sp outTy }
          else
            set { s with tyAt := s.tyAt.insert (s.cur, sp.lo, sp.hi) outTy,
                         typeClash := s.afterType .expression none sp outTy }
      return { ty := outTy, plain := vs.head!.plain }

/-- `block`: a block as an expression, in its own scope. -/
def blockAt (depth : Nat) (b : Block) (want : Option Ty) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    scope do
      let .mk stmts tail _ := b
      for s in stmts do
        match s with
        | .require _ sp | .requireLet _ _ sp =>
          err sp "`require` is a guard of an action; a function has no guards"
        | .let_ p t v _ =>
          let w ← t.mapM ty
          let vv ← expr v w
          letPattern p vv.ty vv.plain
      let v ← expr tail want
      -- `with_lets` wraps the value in `Let`s, so it is no longer a literal.
      return if stmts.isEmpty then v else { ty := v.ty, plain := v.plain }

/-- `let_pattern`: a name, or a tuple of names. -/
def letPatternAt (depth : Nat) (p : Pattern) (t : Ty) (plain : Opaque) : M Unit :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      match p with
      | .mk (.path q) _ =>
        if q.segments.length == 1 then bind (pathText q) t plain
        else bad p.sp "a `let` binds a name or a tuple of names; use `match` for the rest"
      | .mk .wild _ => bind "_" t
      | .mk (.tuple items) sp =>
        let some ts := tupleTys? t | err sp s!"this pattern is a tuple, and the value is a {← showQ t}"
        if ts.length != items.length then err sp s!"the tuple has {ts.length} components"
        bind "(tuple)" t
        for (i, it) in items.zip ts, idx in [:items.length] do
          letPattern i it (plain.component idx)
      | .mk (.named path fields rest) sp =>
        unless (← get).structLets do bad sp "unsupported struct patterns in let bindings"
        let .none := plain | err sp "cannot destructure an opaque value"
        let some (id, fs) ← structFields t | err sp "expected a struct in a struct let pattern"
        for (_, sub, ft) in ← structPattern id fs path fields rest sp do
          letPattern sub ft .none
      | _ => bad p.sp "a `let` binds a name or a tuple of names; use `match` for the rest"

/-- `domain_want`: a binder's domain, as its elements' type. -/
def domainWantAt (depth : Nat) (d : Domain) (elemWant : Option Ty) : M Ty :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      match d with
      | .in_ s => valueDomain s elemWant false
      | .type te =>
        let t ← ty te
        if isBv t then err te.sp "cannot enumerate the full fixed-width type; supply a finite set with `x in s`"
        unless ← finite t do bad te.sp s!"{← showQ t} has infinitely many values; bind `x in s` instead"
        return t

/-- `value_domain`: `x in e`, a set, or with `seq` also a sequence. -/
def valueDomainAt (depth : Nat) (s : Expr) (elemWant : Option Ty) (seq : Bool) : M Ty :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let v ← expr s (if seq then none else elemWant.map .set)
      match v.ty with
      | .set e => return e
      | .seq e =>
        if seq then return e
        else err s.sp s!"`in` takes a set here, not a {← showQ v.ty}; only `sum` and `[.. for ..]` go through a sequence's elements (use `s.elements()` for its set)"
      | t => err s.sp s!"`in` takes a set, not a {← showQ t}"

/-- `binders_over`: binders, each in scope for the next, as their types and the names of the
tuple parts they take apart. Call inside a `scope`. -/
def bindersAt (depth : Nat) (bs : List Binder) (seq : Bool) : M (List Ty × List String) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let mut tys : List Ty := []
      let mut parts : List String := []
      for .mk pat dom _ in bs do
        let t ← match dom with
          | .in_ s => valueDomain s none seq
          | d => domainWant d none
        notePat pat.sp t
        if let .in_ s := dom then
          if (namesIn s).any parts.contains then
            err pat.sp "this binder's domain uses a part of a tuple an earlier binder takes apart; bind that tuple by name"
        match pat with
        | .mk (.path p) _ =>
          if p.segments.length == 1 then bind (pathText p) t
          else err pat.sp "a binder is a name or a tuple of names"
        | .mk (.tuple _) _ =>
          bind "(tuple)" t
          letPattern pat t .none
          parts := parts ++ patternNames pat
        | _ => err pat.sp "a binder is a name or a tuple of names"
        tys := tys ++ [t]
      return (tys, parts)

/-- `names`: binders that are names. -/
def namesAt (depth : Nat) (bs : List Binder) (whose : String) : M (List Ty) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let (tys, parts) ← binders bs false
      unless parts.isEmpty do
        let sp := (bs.find? fun (.mk p _ _) => match p with | .mk (.tuple _) _ => true | _ => false).map
          (fun (.mk p _ _) => p.sp)
        bad (sp.getD default) s!"{whose} binder is a name"
      return tys

/-- `map_of`. -/
def mapOfAt (depth : Nat) (key value : Expr) (bs : List Binder) (want : Option Ty) (span : Span) : M V :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let (kw, vw) := match want with | some (.map k v) => (some k, some v) | _ => (none, none)
      if let [.mk (.mk (.path bp) psp) dom _] := bs then
        if let .path kp := key.k then
          if kp.segments.length == 1 && pathText kp == pathText bp then
            return ← scope do
              let kt ← domainWant dom kw
              notePat psp kt
              bind (pathText kp) kt
              let v ← expr value vw
              return { ty := .map kt v.ty }
      let bound := bs.flatMap fun (.mk p _ _) => patternNames p
      let keyNames : Option (List String) := match key.k with
        | .tuple items => items.mapM fun i => match i.k with
          | .path p => if p.segments.length == 1 then some (pathText p) else none
          | _ => none
        | _ => none
      let some names := keyNames.filter (· == bound) |
        err key.sp "a map comprehension's key is its binder, `{ k -> v for k in s }`, or its binders' names in a tuple, `{ (a, b) -> v for a: A, b: B }`"
      scope do
        let kt ← scope do
          let _ ← binders bs false
          return (← expr key none).ty
        let some pts := tupleTys? kt | err key.sp "internal: a tuple of names lowers to a tuple"
        bind "(key)" kt
        for (n, t) in names.zip pts do bind n t
        let v ← expr value vw
        return { ty := .map kt v.ty }

-- ### Patterns

/-- `pattern`: a pattern against a type, binding its names, or with `bound` checking that it
binds the same names, with the same types, as the first alternative of an or-pattern. -/
def patternAt (depth : Nat) (p : Pattern) (t : Ty) (bound : Option (List (String × Ty))) : M IPat :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      let span := p.sp
      let bindName (name : String) : M IPat := do
        match bound with
        | some m => match m.lookup name with
          | some bt =>
            if bt == t then bind name t; return .bind
            else err span s!"every alternative must bind {name}, with one type"
          | none => err span s!"every alternative must bind {name}, with one type"
        | none => bind name t; return .bind
      match p with
      | .mk .wild _ => return .wild
      | .mk (.int n) _ =>
        if (← bvWant n (some t) span).isSome then return .bv
        unless isInt t do bad span s!"expected a {← showQ t} pattern, found a number"
        return .int
      | .mk (.bitVec raw) _ =>
        let some lt := bvLiteral? raw | err span "expected a fixed-width integer type (u8..u64 or i8..i64)"
        expectTy lt t span
        return .bv
      | .mk (.bool b) _ => expectTy .bool t span; return .bool b
      | .mk (.path path) _ =>
        let ctor ← if (← variantCtors t).isSome then
            tryCatch (resolveCtor path (some t)) fun _ => pure none
          else pure none
        if let some (vt, i) := ctor then
          let cs := (← variantCtors t).getD []
          if cs[i]?.isNone || vt != t then err span s!"{pathText path} isn't a {← showQ t}"
          unless cs[i]!.fields.isEmpty do
            bad span s!"{pathText path} has fields: `{pathText path}(..)` or `{pathText path} \{ .. }`"
          modify fun s => { s with patternRoles := s.observePattern span t (.ctor vt i) }
          return .ctor i []
        let firstUpper := path.segments.getLast?.any fun x => x.text.toList.head?.any isUpper
        if path.segments.length > 1 || (firstUpper && (← get).ctors.contains (pathText path)) then
          err span s!"{pathText path} isn't a constructor of {← showQ t}"
        modify fun s => { s with patternRoles := s.observePattern span t .binding }
        bindName (pathText path)
      | .mk (.positional path items) _ =>
        let some (vt, i) ← resolveCtor path (some t) | err span s!"there's no constructor {pathText path}"
        if vt != t then err span s!"{pathText path} isn't a {← showQ t}"
        let c := ((← variantCtors t).getD [])[i]!
        if c.fields.length != items.length then err span s!"{c.name} has {c.fields.length} fields"
        let subs ← (items.zip c.fields).mapM fun (it, f) => pattern it f.ty bound
        modify fun s => { s with patternRoles := s.observePattern span t (.ctor vt i) }
        return .ctor i subs
      | .mk (.named path fields rest) _ =>
        if let some (id, fs) ← structFields t then
          let mut parts := fs.toArray.map fun _ => IPat.wild
          for (j, sub, ft) in ← structPattern id fs path fields rest span do
            parts := parts.set! j (← pattern sub ft bound)
          return .tuple parts.toList
        let some (vt, i) ← resolveCtor path (some t) | err span s!"there's no constructor {pathText path}"
        if vt != t then err span s!"{pathText path} isn't a {← showQ t}"
        let c := ((← variantCtors t).getD [])[i]!
        let mut subs : Array (Option IPat) := c.fields.toArray.map fun _ => none
        for (f, sub) in fields do
          let some j := c.fields.findIdx? (·.name == f.text) | err f.span s!"{c.name} has no field {f.text}"
          if subs[j]!.isSome then err f.span s!"field {f.text} is matched twice"
          let ft := c.fields[j]!.ty
          let sp ← match sub with
            | some s => pattern s ft bound
            | none => pattern (.mk (.path ⟨[f], f.span⟩) f.span) ft bound
          subs := subs.set! j (some sp)
        if !rest then
          if let some j := (List.range subs.size).find? (subs[·]!.isNone) then
            err span s!"this pattern doesn't say field {c.fields[j]!.name}; add it or `..`"
        modify fun s => { s with patternRoles := s.observePattern span t (.ctor vt i) }
        return .ctor i (subs.toList.map (·.getD .wild))
      | .mk (.tuple items) _ =>
        let some ts := tupleTys? t | err span s!"expected a {← showQ t} pattern, found a tuple"
        if ts.length != items.length then err span s!"the tuple has {ts.length} components"
        return .tuple (← (items.zip ts).mapM fun (it, tt) => pattern it tt bound)
      | .mk (.or alts) _ =>
        -- Only the first branch exports its locals. Later branches bind in
        -- temporary scopes, so neither a sibling nor an outer local can
        -- fill a hole, even when the alternative is itself an or-pattern.
        let locals := fun (s : St) => s.body.scopes.head?.getD []
        let before := (locals (← get)).length
        let first ← pattern alts.head! t bound
        let sc := locals (← get)
        let new := (sc.take (sc.length - before)).map fun (n, t, _) => (n, t)
        for (name, _) in new do
          if new.countP (·.1 == name) > 1 then err span s!"alternative binds {name} twice"
        let mut out := [first]
        for alt in alts.tail do
          let next ← scope do
            let next ← pattern alt t (some new)
            let actual := locals (← get)
            for (name, _) in new do
              if actual.countP (·.1 == name) != 1 then
                err alt.sp s!"every alternative must bind {name}, with one type"
            return next
          out := out ++ [next]
        return .or out

-- ### Steps

/-- `action_call`: `e` as a call of an action. -/
def actionCallAt (depth : Nat) (e : Expr) : M (Option ActionCall) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      match e.k with
      | .method recv m args =>
        let r ← expr recv none
        let some dn ← defKey? r.ty | return none
        if let .def_ id := r.ty then ensureMonoAt depth id
        let key ← methodKey dn m.text r
        let some (.action params ret) := (← get).callables.get? key | return none
        if params.head? != some r.ty then
          err m.span s!"{key} doesn't take `self`; call it as `{key}(..)`"
        let _ ← callArgs args params.tail key e.sp
        noteRes m.span (.fn key)
        return some ⟨key, params, ret⟩
      | .call (.mk (.path p) _) args =>
        let key ← qualify p
        let some (.action params ret) := (← get).callables.get? key | return none
        let _ ← callArgs args params key e.sp
        noteRes p.span (.fn key)
        return some ⟨key, params, ret⟩
      | .call (.mk (.genericPath p targs (some mem)) csp) args =>
        let base ← qualify p
        unless (← get).genericStructs.contains base do return none
        let .def_ id ← instGenericAt depth base targs csp | return none
        ensureMonoAt depth id
        let key := s!"{(← defOf id).name}::{mem.text}"
        let some (.action params ret) := (← get).callables.get? key | return none
        let _ ← callArgs args params s!"{pathText p}::<..>::{mem.text}" e.sp
        noteRes p.span (.fn key)
        return some ⟨key, params, ret⟩
      | _ => return none

def stepBlockAt (depth : Nat) (b : Block) (state : Ty) : M Unit :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    scope do
      let .mk stmts tail _ := b
      for s in stmts do stepStmt s
      step tail state

/-- `lower_step_stmt`. -/
def stepStmtAt (depth : Nat) (s : Stmt) : M Unit :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      match s with
      | .require c _ => let _ ← expr c (some .bool)
      | .requireLet p v _ =>
        let sv ← expr v none
        let pv ← pattern p sv.ty none
        if (← missing sv.ty [pv]).isNone then
          err v.sp "this pattern matches every value, so it guards nothing; write `let`"
      | .let_ p t v span =>
        let want ← t.mapM ty
        if let .call (.mk (.path c) _) args := v.k then
          if pathText c == "one_of" then
            positional args
            let [.mk _ setE] := args | err span "one_of takes a set"
            let sv ← expr setE (want.map .set)
            let .set elem := sv.ty | err v.sp s!"one_of takes a set, not a {← showQ sv.ty}"
            let .mk (.path name) _ := p | err p.sp "one_of binds a name"
            bind (pathText name) elem
            return
        if let some call ← actionCall v then
          addStep call.key
          if let .mk (.path name) _ := p then
            bind (pathText name) call.state ((← get).plainReturns.getD call.key .none)
            return
          if (tupleTys? call.state).isNone then err p.sp "a step binds a name"
          bind "(step)" call.state
          letPattern p call.state ((← get).plainReturns.getD call.key .none)
          return
        let vv ← expr v want
        letPattern p vv.ty vv.plain

def stepBranchAt (depth : Nat) (e : Expr) (state : Ty) : M Unit :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      match e.k with
      | .block b => stepBlock b state
      | _ => step e state

/-- `step_inner`: the step `e` takes, a state, an action call, or a choice of steps. -/
def stepAt (depth : Nat) (e : Expr) (state : Ty) : M Unit :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 =>
    let ty := tyAt depth
    let namedType := namedTypeAt depth
    let bareAliasStep := bareAliasStepAt depth
    let typeNamed := typeNamedAt depth
    let boundConst := boundConstAt depth
    let constTy := constTyAt depth
    let expr := exprAt depth
    let exprInner := exprInnerAt depth
    let exprBody := exprBodyAt depth
    let sameType := sameTypeAt depth
    let pathExpr := pathExprAt depth
    let resolveCtor := resolveCtorAt depth
    let structExpr := structExprAt depth
    let callArgs := callArgsAt depth
    let callExpr := callExprAt depth
    let defKey? := defKey?At depth
    let methodExpr := methodExprAt depth
    let binary := binaryAt depth
    let defaultBinary := defaultBinaryAt depth
    let typedChain := typedChainAt depth
    let binaryValues := binaryValuesAt depth
    let pair := pairAt depth
    let pairRhs := pairRhsAt depth
    let ifExpr := ifExprAt depth
    let block := blockAt depth
    let letPattern := letPatternAt depth
    let domainWant := domainWantAt depth
    let valueDomain := valueDomainAt depth
    let binders := bindersAt depth
    let names := namesAt depth
    let mapOf := mapOfAt depth
    let pattern := patternAt depth
    let actionCall := actionCallAt depth
    let stepBlock := stepBlockAt depth
    let stepStmt := stepStmtAt depth
    let stepBranch := stepBranchAt depth
    let step := stepAt depth
    do
      match e.k with
      | .random name s outcome =>
        let elem ← valueDomain s none false
        scope do
          bind name.text elem
          let _ ← block outcome (some state)
      | .any bs body => scope do
        let _ ← binders bs false
        match body with
        | .arms xs => for x in xs do stepBranch x state
        | .block b => stepBlock b state
      | .quant .all .. =>
        err e.sp "`all` is a Boolean quantifier, not a step; to take a step for each binding write `any x: T { .. }`"
      | .quant .exists_ .. =>
        err e.sp "`exists` is a Boolean quantifier, not a step; to take a step for each binding write `any x: T { .. }`"
      | .if_ .. =>
        let mut cur := e
        let mut loopDone := false
        for _ in [0:checkDepth] do
          match cur.k with
          | .if_ c t o =>
            let _ ← expr c (some .bool)
            stepBlock t state
            let some o := o | err cur.sp "an action's `if` needs an `else`; for a guard, write `require`"
            cur := o
          | _ => do loopDone := true; break
        unless loopDone do throw { span := default, msg := "check: a loop ran past checkDepth rounds" }
        stepBranch cur state
      | .match_ s arms =>
        let sv ← expr s none
        let mut pats : List IPat := []
        for .mk p body _ in arms do
          let pv ← scope do
            let pv ← pattern p sv.ty none
            stepBranch body state
            return pv
          pats := pats ++ [pv]
        exhaustive sv.ty pats e.sp
      | .block b => stepBlock b state
      | _ =>
        if let some call ← actionCall e then
          expectTy call.state state e.sp
          addStep call.key
          return
        let _ ← expr e (some state)

-- ### Generics (`lower/generics.rs`) and impls on built-in types (`lower/pure_impls.rs`)

/-- `instantiate_generic_struct` and `instantiate_generic_type`: the instance of the generic
item `key` at the written type arguments. -/
def instGenericAt (depth : Nat) (key : String) (args : List TypeExpr) (span : Span) : M Ty :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 => do
    let s ← get
    let (name, params) ← match s.genericStructs.get? key, s.genericTypes.get? key with
      | some (i, _), _ => pure (i.name.text, i.typeParams)
      | none, some (i, _) => pure (i.name.text, i.typeParams)
      | none, none => err span s!"there's no type {key}"
    if args.length != params.length then
      err span s!"{name} takes {params.length} type arguments, not {args.length}"
    let tys ← args.mapM (tyAt depth)
    instTysAt depth key tys span

/-- An instance at type arguments already lowered: cached, named as `lower.rs` mangles it
(`Lww<Bool>`), a new `def_` for a struct or a variant, the target's type for an alias. -/
def instTysAt (depth : Nat) (key : String) (tys : List Ty) (span : Span) : M Ty :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 => do
    if let some t := (← get).monoTypes.lookup (key, tys) then return t
    let shown ← tys.mapM showTy
    let mangled := if tys.isEmpty then key else s!"{key}<{", ".intercalate shown}>"
    let newDef (unit : Nat) (kind : DefKind) : M Nat := do
      let id := (← get).types.size
      modify fun s => { s with
        types := s.types.push ⟨mangled, kind⟩
        typeUnits := s.typeUnits.push unit
        monoTypes := ((key, tys), .def_ id) :: s.monoTypes
        monoOrigin := s.monoOrigin.insert id (key, tys) }
      return id
    let setKind (id : Nat) (k : DefKind) : M Unit :=
      modify fun s => { s with types := s.types.modify id fun d => { d with kind := k } }
    let fieldsOf (decls : List FieldDecl) : M (List Field) := do
      let mut out : List Field := []
      for d in decls do
        if out.any (·.name == d.name.text) then err d.name.span s!"field {d.name.text} is declared twice"
        out := out ++ [⟨d.name.text, ← tyAt depth d.ty⟩]
      return out
    if let some (item, u) := (← get).genericStructs.get? key then
      let sub := (item.typeParams.map (·.text)).zip tys
      let id ← newDef u (.struct [])
      let fs ← inDeclaration u sub (fieldsOf item.fields)
      setKind id (.struct fs)
      return .def_ id
    let some (item, u) := (← get).genericTypes.get? key | err span s!"there's no type {key}"
    let sub := (item.typeParams.map (·.text)).zip tys
    match item.def_ with
    | .alias target =>
      if (← get).monoStack.contains (key, tys) then
        err span s!"type {item.name.text} is defined in terms of itself"
      modify fun s => { s with monoStack := (key, tys) :: s.monoStack }
      let t ← inDeclaration u sub (tyAt depth target)
      modify fun s => { s with
        monoStack := s.monoStack.erase (key, tys)
        monoTypes := ((key, tys), t) :: s.monoTypes }
      return t
    | .variant decls =>
      let id ← newDef u (.variant [])
      let ctors ← inDeclaration u sub do
        let mut ctors : List Ctor := []
        for d in decls do
          if ctors.any (·.name == d.name.text) then
            err d.name.span s!"{item.name.text} has two constructors {d.name.text}"
          let fs ← match d.payload with
            | .none => pure []
            | .named fs => fieldsOf fs
            | .positional ts => (ts.zip (List.range ts.length)).mapM fun (te, j) => do
                return (⟨toString j, ← tyAt depth te⟩ : Field)
          ctors := ctors ++ [⟨d.name.text, fs⟩]
        return ctors
      setKind id (.variant ctors)
      return .def_ id
    | .atoms => err item.span "abstract types cannot have type parameters"

/-- `match_impl_head`'s pattern match: binds `params` so that the type `pat` is `t`, structurally
through `Set`, `Seq`, `Map`, `Option` and generic instances; a pattern without parameters is
lowered and compared. -/
def matchPatAt (depth : Nat) (u : Nat) (params : List String) (pat : TypeExpr) (t : Ty)
    (sub : List (String × Ty)) : M (Option (List (String × Ty))) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 => do
    if let .mk (.path p args) _ := pat then
      if let [h] := p.segments then
        if args.isEmpty && params.contains h.text then
          match sub.lookup h.text with
          | some prev => return if prev == t then some sub else none
          | none => return some (sub ++ [(h.text, t)])
        if mentions params checkDepth pat then
          let parts? : Option (List Ty) ← match h.text, t with
            | "Set", .set a => pure (some [a])
            | "Seq", .seq a => pure (some [a])
            | "Map", .map k v => pure (some [k, v])
            | "Option", .option a => pure (some [a])
            | _, .def_ id => do
              match (← get).monoOrigin.get? id with
              | some (base, tys) => pure (if base == (← inUnit u (q h.text)) then some tys else none)
              | none => pure none
            | _, _ => pure none
          let some parts := parts? | return none
          if parts.length != args.length then return none
          let mut s := sub
          for (a, pt) in args.zip parts do
            match ← matchPatAt depth u params a pt s with
            | some s' => s := s'
            | none => return none
          return some s
    -- Only earlier bindings of this impl are in scope. A caller may bind
    -- the name of an alias used here, and the first match is cached.
    let lowered ← inDeclaration u sub (tyAt depth pat)
    return if lowered == t then some sub else none

/-- `declare_mono_callable`: an instance method's signature, under the current substitution. -/
def declareMonoAt (depth : Nat) (key : String) (owner : Ty) (f : FnItem) : M Unit :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 => do
    let mut params : List Ty := []
    if f.selfParam.isSome then params := [owner]
    for p in f.params do
      let .mk _ pt _ := p
      params := params ++ [← tyAt depth pt]
    let ret ← tyAt depth f.ret
    let c : Callable := match f.kind with
      | .fn => .fn params ret
      | .action => .action params ret
    let cur := (← get).cur
    modify fun s => { s with callables := s.callables.insert key c, fnDefs := s.fnDefs.insert key (f, cur),
                             callableOrder := key :: s.callableOrder }

/-- Declares `imp`'s methods for `owner` under `sub` and queues their bodies (`stamp_impl`). -/
def stampImplAt (depth : Nat) (u : Nat) (imp : ImplItem) (owner : Ty) (sub : List (String × Ty)) : M Unit :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 => do
    let ownerName ← showTy owner
    inDeclaration u sub <| withSelfTy (some owner) do
      for f in imp.items do
        let key := s!"{ownerName}::{f.name.text}"
        if (← get).callables.contains key then err f.name.span s!"{key} is defined twice"
        declareMonoAt depth key owner f
        modify fun s => { s with pending := s.pending ++ [⟨u, owner, key, f, sub⟩] }

/-- `ensure_mono_impl`: the inherent impls of a generic struct's instance `id`, once. -/
def ensureMonoAt (depth : Nat) (id : Nat) : M Unit :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 => do
    if (← get).monoDone.contains id then return
    modify fun s => { s with monoDone := id :: s.monoDone }
    let some (base, tys) := (← get).monoOrigin.get? id | return
    let some impls := (← get).genericImpls.get? base | return
    for (u, imp) in impls do
      let params := imp.typeParams.map (·.text)
      if imp.tyArgs.length != tys.length then continue
      let mut sub : Option (List (String × Ty)) := some []
      for (pat, t) in imp.tyArgs.zip tys do
        if let some s := sub then sub ← matchPatAt depth u params pat t s
      let some s := sub | continue
      if s.length != params.length then continue
      stampImplAt depth u imp (.def_ id) s

/-- `pure_method`'s lookup: the key of `t`'s method `name` from an impl on a built-in type or
an alias, stamped out for `t` on first use, or `none`. Bounds are not mirrored: an impl whose
bounds `t` misses applies here, so `check` accepts a superset. -/
def pureMethodAt (depth : Nat) (t : Ty) (name : String) : M (Option String) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 => do
    let key := s!"{← showTy t}::{name}"
    if (← get).callables.contains key then return some key
    for (u, imp) in (← get).builtinImpls do
      unless imp.items.any (·.name.text == name) do continue
      let params := imp.typeParams.map (·.text)
      let head : TypeExpr := .mk (.path ⟨[imp.ty], imp.ty.span⟩ imp.tyArgs) imp.ty.span
      let some s ← matchPatAt depth u params head t [] | continue
      if s.length != params.length then continue
      stampImplAt depth u imp t s
      return some key
    return none

/-- A method call `recv.name(args)` on `key`, a `fn` taking `self`. -/
def selfCallAt (depth : Nat) (r : V) (m : Ident) (key : String) (args : List Arg) (span : Span) : M (Option V) :=
  match depth with
  | 0 => throw { span := default, msg := "check: recursion deeper than checkDepth" }
  | depth + 1 => do
    let some (.fn params ret) := (← get).callables.get? key | return none
    if params.head? != some r.ty then return none
    let _ ← callArgsAt depth args params.tail key span
    addRef key
    noteRes m.span (.fn key)
    return some { ty := ret }

end

/-! The functions above at depth `checkDepth`. -/
def ty := tyAt checkDepth
def namedType := namedTypeAt checkDepth
def bareAliasStep := bareAliasStepAt checkDepth
def typeNamed := typeNamedAt checkDepth
def boundConst := boundConstAt checkDepth
def constTy := constTyAt checkDepth
def expr := exprAt checkDepth
def exprInner := exprInnerAt checkDepth
def exprBody := exprBodyAt checkDepth
def sameType := sameTypeAt checkDepth
def pathExpr := pathExprAt checkDepth
def resolveCtor := resolveCtorAt checkDepth
def structExpr := structExprAt checkDepth
def callArgs := callArgsAt checkDepth
def callExpr := callExprAt checkDepth
def defKey? := defKey?At checkDepth
def methodExpr := methodExprAt checkDepth
def binary := binaryAt checkDepth
def defaultBinary := defaultBinaryAt checkDepth
def typedChain := typedChainAt checkDepth
def binaryValues := binaryValuesAt checkDepth
def pair := pairAt checkDepth
def pairRhs := pairRhsAt checkDepth
def ifExpr := ifExprAt checkDepth
def block := blockAt checkDepth
def letPattern (p : Pattern) (t : Ty) := letPatternAt checkDepth p t .none
def domainWant := domainWantAt checkDepth
def valueDomain := valueDomainAt checkDepth
def binders := bindersAt checkDepth
def names := namesAt checkDepth
def mapOf := mapOfAt checkDepth
def pattern := patternAt checkDepth
def actionCall := actionCallAt checkDepth
def stepBlock := stepBlockAt checkDepth
def stepStmt := stepStmtAt checkDepth
def stepBranch := stepBranchAt checkDepth
def step := stepAt checkDepth
def instGeneric := instGenericAt checkDepth
def ensureMono := ensureMonoAt checkDepth

end Surface.Check
