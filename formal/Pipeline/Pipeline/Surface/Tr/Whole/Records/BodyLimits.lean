import Pipeline.Surface.Tr.Expr.Scalar
import Pipeline.Surface.Tr.Whole.Records.BodyDomains
import Pipeline.Surface.Tr.Whole.Records.BodyVisits

/-! # Experimental scan of recording-checked bodies (F0019, #440)

Follow the selected roots and the declarations they use. No target terms,
translator outcomes or strings from a failed translation enter this scan.
Fuel is a path budget. Each recursive edge spends the wrappers between
its two sites, independently of the other children. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
open _root_.Surface
open Pipeline.Surface.Front (CTy)

inductive Job where
  | value (e : Expr)
  | action (e : Expr)
  | block (step : Bool) (b : Block)

abbrev Visit := ScanCx → Nat → Job → Result

/-- Recover even a static method's Self from its committed checker entry.
Force the schedule only if this activation actually has an annotation.
Keep final nominal allocations, including instances created in the body. -/
private def callable (c : Cx) : ScanCx :=
  { c with source := Thunk.mk fun _ => do
      let start ← (BodyEntry.entryAt c.st c.key).toOption
      guard (start.cur == c.unit && start.within == some c.key)
      return { c.st with tySubst := start.tySubst, selfTy? := start.selfTy?,
                         within := start.within, inMono := start.inMono, synthetic := start.synthetic } }

private def value (go : Visit) : ValueVisit := fun c n e => go c n (.value e)

/-- Check an unsuffixed Int operand before applying its sign at the
recorded width. Ordinary Int overflow remains a runtime failure. -/
def fitsMagnitude (c : Cx) (s : Span) (i : Int) (neg : Bool) : Bool :=
  match bvAt c s with
  | none => true
  | some (sg,w) => TypedTLA.inI64b i && TypedTLA.inBvBounds sg w (if neg then -i else i)

/-- The scalar parser checks the suffix, separators and signed value.
No target term or translation result is needed. -/
def validLiteral (c : Cx) (s : Span) : ExprKind → Bool
  | .int i => fitsMagnitude c s i false
  | .unary .neg (.mk (.int i) _) => fitsMagnitude c s i true
  | .bitVec raw =>
    match bvAt c s with
    | some (sg,w) => (bvLitValue sg w raw).isOk
    | none => false
  | _ => true

def literalCheck (c : Cx) (s : Span) (k : ExprKind) : Result := do
  unless validLiteral c s k do stop c s .bitDigits "invalid fixed-width literal"

def immediateCheck (c : Cx) (e : Expr) : Result := do
  site c e.sp
  literalCheck c e.sp e.k

private def atType (go : Visit) (c : ScanCx) (fuel : Nat) (e : Expr) : Result := do
  budget c e.sp fuel "expected type"
  match typed c e.sp, e.k with
  | some (.bv ..), .int _ | some (.bv ..), .unary .neg (.mk (.int _) _) => immediateCheck c e
  | _, _ => value go c (fuel-1) e

-- At a known set-of-bitvectors layout, trAt sends a nonempty literal
-- straight to trListAt. Empty literals still need the ordinary type lookup.
private def atBitSet (go : Visit) (c : ScanCx) (fuel : Nat) (e : Expr) : Result := do
  let .set xs := e.k | return ← atType go c fuel e
  if xs.isEmpty then return ← atType go c fuel e
  budget c e.sp fuel "expected type"
  site c e.sp
  for (x,i) in xs.zipIdx do atType go c (fuel-2-i) x
  budget c e.sp (fuel-1-xs.length) "literal list"

private def dest (go : Visit) (c : ScanCx) (fuel : Nat) (t : CTy) (e : Expr) : Result := do
  if natNested t && (c.wantAtRec c.unit e.sp).isNone then
    if let some src := typed c e.sp then conversion c e.sp 64 src t
  atType go c (fuel-1) e

private def pathValue (go : Visit) (c : ScanCx) (n : Nat) (s : Span) (p : Path) : Result := do
  budget c p.span n "path"
  match ← resolution c p.span with
  | some (.const k) =>
    if c.consts.contains k then stop c p.span .constantCycle k
    let some d := c.st.consts.get? k | missing c p.span k
    let some v := d.value | missing c p.span s!"constant value {k}"
    let some t := typed c s | missing c s k
    let home := { c with unit := d.valueUnit, consts := k :: c.consts, source := Thunk.mk fun _ => some c.st }
    dest go home (n-1) t v
  | some (.local_ _) | some (.ctor ..) | some (.atom ..) => pure ()
  | _ => missing c p.span "value resolution"

/-- A forward declaration can gain fields after its literal was checked.
Use the completed row in declaration order. Shorthand supplies its name. -/
def firstMissingField (decl : List Check.Field) (fs : List (Ident × Option Expr)) :=
  decl.find? fun f => !fs.any (fun r => r.1.text == f.name)

private def record (go : Visit) (c : ScanCx) (n : Nat) (s : Span) (p : Path)
    (fs : List (Ident × Option Expr)) (base : Option Expr) : Result := do
  let some t := typed c s | missing c s "record type"
  if let .option _ := t then stop c s .optionStruct (Check.pathText p)
  let decl ← fields c t p
  budget c s n "record fields"
  for (x,v) in fs do
    let some f := decl.find? (·.name == x.text) | missing c x.span x.text
    match v with
    | some e => dest go c (n-1) f.ty e
    | none =>
      match ← resolution c x.span with
      | some (.const k) => stop c x.span .constantShorthand k
      | some (.atom ..) => stop c x.span .atomShorthand x.text
      | some (.local_ _) =>
        if natNested f.ty then
          let some src := typed c x.span | stop c x.span .nestedNatShorthand x.text
          conversion c x.span 64 src f.ty
      | some (.ctor ..) => budget c x.span (n-1) "constructor shorthand"
      | _ => missing c x.span "shorthand resolution"
  match base with
  | some b => atType go c n b
  | none =>
    if let some f := firstMissingField decl fs then stop c s .literalFields f.name

/-- A missing declaration alone is insufficient evidence of an intrinsic.
Check the receiver, method and arity against the ordinary checker rules. -/
private def intrinsic (t : CTy) (name : String) (arity : Nat) : Bool :=
  let cast := name.startsWith "to_" && (Check.bvType? (name.drop 3).toString).isSome
  match t, name, arity with
  | .bv .., "to_int", 0 => true
  | .bv .., _, 1 => (Check.bvModifier name).isSome
  | .int, "to_nat", 0 | .range .., "to_nat", 0 => true
  | .set _, "len", 0 | .set _, "is_empty", 0 | .set _, "subsets", 0
  | .set (.set _), "flatten", 0 => true
  | .set a, "min", 0 | .set a, "max", 0 => Check.isInt a
  | .map .., "len", 0 | .map .., "is_empty", 0 | .map .., "keys", 0
  | .map .., "contains_key", 1 | .map .., "remove", 1 | .map .., "update", 2
  | .seq _, "len", 0 | .seq _, "is_empty", 0 | .seq _, "head", 0 | .seq _, "tail", 0
  | .seq _, "elements", 0 | .seq _, "push", 1 | .seq _, "update", 2 | .seq _, "slice", 2 => true
  | _, _, 0 => (Check.isBv t || Check.isInt t) && cast
  | _, _, _ => false

/-- A lookup with no write can still inherit a declaration from another
occurrence. Check dispatch before classifying an action or following an edge. -/
private def dispatch (c : Cx) (e : Expr) (s : Span) : Except Problem (Option Check.Res) := do
  let r ← resolution c s
  if r.isSome then
    let implicit := match e.k with
      | .method x m args => (typed c x.sp).any (intrinsic · m.text args.length)
      | .field x f => match typed c x.sp with
        | some (.def_ i) => match c.st.types[i]? with
          | some { kind := .struct fs, .. } => fs.any (·.name == f.text)
          | _ => false
        | _ => false
      | .call (.mk (.path p) _) _ => ["maps","enabled","steps_to"].contains (Check.pathText p)
      | _ => false
    if implicit then stop c s .siteConflict "intrinsic or field inherited a resolution"
  return r

private def actionKey (c : Cx) (e : Expr) : Except Problem (Option String) := do
  let s ← match e.k with
    | .method _ m _ => pure m.span
    | .call (.mk (.path p) _) _ | .call (.mk (.genericPath p _ (some _)) _) _ => pure p.span
    | _ => return none
  let some (.fn k) ← dispatch c e s | return none
  let some (.action ..) := c.st.callables.get? k | return none
  return some k

/-- inlineFn.result checks an unmarked nested return after the body.
The caller's active stack does not determine the recording owner. -/
def checkReturn (a : Cx) (r : CTy) (body : Block) : Result := do
  let .mk _ tail _ := body
  if (a.wantAtRec a.unit tail.sp).isSome then return
  if natNested r then
    let some src := a.tyAtRec a.unit tail.sp | missing a tail.sp "return type"
    conversion a tail.sp 64 src r

/-- An active pure declaration still needs its first letRec body. Only
a signature installed around that body cuts a subsequent call. -/
private def invoke (go : Visit) (c : ScanCx) (n : Nat) (s : Span) (key : String)
    (recv : Option Expr) (args : List Arg) : Result := do
  budget c s n "inline call"
  let some (f,u) := c.st.fnDefs.get? key | missing c s key
  let (step,ps,r) ← match c.st.callables.get? key with
    | some (.fn ps r) => pure (false,ps,r)
    | some (.action ps r) => pure (true,ps,r)
    | _ => missing c s key
  if recv.isSome != f.selfParam.isSome then stop c s .receiverForm key
  let foreign := !step && recv.isSome && u != c.unit
  if foreign then
    match Front.lay c.st Front.layDepth r with
    | some .int | some .bool => if !args.isEmpty then stop c s .foreignMethod key
    | _ => stop c s .foreignMethod key
  if step && r == .nat then stop c s .natActionResult key
  for t in r :: ps do layout c s t
  -- Pure calls have already visited their receiver at the call site.
  if step then
    if let some a := recv then value go c (n-1) a
  let params := ps.drop f.selfParam.toList.length
  let (stack,recs) := if foreign then ([],[]) else (c.active,c.recs)
  let own := callable { Cx.forCall c.st u key f.name.text stack with recs, consts := c.consts }
  let installed := recs.lookup key
  if installed.isSome || stack.contains key then
    if step then stop c s .actionCycle key
    if r == .nat || ps.contains .nat then stop c s .natRecursion key
    if args.length != params.length || ps.length != f.params.length + f.selfParam.toList.length then
      stop c s .recursiveSignature key
    let some (ret :: ts) := (r :: ps).mapM (Front.lay c.st Front.layDepth)
      | stop c s .recursiveSignature key
    let packed := Front.tupTy ts
    -- The retry checks the receiver again at the smaller allowance.
    -- Both paths pack arguments in caller scope, outside the new signature.
    if installed.isNone then
      if let some a := recv then value go c (n-1) a
    for .mk _ a in args do atType go c (n-1) a
    if let some sig := installed then
      if sig != (packed,ret) then stop c s .recursiveSignature key
      return
    -- inlineFn, one unpack per formal (including self), unpack [] and trBlockAt.
    let body := { own with recs := (key,packed,ret) :: recs }
    return ← go body (n-3-ps.length) (.block false f.body)
  -- A derived field supplies only its receiver, even when the checker
  -- registered explicit parameters. Do not let zip discard a formal.
  if !step && args.length != params.length then stop c s .callArity key
  for ((.mk _ a,t),i) in (args.zip params).zipIdx do dest go c (n-2-i) t a
  if step then return ← go own (n-2-args.length) (.block true f.body)
  go own (n-2-args.length) (.block false f.body)
  checkReturn own r f.body

private def call (go : Visit) (c : ScanCx) (n : Nat) (e : Expr) (callee : Expr)
    (args : List Arg) : Result := do
  let p ← match callee.k with
    | .path p | .genericPath p _ (some _) => pure p
    | _ => missing c e.sp "callee path"
  match ← dispatch c e p.span with
  | some (.fn k) => invoke go c (n-1) p.span k none args
  | some (.ctor t i) =>
    let some k := (ctors c t)[i]? | missing c e.sp "constructor"
    for (.mk _ a,f) in args.zip k.fields do dest go c (n-2) f.ty a
  | _ =>
    match Check.pathText p, args with
    | "Option::Some", _ => stop c p.span .inferredQualifiedSome "Option::Some"
    | "Some", [.mk _ a] => atType go c (n-1) a
    | "enabled", [.mk _ a] => go c (n-1) (.action a)
    | "steps_to", [.mk _ a,.mk _ target] =>
      go c n (.action a)
      value go c (n-1) target
    | "maps", [.mk _ d,.mk _ r] => value go c (n-1) d; value go c (n-1) r
    | _, _ => stop c p.span .unclassifiedIntrinsic (Check.pathText p)

-- Only a wildcard or a binder covers the whole payload slot. A nullary
-- constructor is a test, even when an outer local has the same name.
private def flatChild (test : Path → Bool) : Pattern → Bool
  | .mk .wild _ => true
  | .mk (.path ⟨[x],_⟩) _ => !test ⟨[x],x.span⟩
  | _ => false

inductive FlatProbe where
  | selected
  | retry
  | exhausted (site : Span)

/-- None skips an unrelated constructor. Only a refused flat strategy
can retry sequentially. Running out of fuel ends the whole match. -/
def probePattern (name : String) (fields : List PatternField) :
    Nat → Pattern → Option FlatProbe
  | 0, p => some (.exhausted p.sp)
  | n+1, .mk k _ =>
    let hit (p : Path) := p.segments.getLast?.any (·.text == name)
    match k with
    | .wild => some .selected
    | .path p => if hit p then some .selected else none
    | .positional p ps =>
      if !hit p then none else
      let flat := ps.length == fields.length &&
        (ps.zip fields).all fun (q,field) => flatChild field.2 q
      some (if flat then .selected else .retry)
    | .named p fs _ =>
      if !hit p then none else
      let flat := fs.all fun (x,q) => (fields.lookup x.text).any fun test =>
        flatChild test (q.getD (.mk (.path ⟨[x],x.span⟩) x.span))
      some (if flat then .selected else .retry)
    | .or alts => alts.findSome? (probePattern name fields n)
    | _ => some .retry

def sequential (go : Visit) (c : ScanCx) (s : Span) (step : Bool) (t : CTy) :
    Nat → List Arm → Result
  | 0, _ => stop c s .bodyFuel "sequential arms"
  | _+1, [] => pure ()
  | n+1, .mk (.mk (.or alts) _) e sp :: rest =>
    sequential go c s step t n (alts.map (Arm.mk · e sp) ++ rest)
  | n+1, .mk p e _ :: rest => do
    pattern c false n t p
    if step then go c n (.action e) else atType go c n e
    match p with
    | .mk .wild _ => return
    | .mk (.path path) _ =>
      if path.segments.length ≤ 1 && (c.toCx.lookupCtor t path).isNone then return
    | _ => pure ()
    sequential go c s step t n rest

/-- A bound can be checked while a variant is still being declared.
Compare with the first recording, including the declaration and index.
Use the same specialized-then-ordinary lookup as the type recordings. -/
def roleAgrees (c : Cx) (s : Span) (t : CTy) (role : Check.PatternRole) : Bool :=
  let roles := c.st.patternRoles
  let seen := (roles.get? (some c.key,c.unit,s.lo,s.hi)).orElse fun _ =>
    roles.get? (none,c.unit,s.lo,s.hi)
  seen == some (t,role)

/-- Check every alternative in source order, including synthesized named
fields. Even a flat arm without a read of its binder can change meaning. -/
def replayPattern (c : Cx) : Nat → CTy → Pattern → Option Span
  | 0, _, q => some q.sp
  | d+1, t, .mk k s =>
    let payload (p : Path) (next : List Check.Field → Option Span) :=
      match c.lookupCtor t p with
      | none => some s
      | some (i,_,fs) => if roleAgrees c s t (.ctor t i) then next fs else some s
    match k with
    | .path p =>
      let role := match c.lookupCtor t p with
        | some (i,_,_) => Check.PatternRole.ctor t i
        | none => .binding
      if roleAgrees c s t role then none else some s
    | .positional p ps => payload p fun fs =>
      (ps.zip fs).findSome? fun (q,f) => replayPattern c d f.ty q
    | .named p ps _ =>
      -- A struct has no constructor decision of its own. Its children
      -- have the same explicit or shorthand visits as a named payload.
      let children (fs : List Check.Field) := ps.findSome? fun (x,v) =>
        match fs.find? (·.name == x.text) with
        | none => some x.span
        | some f => replayPattern c d f.ty (v.getD (.mk (.path ⟨[x],x.span⟩) x.span))
      match c.structFields t with
      | .ok fs => children fs
      | .error _ => payload p children
    | .tuple ps =>
      (ps.zip ((Check.tupleTys? t).getD [])).findSome? fun (q,u) => replayPattern c d u q
    | .or ps => ps.findSome? (replayPattern c d t)
    | .wild | .bool _ | .int _ | .bitVec _ => none

def replaySite (c : Cx) (t : CTy) (arms : List Arm) : Option Span :=
  arms.findSome? fun (.mk p _ _) => replayPattern c checkDepth t p

def matching (go : Visit) (c : ScanCx) (n : Nat) (step : Bool) (x : Expr)
    (arms : List Arm) : Result := do
  value go c n x
  let some t := typed c x.sp | missing c x.sp "scrutinee"
  if let some z := replaySite c.toCx t arms then
    return ← stop c z .patternReplay "pattern decision changed"
  let cs := ctors c t
  let retry := fun () => sequential go c x.sp step t n arms
  -- The same source names and checked field types drive both matchers.
  -- A whole-value binder selects ordered matching before any flat probe.
  if cs.isEmpty || !flatNames c.toCx t arms then return ← retry ()
  -- trArms spends one step before ctorArm. trMatchA has already spent it.
  let fuel := if step then n else n-1
  for k in cs do
    let fields := k.fields.map c.toCx.patternField
    let probe : Option (FlatProbe × Expr) :=
      arms.findSome? fun (.mk p e _) => (probePattern k.name fields fuel p).map (·,e)
    match probe with
    | none | some (.retry, _) => return ← retry ()
    | some (.exhausted sp, _) => stop c sp .bodyFuel "flat pattern"
    | some (.selected, e) =>
      if step then go c fuel (.action e) else atType go c fuel e

/-- Only a plain value let can recover bare Self from a recorded struct.
Choices and bound actions use unit-only replay even for that spelling. -/
private def replay (c : Cx) (choice : Bool) (te : TypeExpr) (v : Expr) : Option CTy := do
  if !choice then
    if let .mk (.path ⟨[x], _⟩ []) _ := te then
      if x.text == "Self" then
        if let some (.def_ i) := typed c v.sp then
          if let some {kind := .struct _, ..} := c.st.types[i]? then return .def_ i
  return (← ((Check.ty te).run { c.st with cur := c.unit }).toOption).1

private def annotation (c : ScanCx) (choice : Bool) (ann : Option TypeExpr) (v : Expr) :
    Except Problem (Option CTy) := do
  let some te := ann | return none
  -- Compare the two resolutions of this annotation. The RHS record may
  -- precede coercion, and distinct source types can have the same layout.
  let some source := c.source.get | stop c te.sp .annotationScope "missing declaration scope"
  let .ok (t,_) := (Check.ty te).run { source with cur := c.unit }
    | stop c te.sp .annotationScope "cannot recover checked annotation"
  unless replay c choice te v == some t do
    stop c te.sp .annotationScope "annotation needs its declaration scope"
  if choice && mentionsNat t then stop c te.sp .natChoice "choice or bound step annotation"
  return some t

private def mapsArgs (e : Expr) : Option (Expr × Expr) := do
  let .call (.mk (.path ⟨[id],_⟩) _) [.mk _ d,.mk _ r] := e.k | none
  guard (id.text == "maps")
  return (d,r)

/-- Each pick recurses with one less unit. The last value set has the
tightest budget. The continuation uses the caller's original allowance. -/
private def picks (go : Visit) (c : ScanCx) (n : Nat) (d r : Expr) : Result := do
  value go c (n-1) d
  value go c (n-1) r
  match enumeration c d with
  | .error msg => stop c d.sp .openEnumeration msg
  | .ok (.fallback _) => pure ()
  | .ok (.closed count) =>
    budget c d.sp (n-1-count) "closed map keys"
    if count > 0 then atType go c (n-1-count) r

private def block (go : Visit) (c : ScanCx) (fuel : Nat) (step : Bool) (b : Block) : Result := do
  let .mk stmts tail _ := b
  let mut n := fuel
  for stmt in stmts do
    match stmt with
    | .require e _ =>
      atType go c (n-1) e
      n := n-1
    | .requireLet p e _ =>
      value go c (n-1) e
      let some t := typed c e.sp | missing c e.sp "guard pattern"
      pattern c false (n-1) t p
      n := n-1
    | .let_ p ann e _ =>
      if step then
        if let .call (.mk (.path path) _) [.mk _ d] := e.k then
          if Check.pathText path == "one_of" then
            if (simple p).isNone then stop c p.sp .choiceName "one_of binder"
            let _ ← annotation c true ann e
            match mapsArgs d with
            | some (keys,vals) => picks go c (n-1) keys vals
            | none => value go c (n-1) d
            n := n-1
            continue
        if let some key := ← actionKey c e then
          let _ ← annotation c true ann e
          if let some (.action _ t) := c.st.callables.get? key then pattern c true (n-2) t p
          go c (n-1) (.action e)
          n := n-2
          continue
      n := n - (if step then 2 else 1)
      let a ← annotation c false ann e
      if let some t := a then
        if mentionsNat t then dest go c (n-1) t e else value go c (n-1) e
      else value go c (n-1) e
      if (simple p).isNone then
        let some t := typed c e.sp | missing c e.sp "destructured let"
        pattern c true n t p
        if !step then n := n-1
  go c (n-1) (if step then .action tail else .value tail)

private def action (go : Visit) (c : ScanCx) (n : Nat) (e : Expr) : Result := do
  match e.k with
  | .block b => go c n (.block true b)
  | .if_ cond yes (some no) =>
    atType go c n cond
    go c n (.block true yes)
    go c n (.action no)
  | .match_ x arms => matching go c (n-1) true x arms
  | .random _ d b => value go c n d; go c n (.block false b)
  | .any bs body =>
    for (b,i) in bs.zipIdx do
      let .mk p dom _ := b
      if (simple p).isSome then
        if let .in_ d := dom then
          if let some (keys,vals) := mapsArgs d then
            picks go c (n-i-1) keys vals
            continue
      let _ ← domains (value go) c (n-i) .set [b]
    let left := n-bs.length-1
    match body with
    -- With no child to scan, only the final trAny call spends fuel.
    | .arms [] => budget c e.sp (n-bs.length) "any"
    | .arms xs => for x in xs do go c left (.action x)
    | .block b => go c left (.block true b)
  | .method recv m args =>
    if let some key := ← actionKey c e then invoke go c n m.span key (some recv) args
    else value go c n e
  | .call _ args =>
    if let some key := ← actionKey c e then invoke go c n e.sp key none args
    else value go c n e
  | _ => value go c n e

private def emptyLiteral (c : Cx) (s : Span) (seq : Bool) : Result := do
  let some t := typed c s | missing c s "empty literal"
  match seq, Front.lay c.st Front.layDepth t with
  | true, some (.seq _) | false, some (.set _) | false, some (.map ..) => pure ()
  | _, _ => stop c s .emptyLiteralType (if seq then "[]" else "{}")

private def binary (go : Visit) (c : ScanCx) (n : Nat) (op : BinaryOp) (a b : Expr) : Result := do
  -- bvAt sees the layout of either operand. A one-field record can
  -- therefore require trAt even on the left of an equality.
  let bits := [a,b].any fun v =>
    (typed c v.sp >>= Front.lay c.st Front.layDepth) matches some (.bv ..)
  match op with
  | .in_ =>
    atType go c n a
    if let .range l h _ := b.k then
      atType go c n l
      atType go c n h
    else if bits then atBitSet go c n b else value go c n b
  | .eq | .ne | .sub | .union | .intersect | .concat =>
    if bits then atType go c n a else value go c n a
    atType go c n b
  | .implies | .or | .and | .lt | .le | .gt | .ge | .add | .mul | .div | .rem
  | .xor | .shl | .shr =>
    atType go c n a
    atType go c n b

private def expression (go : Visit) (c : ScanCx) (left : Nat) (e : Expr) : Result := do
  let s := e.sp
  site c s
  let n := left - (if (c.wantAtRec c.unit s).isSome then 1 else 0)
  budget c s n "expression"
  let n := n-1
  let v := value go c n
  let expected := atType go c n
  match e.k with
  | .int _ | .bitVec _ => literalCheck c s e.k
  | .bool _ | .selfValue => pure ()
  | .path p | .genericPath p _ _ => pathValue go c n s p
  | .tuple xs | .seq xs | .set xs =>
    let tuple := match e.k with | .tuple _ => true | _ => false
    if xs.isEmpty && !tuple then
      emptyLiteral c s (match e.k with | .seq _ => true | _ => false)
    for (x,i) in xs.zipIdx do
      if tuple then value go c (n-1-i) x else atType go c (n-1-i) x
    budget c s (n-xs.length) "literal list"
  | .map xs =>
    for ((k,x),i) in xs.zipIdx do
      atType go c (n-1-i) k
      atType go c (n-1-i) x
    budget c s (n-xs.length) "map entries"
  | .struct p _ fs base => record go c n s p fs base
  | .field x f =>
    if let some (.fn key) := ← dispatch c e f.span then
      v x
      invoke go c n f.span key (some x) []
    else expected x
  | .component x _ _ => expected x
  | .index x i => v x; expected i
  | .range lo hi _ => expected lo; expected hi
  | .unary .not x =>
    if (typed c x.sp).any Check.isBv then stop c s .bitNot "bit-vector not"
    expected x
  | .unary .neg x =>
    match x.k with
    | .int _ => literalCheck c s e.k
    | .bitVec _ => v x
    | _ => expected x
  | .binary op a b => binary go c (n-1) op a b
  | .call callee args => call go c n e callee args
  | .method recv m args =>
    let method ← dispatch c e m.span
    if let .range lo hi _ := recv.k then
      if m.text == "len" then
        atType go c (n-1) lo
        atType go c (n-1) hi
        return
    value go c (n-1) recv
    if let some (.fn key) := method then
      invoke go c (n-1) m.span key (some recv) args
    else
      unless (typed c recv.sp).any (intrinsic · m.text args.length) do
        stop c m.span .unclassifiedIntrinsic m.text
      for .mk _ x in args do atType go c (n-1) x
  | .block b => go c n (.block false b)
  | .if_ cond yes (some no) => expected cond; go c (n-1) (.block false yes); expected no
  | .match_ x arms => matching go c n false x arms
  | .setOf x bs filter | .seqOf x bs filter =>
    let seq := match e.k with | .seqOf .. => true | _ => false
    if !seq && bs.isEmpty then stop c s .emptySetOf "set comprehension with zero binders"
    let reached ← domains (value go) c n (if seq then .sequence else .union) bs
    unless reached do return
    let last := n-bs.length-(if seq then 1 else 0)
    atType go c last x
    if let some f := filter then atType go c last f
  | .mapOf k x bs =>
    unless keyMatches k bs do stop c k.sp .mapKey "expected binder name or ordered tuple"
    if let .tuple _ := k.k then
      let _ ← domains (value go) c n .union bs
      atType go c (n-bs.length) k
      atType go c (n-bs.length-1) x
    else
      let _ ← domains (value go) c (n+1) .set bs
      expected x
  | .quant q bs b =>
    match q with
    | .all | .exists_ =>
      let _ ← domains (value go) c n .set bs
      go c (n-bs.length-2) (.block false b)
    | .sum | .choose =>
      unless bs.length == 1 && bs.all (fun (.mk p _ _) => (simple p).isSome) do
        stop c s .quantifierBinder "expected a single name"
      let _ ← domains (value go) c (n+1) (if q == .sum then .sum else .choose) bs
      go c (n-1) (.block false b)
  | .floatLit _ | .charLit _ | .strLit _ => stop c s .staticScalar "static literal"
  | .guardedMatch .. => stop c s .guardedMatch "guarded match"
  | .try_ _ => stop c s .resultTry "Result propagation"
  | .if_ _ _ none | .any .. | .random .. | .within .. | .lambda ..
  | .closure .. | .hole => missing c s "not a checked value"

/-- The structural index bounds recursive edges independently of the
per-rule cost. Even an edge to a fresh callee spends at least one unit. -/
private def walk : Nat → Visit
  | 0 => fun c _ j =>
    let s := match j with
      | .value e | .action e => e.sp
      | .block _ (.mk _ _ sp) => sp
    stop c s .bodyFuel "body depth"
  | depth+1 => fun c n j => do
    let go := walk depth
    match j with
    | .value e => expression go c n e
    | .action e =>
      budget c e.sp n "action"
      action go c (n-1) e
    | .block step b =>
      let .mk _ _ s := b
      budget c s n "block"
      block go c n step b

def scanRoot (st : Check.St) (step : Bool) (r : Root) : Result :=
  let c := callable (Cx.forCall st r.unit r.key r.fn.name.text)
  walk 1001 c (if step then 1000 else 999) (.block step r.fn.body)

/-- Start only after a successful recording check. A scan of bodies does
not validate other model settings or replace the whole-model frame. -/
def scan (st : Check.St) : Result := do
  let rs ← roots st
  let c : ScanCx := { st, unit := rs.initial.unit, fn := "type_ok", key := "",
                      source := Thunk.mk fun _ => some st }
  layout c rs.initial.site rs.state
  bounds (value (walk 1001)) c rs.initial.site 400 rs.state
  scanRoot st true rs.initial
  scanRoot st true rs.next
  for p in rs.tests do scanRoot st false p.val

/-- Preserve checker diagnostics separately from request and body failures. -/
def scanModel (g : Graph) (model : String) : Except Check.Diag Result :=
  (Check.checkModel g model true).map scan

theorem splitRun {α β : Type} {x : Except Problem α} {f : α → Except Problem β} {y}
    (h : (x >>= f) = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | error _ => contradiction
  | ok _ => exact ⟨_,rfl,h⟩

/-- Number of block wrappers spent before the suffix. The early draw
branch skips trLet. A destructured predicate needs trBlockAt as well. -/
def stmtCost (step : Bool) : Stmt → Nat
  | .let_ p _ e _ =>
    if step then
      match e.k with
      | .call (.mk (.path path) _) [.mk _ _] =>
        if Check.pathText path == "one_of" then (if (simple p).isNone then 2 else 1) else 2
      | _ => 2
    else if (simple p).isNone then 2 else 1
  | .require .. | .requireLet .. => 1

theorem length_le_cost (step : Bool) (xs : List Stmt) :
    xs.length ≤ (xs.map (stmtCost step)).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons s xs ih =>
    have one : 1 ≤ stmtCost step s := by
      cases s <;> simp only [stmtCost] <;> repeat' first | decide | split
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem suffixRoom (step : Bool) {xs : List Stmt} {fuel left : Nat}
    {f : Stmt → Nat → Except Problem (ForInStep Nat)}
    (loop : forIn xs fuel f = .ok left) (last : 0 < left - 1)
    (cost : ∀ x n a, f x n = .ok a → ∃ j, a = .yield j ∧ j ≤ n - stmtCost step x) :
    (xs.map (stmtCost step)).sum < fuel - 1 := by
  induction xs generalizing fuel with
  | nil =>
    rw [List.forIn_nil] at loop
    cases loop
    exact last
  | cons x xs ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨a,run,rest⟩ := splitRun loop
    obtain ⟨j,rfl,bound⟩ := cost x fuel a run
    have lt := ih (fuel := j) rest
    rw [List.map_cons,List.sum_cons]
    omega

private theorem tailRoom {d n : Nat} {c : ScanCx} {step : Bool} {e : Expr}
    (last : walk (d+1) c n (if step then .action e else .value e) = .ok ()) :
    0 < n := by
  cases n with
  | succ => exact Nat.zero_lt_succ _
  | zero =>
    cases step
    · rw [walk] at last
      unfold expression at last
      obtain ⟨_,_,h⟩ := splitRun last
      obtain ⟨_,bad,_⟩ := splitRun h
      simp [budget,stop] at bad
    · rw [walk] at last
      obtain ⟨_,bad,_⟩ := splitRun last
      contradiction

private theorem blockRoom {d fuel : Nat} {c : ScanCx} {step : Bool} {xs : List Stmt} {e : Expr} {sp}
    (h : block (walk (d+1)) c fuel step (.mk xs e sp) = .ok ()) :
    (xs.map (stmtCost step)).sum < fuel - 1 := by
  unfold block at h
  obtain ⟨z,loop,last⟩ := splitRun h
  refine suffixRoom step loop (tailRoom (d := d) (step := step) (e := e) last) ?_
  intro x n a hx
  cases x <;> cases step <;> simp only [stmtCost,Bool.false_eq_true,↓reduceIte] at hx ⊢
  all_goals
    repeat' first
      | contradiction
      | obtain ⟨_,_,hx⟩ := splitRun hx
      | split at hx
      | (cases hx; refine ⟨_,rfl,?_⟩; repeat' first | omega | contradiction | split)

/-- The scan of the statements remaining at translator fuel n. The
extra unit belongs to the block wrapper, already crossed at entry. -/
def BlockScan (c : Cx) (step : Bool) (n : Nat) (xs : List Stmt) (e : Expr) : Prop :=
  block (walk 1000) (callable c) (n+1) step (.mk xs e default) = .ok ()

private theorem peel {step : Bool} {x : Stmt} {xs : List Stmt} {n left : Nat}
    {f : Stmt → Nat → Except Problem (ForInStep Nat)}
    (loop : forIn (x :: xs) (n + stmtCost step x + 1) f = .ok left)
    (cost : ∀ s j a, f s j = .ok a → a = .yield (j - stmtCost step s)) :
    forIn xs (n+1) f = .ok left := by
  rw [List.forIn_cons] at loop
  obtain ⟨a,first,rest⟩ := splitRun loop
  rw [cost _ _ _ first, show n + stmtCost step x + 1 - stmtCost step x = n+1 by omega] at rest
  exact rest

theorem BlockScan.suffix {step : Bool} {c : Cx} {n : Nat} {x : Stmt} {xs : List Stmt} {e : Expr}
    (h : BlockScan c step (n + stmtCost step x) (x :: xs) e) :
    BlockScan c step n xs e := by
  unfold BlockScan block at h ⊢
  obtain ⟨z,loop,last⟩ := splitRun h
  have rest := peel (step := step) (n := n) (x := x) (xs := xs) loop (by
    clear last loop
    intro s j a hx
    generalize walk 1000 = go at hx
    cases s <;> cases step <;> simp only [stmtCost,Bool.false_eq_true,↓reduceIte] at hx ⊢
    all_goals
      repeat' first
        | contradiction
        | obtain ⟨_,_,hx⟩ := splitRun hx
        | split at hx
        | (cases hx; apply congrArg ForInStep.yield; repeat' first | omega | contradiction | split))
  dsimp only
  rw [rest]
  exact last

/-- The original depth index tracks syntax recursion separately from
the translator fuel. A successful tail still has both. -/
def Scanned (d : Nat) (c : Cx) (n : Nat) (j : Job) : Prop := walk d (callable c) n j = .ok ()

def AtTypeScan (d : Nat) (c : Cx) (n : Nat) (e : Expr) : Prop :=
  atType (walk d) (callable c) n e = .ok ()

private theorem choiceAnnotation {c : Cx} {ann : Option TypeExpr} {v t}
    (read : annotation (callable c) true ann v = .ok t) :
    c.annNoNat ann = .ok () := by
  cases ann with
  | none => rfl
  | some te =>
    simp only [annotation] at read
    split at read <;> try contradiction
    split at read <;> try contradiction
    rename_i ty z checked
    split at read
    · split at read
      · obtain ⟨_,bad,_⟩ := splitRun read
        contradiction
      · rename_i same good
        simp at good
        change (replay c true te v == some ty) = true at same
        have eq := eq_of_beq same
        simp only [replay,Bool.not_true,Bool.false_eq_true,↓reduceIte] at eq
        simp only [Cx.annNoNat,Cx.annTy]
        cases h : (Check.ty te).run { c.st with cur := c.unit } with
        | error _ => rw [h] at eq; contradiction
        | ok p =>
          obtain ⟨t',st⟩ := p
          rw [h] at eq
          cases eq
          simp [Bind.bind,Except.bind,pure,Except.pure,good]
    · obtain ⟨_,bad,_⟩ := splitRun read
      contradiction

/-- The exact source reconstruction tested by round 11. This property
retains the declaration check as well as the translator's replay. -/
def AtDeclaration (c : Cx) (te : TypeExpr) (t : CTy) : Prop :=
  ∃ source z, (callable c).source.get = some source ∧
    (Check.ty te).run { source with cur := c.unit } = .ok (t,z)

def PlainReplay (c : Cx) (te : TypeExpr) (e : Expr) (t : CTy) : Prop :=
  replay c false te e = some t

private theorem plainAnnotation {c : Cx} {te v t}
    (read : annotation (callable c) false (some te) v = .ok t) :
    ∃ ty, t = some ty ∧ AtDeclaration c te ty ∧ PlainReplay c te v ty := by
  simp only [annotation] at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  rename_i source found _ ty z checked
  split at read
  · rename_i same
    cases read
    exact ⟨ty,rfl,⟨source,z,found,checked⟩,eq_of_beq same⟩
  · obtain ⟨_,bad,_⟩ := splitRun read
    contradiction

theorem BlockScan.predicateAnnotation {n : Nat} {c : Cx} {p te e s xs tail}
    (h : BlockScan c false n (.let_ p (some te) e s :: xs) tail) :
    ∃ t, AtDeclaration c te t ∧ PlainReplay c te e t := by
  simp only [BlockScan,block,List.forIn_cons] at h
  obtain ⟨_,loop,_⟩ := splitRun h
  obtain ⟨_,head,_⟩ := splitRun loop
  simp only [Bool.false_eq_true,↓reduceIte] at head
  obtain ⟨_,read,_⟩ := splitRun head
  obtain ⟨ty,_,result⟩ := plainAnnotation read
  exact ⟨ty,result⟩

def ActionKeyAt (c : Cx) (e : Expr) (key : Option String) : Prop :=
  actionKey c e = .ok key

/-- Keep the positive and negative scan probes separate. The call
proof can use the recorded signature to pick the appropriate side. -/
theorem BlockScan.actionAnnotation {n : Nat} {c : Cx} {p te e s xs tail}
    (h : BlockScan c true n (.let_ p (some te) e s :: xs) tail)
    (plain : ∀ path fn a arg, e.k = .call (.mk (.path path) fn) [.mk a arg] →
      Check.pathText path ≠ "one_of") :
    (ActionKeyAt c e none ∧ ∃ t, AtDeclaration c te t ∧ PlainReplay c te e t) ∨
    (∃ key, ActionKeyAt c e (some key) ∧ c.annNoNat (some te) = .ok ()) := by
  simp only [BlockScan,block,List.forIn_cons] at h
  obtain ⟨_,loop,_⟩ := splitRun h
  obtain ⟨_,head,_⟩ := splitRun loop
  simp only [↓reduceIte] at head
  split at head
  all_goals try
    rename_i path fn a arg eq
    rw [ite_eq_right (fun key => plain path fn a arg eq (eq_of_beq key))] at head
  all_goals
    obtain ⟨key,probe,next⟩ := splitRun head
    cases key with
    | none =>
      obtain ⟨_,read,_⟩ := splitRun next
      obtain ⟨ty,_,result⟩ := plainAnnotation read
      exact .inl ⟨probe,ty,result⟩
    | some key =>
      obtain ⟨_,read,_⟩ := splitRun next
      exact .inr ⟨key,probe,choiceAnnotation read⟩

/-- The expected type determines the translator used at the RHS.
The pattern reads the original, possibly uncoerced, type. -/
def RhsScan (c : Cx) (j : Nat) (e : Expr) (w : Option CTy) : Prop :=
  (match w with
    | some t => if mentionsNat t then dest (walk 1000) (callable c) j t e
                else value (walk 1000) (callable c) j e
    | none => value (walk 1000) (callable c) j e) = .ok ()

def BindingScan (c : Cx) (n : Nat) (e : Expr) (p : Pattern) : Prop :=
  simple p = none → ∃ raw, typed c e.sp = some raw ∧ pattern c true n raw p = .ok ()

theorem BlockScan.ordinary {step : Bool} {j : Nat} {c : Cx} {p ann e s xs tail}
    (h : BlockScan c step (if step then j+2 else j+1) (.let_ p ann e s :: xs) tail)
    (plain : step = true → ∀ path fn a arg, e.k = .call (.mk (.path path) fn) [.mk a arg] →
      Check.pathText path ≠ "one_of")
    (probe : step = true → ActionKeyAt c e none) :
    ∃ w, Option.Rel (fun te t => AtDeclaration c te t ∧ PlainReplay c te e t) ann w ∧
      RhsScan c j e w ∧
      BindingScan c (j+1) e p := by
  simp only [BlockScan,block,List.forIn_cons] at h
  obtain ⟨_,loop,_⟩ := splitRun h
  obtain ⟨_,head,_⟩ := splitRun loop
  cases step <;> simp only [Bool.false_eq_true,↓reduceIte] at head
  case' true =>
    have key : actionKey (callable c) e = .ok none := probe rfl
    split at head
    all_goals try
      rename_i path fn a arg eq
      rw [ite_eq_right (fun k => plain rfl path fn a arg eq (eq_of_beq k))] at head
    all_goals
      obtain ⟨a,run,rest⟩ := splitRun head
      rw [key] at run
      cases run
      simp only at rest
      clear head
      have head := rest
  all_goals
    obtain ⟨w,read,rest⟩ := splitRun head
    refine ⟨w,?_,?_⟩
    · cases ann with
      | none => cases read; exact .none
      | some te =>
        obtain ⟨ty,rfl,result⟩ := plainAnnotation read
        exact .some result
    unfold RhsScan
    cases w <;> simp only at rest ⊢
    all_goals try split at rest <;> rename_i hty <;> simp only [hty,↓reduceIte]
    all_goals
      obtain ⟨_,rhs,rest⟩ := splitRun rest
      refine ⟨rhs,?_⟩
      intro no
      simp only [no,Option.isNone_none,↓reduceIte] at rest
      split at rest
      · obtain ⟨_,pat,_⟩ := splitRun rest
        exact ⟨_,by assumption,pat⟩
      · contradiction

theorem BlockScan.bound {j : Nat} {c : Cx} {p ann e s xs tail key ps t}
    (h : BlockScan c true (j+2) (.let_ p ann e s :: xs) tail)
    (plain : ∀ path fn a arg, e.k = .call (.mk (.path path) fn) [.mk a arg] →
      Check.pathText path ≠ "one_of")
    (probe : ActionKeyAt c e (some key))
    (sig : c.st.callables.get? key = some (.action ps t)) :
    c.annNoNat ann = .ok () ∧ pattern c true (j+1) t p = .ok () ∧
      Scanned 1000 c (j+2) (.action e) := by
  simp only [BlockScan,block,List.forIn_cons] at h
  obtain ⟨_,loop,_⟩ := splitRun h
  obtain ⟨_,head,_⟩ := splitRun loop
  simp only [↓reduceIte] at head
  split at head
  all_goals try
    rename_i path fn a arg eq
    rw [ite_eq_right (fun k => plain path fn a arg eq (eq_of_beq k))] at head
  all_goals
    obtain ⟨a,run,next⟩ := splitRun head
    have hit : actionKey (callable c) e = .ok (some key) := probe
    rw [hit] at run
    cases run
    simp only at next
    obtain ⟨_,read,rest⟩ := splitRun next
    have table : (callable c).st.callables.get? key = some (.action ps t) := sig
    simp only [table] at rest
    obtain ⟨_,pat,rest⟩ := splitRun rest
    obtain ⟨_,child,_⟩ := splitRun rest
    exact ⟨choiceAnnotation read,pat,child⟩

def PicksScan (c : Cx) (n : Nat) (d r : Expr) : Prop :=
  picks (walk 1000) (callable c) n d r = .ok ()

private theorem mapsSource {e d r} :
    mapsArgs e = some (d,r) ↔ ∃ pos path fn a b sp,
      e = .mk (.call (.mk (.path ⟨[⟨"maps",pos⟩],path⟩) fn) [.mk a d,.mk b r]) sp := by
  constructor
  · intro ok
    unfold mapsArgs at ok
    split at ok
    · rename_i id path fn a keys b vals eq
      obtain ⟨text,pos⟩ := id
      by_cases name : text = "maps"
      · subst text
        cases ok
        cases e
        cases eq
        exact ⟨_,_,_,_,_,_,rfl⟩
      · simp [name,guard] at ok; contradiction
    · contradiction
  · rintro ⟨_,_,_,_,_,_,rfl⟩; rfl

theorem BlockScan.draw {n : Nat} {c : Cx} {p ann path fn a e sp s xs tail}
    (h : BlockScan c true n
      (.let_ p ann (.mk (.call (.mk (.path path) fn) [.mk a e]) sp) s :: xs) tail)
    (one : Check.pathText path = "one_of") :
    let maps := fun d r => ∃ pos path fn a b sp,
      e = .mk (.call (.mk (.path ⟨[⟨"maps",pos⟩],path⟩) fn) [.mk a d,.mk b r]) sp
    ((¬ ∃ d r, maps d r) ∧ Scanned 1000 c n (.value e)) ∨
      ∃ d r, maps d r ∧ PicksScan c n d r := by
  dsimp only
  simp only [BlockScan,block,List.forIn_cons] at h
  obtain ⟨_,loop,_⟩ := splitRun h
  obtain ⟨_,head,_⟩ := splitRun loop
  simp only [Expr.k,one,beq_self_eq_true,↓reduceIte] at head
  split at head
  · obtain ⟨_,bad,_⟩ := splitRun head
    contradiction
  · obtain ⟨_,_,rest⟩ := splitRun head
    split at rest
    · obtain ⟨_,child,_⟩ := splitRun rest
      exact .inr ⟨_,_,mapsSource.mp (by assumption),child⟩
    · rename_i no
      obtain ⟨_,child,_⟩ := splitRun rest
      refine .inl ⟨?_,child⟩
      rintro ⟨d,r,yes⟩
      have found := (mapsSource (e := e) (d := d) (r := r)).mpr yes
      rw [no] at found
      contradiction

/-- A successful scan of a one_of head has already excluded a
destructured binder and a Nat annotation. -/
theorem BlockScan.oneOf {n : Nat} {c : Cx} {p ann path fn a e sp s xs tail}
    (h : BlockScan c true n
      (.let_ p ann (.mk (.call (.mk (.path path) fn) [.mk a e]) sp) s :: xs) tail)
    (one : Check.pathText path = "one_of") :
    (simple p).isNone = false ∧ c.annNoNat ann = .ok () := by
  simp only [BlockScan,block,List.forIn_cons] at h
  obtain ⟨_,loop,_⟩ := splitRun h
  obtain ⟨_,head,_⟩ := splitRun loop
  simp only [Expr.k,one,beq_self_eq_true,↓reduceIte] at head
  split at head
  · obtain ⟨_,bad,_⟩ := splitRun head
    contradiction
  · rename_i named
    obtain ⟨_,read,_⟩ := splitRun head
    exact ⟨Bool.eq_false_iff.mpr named,choiceAnnotation read⟩

theorem BlockScan.guard {n : Nat} {c : Cx} {e s xs tail}
    (h : BlockScan c true n (.require e s :: xs) tail) :
    AtTypeScan 1000 c n e := by
  simp only [BlockScan,block,List.forIn_cons] at h
  obtain ⟨_,loop,_⟩ := splitRun h
  obtain ⟨_,head,_⟩ := splitRun loop
  obtain ⟨_,read,_⟩ := splitRun head
  exact read

theorem BlockScan.matchGuard {n : Nat} {c : Cx} {p e s xs tail}
    (h : BlockScan c true n (.requireLet p e s :: xs) tail) :
    Scanned 1000 c n (.value e) ∧
      ∃ t, typed c e.sp = some t ∧ pattern c false n t p = .ok () := by
  simp only [BlockScan,block,List.forIn_cons] at h
  obtain ⟨_,loop,_⟩ := splitRun h
  obtain ⟨_,head,_⟩ := splitRun loop
  obtain ⟨_,read,h⟩ := splitRun head
  split at h
  · rename_i t found
    obtain ⟨_,pat,_⟩ := splitRun h
    exact ⟨read,t,found,pat⟩
  · obtain ⟨_,bad,_⟩ := splitRun h
    contradiction

theorem BlockScan.tail {step : Bool} {c : Cx} {n : Nat} {e : Expr}
    (h : BlockScan c step n [] e) :
    Scanned 1000 c n (if step then .action e else .value e) := by
  simp only [BlockScan,block] at h
  rw [List.forIn_nil, pure_bind] at h
  exact h

/-- These forms have checker derivations. Neither belongs to the
ordinary value fragment. Refuse the enclosing site even when the checker
records only the operand of a propagating let. -/
theorem Scanned.notGuarded {d n : Nat} {c : Cx} {x arms s}
    (h : Scanned d c n (.value (.mk (.guardedMatch x arms) s))) : False := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Scanned,walk] at h
    simp only [expression,Expr.k] at h
    obtain ⟨_,_,h⟩ := splitRun h
    obtain ⟨_,_,bad⟩ := splitRun h
    contradiction

theorem Scanned.notTry {d n : Nat} {c : Cx} {x s}
    (h : Scanned d c n (.value (.mk (.try_ x) s))) : False := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Scanned,walk] at h
    simp only [expression,Expr.k] at h
    obtain ⟨_,_,h⟩ := splitRun h
    obtain ⟨_,_,bad⟩ := splitRun h
    contradiction

theorem Scanned.actionRoom {d n : Nat} {c : Cx} {e : Expr}
    (h : Scanned d c n (.action e)) : 0 < n := by
  cases d with
  | zero => contradiction
  | succ d => exact tailRoom (d := d) (step := true) (e := e) h

theorem Scanned.branches {d n : Nat} {c : Cx} {test no : Expr} {yes : Block} {sp : Span}
    (h : Scanned d c (n+1) (.action (.mk (.if_ test yes (some no)) sp))) :
    ∃ k, d = k+1 ∧ AtTypeScan k c n test ∧ Scanned k c n (.block true yes) ∧
      Scanned k c n (.action no) := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Scanned,walk] at h
    obtain ⟨_,_,h⟩ := splitRun h
    simp only [action,Expr.k,Nat.add_sub_cancel] at h
    obtain ⟨_,guard,h⟩ := splitRun h
    obtain ⟨_,block,h⟩ := splitRun h
    exact ⟨d,rfl,guard,block,h⟩

theorem Scanned.actionBlock {d n : Nat} {c : Cx} {b : Block} {sp : Span}
    (h : Scanned d c (n+1) (.action (.mk (.block b) sp))) :
    ∃ k, d = k+1 ∧ Scanned k c n (.block true b) := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Scanned,walk] at h
    obtain ⟨_,_,h⟩ := splitRun h
    exact ⟨d,rfl,h⟩

/-- Steps that go through the ordinary value checker and return
directly. Calls and methods have their own action probe. -/
def directValue : ExprKind → Bool
  | .block .. | .if_ .. | .any .. | .match_ .. | .random .. | .call .. | .method .. => false
  | _ => true

theorem Scanned.stateValue {d n : Nat} {c : Cx} {e}
    (h : Scanned d c (n+1) (.action e)) (plain : directValue e.k = true) :
    ∃ k, d = k+1 ∧ Scanned k c n (.value e) := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Scanned,walk] at h
    obtain ⟨_,_,h⟩ := splitRun h
    refine ⟨d,rfl,?_⟩
    unfold action at h
    split at h <;> first
      | exact h
      | (rename_i eq; rw [eq] at plain; contradiction)

theorem Scanned.stateRecord {d n : Nat} {c : Cx} {p args fs base sp}
    (h : Scanned d c (n+1) (.action (.mk (.struct p args fs base) sp))) :
    ∃ k, d = k+1 ∧ Scanned k c n (.value (.mk (.struct p args fs base) sp)) :=
  h.stateValue rfl

theorem eachScan {α : Type} {xs : List α} {f : α → Result} {u : PUnit}
    (h : forIn xs PUnit.unit (fun x _ => do f x; pure (.yield PUnit.unit)) = .ok u) :
    ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨a,head,rest⟩ := splitRun h
    obtain ⟨_,result,done⟩ := splitRun head
    cases done
    exact List.forall_mem_cons.mpr ⟨result,ih rest⟩

/-- Scope and visitor of the generated state invariant. Each bound
restores its own unit and recording owner inside this walk. -/
def stateScope (st : Check.St) (home : Nat) : ScanCx :=
  { st, unit := home, fn := "type_ok", key := "", source := Thunk.mk fun _ => some st }

def boundVisit : ValueVisit := value (walk 1001)

theorem scanLayout {st : Check.St} {rs : RequestRoots st}
    (selected : roots st = .ok rs) (ok : scan st = .ok ()) :
    (∃ τ, Front.lay st Front.layDepth rs.state = some τ) ∧
    bounds boundVisit (stateScope st rs.initial.unit) rs.initial.site 400 rs.state = .ok () := by
  unfold scan at ok
  obtain ⟨r,sel,h⟩ := splitRun ok
  have eq := Except.ok.inj (sel.symm.trans selected)
  subst r
  obtain ⟨_,lay,h⟩ := splitRun h
  obtain ⟨_,seen,_⟩ := splitRun h
  refine ⟨?_,seen⟩
  cases eq : Front.lay st Front.layDepth rs.state with
  | some τ => exact ⟨τ,rfl⟩
  | none =>
    unfold layout at lay
    simp only [eq,Option.isNone_none,↓reduceIte] at lay
    obtain ⟨_,_,impossible⟩ := splitRun lay
    contradiction

/-- Keep enough room for every suffix and the final tail, including
after any number of two-unit bindings. -/
theorem scanBlock {st : Check.St} {rs : RequestRoots st} {r : Root} {step : Bool}
    {xs : List Stmt} {e : Expr} {sp}
    (selected : roots st = .ok rs) (ok : scan st = .ok ())
    (member : if step then r = rs.initial ∨ r = rs.next else ∃ p ∈ rs.tests, r = p.val)
    (body : r.fn.body = .mk xs e sp) :
    BlockScan (Cx.forCall st r.unit r.key r.fn.name.text) step
      (if step then 999 else 998) xs e := by
  unfold scan at ok
  obtain ⟨_,sel,h⟩ := splitRun ok
  obtain rfl := Except.ok.inj (sel.symm.trans selected)
  obtain ⟨_,_,h⟩ := splitRun h
  obtain ⟨_,_,h⟩ := splitRun h
  obtain ⟨_,initial,h⟩ := splitRun h
  obtain ⟨_,next,h⟩ := splitRun h
  obtain ⟨_,tests,_⟩ := splitRun h
  have root : scanRoot st step r = .ok () := by
    cases step
    · obtain ⟨p,mem,rfl⟩ := member
      exact eachScan tests p mem
    · rcases member with rfl | rfl
      · exact initial
      · exact next
  rw [scanRoot,body,walk] at root
  obtain ⟨_,_,blockOk⟩ := splitRun root
  cases step <;> exact blockOk

theorem scanCost {st : Check.St} {rs : RequestRoots st} {r : Root} {step : Bool}
    {xs : List Stmt} {e : Expr} {sp}
    (selected : roots st = .ok rs) (ok : scan st = .ok ())
    (member : if step then r = rs.initial ∨ r = rs.next else ∃ p ∈ rs.tests, r = p.val)
    (body : r.fn.body = .mk xs e sp) :
    (xs.map (stmtCost step)).sum < (if step then 999 else 998) := by
  have root := scanBlock selected ok member body
  exact blockRoom (d := 999) (step := step) (xs := xs) (e := e) (sp := default) root

theorem scanRoom {st : Check.St} {rs : RequestRoots st} {r : Root} {step : Bool}
    {xs : List Stmt} {e : Expr} {sp}
    (selected : roots st = .ok rs) (ok : scan st = .ok ())
    (member : if step then r = rs.initial ∨ r = rs.next else ∃ p ∈ rs.tests, r = p.val)
    (body : r.fn.body = .mk xs e sp) :
    xs.length < (if step then 999 else 998) :=
  Nat.lt_of_le_of_lt (length_le_cost step xs) (scanCost selected ok member body)

/-! Error inversion uses the same traversal and statement costs as
BlockScan. Separate the statement loop from the surrounding block budget.
An error in the current statement is independent of every continuation. -/
namespace Failure

def visit (d : Nat) : Visit := walk d

def suffix (d : Nat) (c : ScanCx) (n : Nat) (step : Bool) (xs : List Stmt) (e : Expr) :=
  block (walk d) c n step (.mk xs e default)

def rootCx (st : Check.St) (r : Root) : ScanCx :=
  callable (Cx.forCall st r.unit r.key r.fn.name.text)

variable {d n : Nat} {c : ScanCx} {step : Bool} {e : Expr} {p : Problem}

theorem rootRun {r : Root} {st : Check.St} {xs sp}
    (body : r.fn.body = .mk xs e sp) :
    scanRoot st step r = suffix 1000 (rootCx st r) (if step then 1000 else 999) step xs e := by
  rw [scanRoot,body,walk]
  cases step <;> rfl

theorem empty :
    suffix d c n step [] e = visit d c (n-1) (if step then .action e else .value e) := by
  simp only [suffix,block,List.forIn_nil,pure_bind,visit]

private theorem first {x : Stmt} {f : Stmt → Nat → Except Problem (ForInStep Nat)}
    {finish : Expr → Nat → Result} (cost : Nat)
    (costed : ∀ a, f x n = .ok a → a = .yield (n - cost)) :
    (∀ ys e, (forIn (x :: ys) n f >>= finish e) =
      (forIn ys (n-cost) f >>= finish e)) ∨
    (∃ p, ∀ ys e, (forIn (x :: ys) n f >>= finish e) = .error p) := by
  cases h : f x n with
  | error p =>
    refine .inr ⟨p,?_⟩
    intro ys e
    rw [List.forIn_cons,h]
    rfl
  | ok a =>
    left
    intro ys e
    rw [List.forIn_cons,h,costed a h]
    rfl

theorem head (x : Stmt) :
    (∀ ys e, suffix d c n step (x :: ys) e =
      suffix d c (n - stmtCost step x) step ys e) ∨
    (∃ p, ∀ ys e, suffix d c n step (x :: ys) e = .error p) := by
  unfold suffix block
  apply first (stmtCost step x)
  intro a hx
  generalize walk d = go at hx
  cases x <;> cases step <;> simp only [stmtCost,Bool.false_eq_true,↓reduceIte] at hx ⊢
  all_goals
    repeat' first
      | contradiction
      | obtain ⟨_,_,hx⟩ := splitRun hx
      | split at hx
      | (cases hx; apply congrArg ForInStep.yield; repeat' first | omega | contradiction | split)

def charge (a : Cx) (s : Span) : Nat :=
  if (a.wantAtRec a.unit s).isSome then 1 else 0

/-- Terminal syntax has no remaining recursive call after the expression
budget. An ordinary literal includes a folded exclusive endpoint. -/
inductive Leaf : ExprKind → Option Tag → Prop where
  | integer : Leaf (.int i) none
  | boolean : Leaf (.bool b) none
  | receiver : Leaf .selfValue none
  | negative : Leaf (.unary .neg (.mk (.int i) sp)) none
  | floating : Leaf (.floatLit raw) (some .staticScalar)
  | char : Leaf (.charLit ch) (some .staticScalar)
  | string : Leaf (.strLit raw) (some .staticScalar)
  | guarded : Leaf (.guardedMatch x arms) (some .guardedMatch)
  | result : Leaf (.try_ x) (some .resultTry)

theorem valueSite (ok : visit (d+1) c n (.value e) = .ok ()) :
    site c e.sp = .ok () ∧ charge c e.sp < n := by
  rw [visit,walk] at ok
  unfold expression at ok
  obtain ⟨_,clean,rest⟩ := splitRun ok
  obtain ⟨_,room,_⟩ := splitRun rest
  refine ⟨clean,?_⟩
  change budget c e.sp (n - charge c e.sp) _ = _ at room
  apply Nat.lt_of_not_ge
  intro h
  rw [Nat.sub_eq_zero_of_le h] at room
  contradiction

theorem valueStart (bad : visit (d+1) c n (.value e) = .error p) :
    site c e.sp = .error p ∨
    site c e.sp = .ok () ∧
      ((n ≤ charge c e.sp ∧ ∃ detail, p = ⟨.limit .bodyFuel,c.unit,c.key,e.sp,detail⟩) ∨
        charge c e.sp < n) := by
  rw [visit,walk] at bad
  simp only [expression] at bad
  cases h : site c e.sp with
  | error problem =>
    rw [h] at bad
    cases bad
    exact .inl rfl
  | ok u =>
    refine .inr ⟨rfl,?_⟩
    rw [h] at bad
    cases u
    by_cases le : n ≤ charge c e.sp
    · unfold charge at le
      simp only [Bind.bind,Except.bind,Nat.sub_eq_zero_of_le le] at bad
      cases bad
      exact .inl ⟨le,_,rfl⟩
    exact .inr (Nat.lt_of_not_ge le)

theorem leafRun {tag} (leaf : Leaf e.k tag) (clean : site c e.sp = .ok ())
    (room : charge c e.sp < n) :
    match tag with
    | none => visit (d+1) c n (.value e) = literalCheck c e.sp e.k
    | some t => ∃ detail, visit (d+1) c n (.value e) =
        .error ⟨.limit t,c.unit,c.key,e.sp,detail⟩ := by
  have paid : budget c e.sp (n - charge c e.sp) "expression" = .ok () := by
    simp [budget,Nat.ne_of_gt (Nat.sub_pos_of_lt room),pure,Except.pure]
  obtain ⟨k,sp⟩ := e
  change Leaf k tag at leaf
  unfold charge at paid
  cases leaf <;> simp only [visit,walk,expression,clean,paid,Bind.bind,Except.bind,Expr.k]
  all_goals first | rfl | exact ⟨_,rfl⟩

theorem direct (plain : directValue e.k = true) :
    visit (d+1) c (n+1) (.action e) = visit d c n (.value e) := by
  rw [visit,walk]
  change action (walk d) c n e = _
  unfold action
  split <;> first | rfl | (rename_i eq; rw [eq] at plain; contradiction)

theorem actionZero :
    ∃ detail, visit (d+1) c 0 (.action e) =
      .error ⟨.limit .bodyFuel,c.unit,c.key,e.sp,detail⟩ := by
  rw [visit,walk]
  exact ⟨_,rfl⟩

theorem boundRun : boundVisit c n e = visit 1001 c n (.value e) := rfl

def expected (d : Nat) : ValueVisit := atType (walk d)

/-- Bitvector literals are checked directly at their expected type. -/
def immediate (a : Cx) (x : Expr) : Bool :=
  match typed a x.sp, x.k with
  | some (.bv ..), .int _ | some (.bv ..), .unary .neg (.mk (.int _) _) => true
  | _, _ => false

theorem expectedZero : ∃ detail, expected d c 0 e =
    .error ⟨.limit .bodyFuel,c.unit,c.key,e.sp,detail⟩ := ⟨_,rfl⟩

theorem expectedSucc : expected d c (n+1) e =
    if immediate c e then immediateCheck c e else visit d c n (.value e) := by
  have paid : budget c e.sp (n+1) "expected type" = .ok () := rfl
  unfold immediate
  simp only [expected,atType,paid,Bind.bind,Except.bind,Nat.add_sub_cancel]
  cases typed c e.sp with
  | none => rfl
  | some t =>
    cases t <;> try rfl
    cases e.k <;> try rfl
    rename_i op arg
    cases op <;> try rfl
    cases arg with
    | mk k _ => cases k <;> rfl

theorem guardRun {s ys tail} :
    suffix d c n step (.require e s :: ys) tail =
      (expected d c (n-1) e >>= fun _ => suffix d c (n-1) step ys tail) := by
  simp only [suffix,block,List.forIn_cons,expected]
  cases atType (walk d) c (n-1) e <;> rfl

def tested (d : Nat) (c : ScanCx) (n : Nat) (pat : Pattern) (e : Expr) : Result := do
  visit d c n (.value e)
  let some t := typed c e.sp | missing c e.sp "guard pattern"
  pattern c false n t pat

theorem matchRun {pat s ys tail} :
    suffix d c n step (.requireLet pat e s :: ys) tail =
      (tested d c (n-1) pat e >>= fun _ => suffix d c (n-1) step ys tail) := by
  simp only [suffix,block,List.forIn_cons,tested,visit,value]
  cases walk d c (n-1) (.value e) with
  | error => rfl
  | ok =>
    cases typed c e.sp with
    | none => simp [Bind.bind,Except.bind,missing]
    | some t =>
      simp only [Bind.bind,Except.bind]
      cases pattern c false (n-1) t pat <;> rfl

/-- Dispatch sites are path or method spans, which can differ from
the expression span. A draw takes precedence over action dispatch. -/
def draw? (e : Expr) : Option Expr :=
  match e.k with
  | .call (.mk (.path path) _) [.mk _ dom] =>
    if Check.pathText path == "one_of" then some dom else none
  | _ => none

def keySite (e : Expr) : Option Span :=
  match e.k with
  | .method _ m _ => some m.span
  | .call (.mk (.path p) _) _ | .call (.mk (.genericPath p _ (some _)) _) _ => some p.span
  | _ => none

def inherited (a : Cx) (e : Expr) : Bool :=
  match e.k with
  | .method x m args => (typed a x.sp).any (intrinsic · m.text args.length)
  | .call (.mk (.path p) _) _ => ["maps","enabled","steps_to"].contains (Check.pathText p)
  | _ => false

def resolutionClash (a : Cx) (s : Span) : Bool :=
  let owner := if a.st.monoRes.contains (a.key,a.unit,s.lo,s.hi) then some a.key else none
  a.st.resClash.contains (owner,a.unit,s.lo,s.hi)

def boundKey (a : Cx) (e : Expr) : Option String := do
  let some (.fn k) := resolved a (← keySite e) | none
  let some (.action ..) := a.st.callables.get? k | none
  return k

def Collision (a : Cx) (e : Expr) (s : Span) : Prop :=
  keySite e = some s ∧
    (resolutionClash a s = true ∨ ((resolved a s).isSome = true ∧ inherited a e = true))

variable {a : Cx} {s : Span}

private theorem dispatchRun (hit : keySite e = some s) :
    dispatch a e s =
      if resolutionClash a s then stop a s .siteConflict "conflicting name resolutions"
      else if (resolved a s).isSome && inherited a e then
        stop a s .siteConflict "intrinsic or field inherited a resolution"
      else .ok (resolved a s) := by
  have res : resolution a s = if resolutionClash a s then
      stop a s .siteConflict "conflicting name resolutions" else .ok (resolved a s) := by
    unfold resolution
    change (do
      if resolutionClash a s then stop a s .siteConflict "conflicting name resolutions"
      return resolved a s) = _
    split <;> rfl
  unfold dispatch
  rw [res]
  split
  · rfl
  unfold keySite at hit
  split at hit <;> try contradiction
  all_goals
    rename_i eq
    simp only [inherited,eq,Bind.bind,Except.bind,stop,Bool.and_eq_true]
    split <;> simp_all <;> try rfl

private theorem keyRun (hit : keySite e = some s) :
    actionKey a e = (do
      let some (.fn k) ← dispatch a e s | return none
      let some (.action ..) := a.st.callables.get? k | return none
      return some k) := by
  unfold keySite at hit
  unfold actionKey
  split at hit <;> try contradiction
  all_goals
    cases hit
    rfl

private theorem keyCases (a : Cx) (e : Expr) :
    ((∀ s, ¬ Collision a e s) ∧ actionKey a e = .ok (boundKey a e)) ∨
    ∃ s msg, Collision a e s ∧ actionKey a e = stop a s .siteConflict msg := by
  unfold boundKey
  cases hit : keySite e with
  | none =>
    refine .inl ⟨fun _ h => (by have := hit.symm.trans h.1; contradiction),?_⟩
    unfold keySite at hit
    unfold actionKey
    split <;> try rfl
    all_goals rename_i eq; rw [eq] at hit; contradiction
  | some s =>
    rw [keyRun hit,dispatchRun hit]
    split
    · exact .inr ⟨s,"conflicting name resolutions",⟨hit,.inl (by assumption)⟩,rfl⟩
    split
    · rename_i conflict
      exact .inr ⟨s,"intrinsic or field inherited a resolution",
        ⟨hit,.inr (Bool.and_eq_true _ _ |>.mp conflict)⟩,rfl⟩
    rename_i h₁ h₂
    refine .inl ⟨?_,?_⟩
    · rintro s' ⟨eq,why⟩
      cases hit.symm.trans eq
      exact why.elim h₁ (fun h => h₂ (Bool.and_eq_true _ _ |>.mpr h))
    simp only [Bind.bind,Option.bind,Except.bind]
    cases resolved a s with
    | none => rfl
    | some r =>
      cases r <;> try rfl
      rename_i k
      dsimp only
      split <;> rfl

/-- The checked annotation and the effective replay agree on the
whole type. The recorded RHS may still be before a coercion. -/
def Fits (c : ScanCx) (b : Bool) (te : TypeExpr) (e : Expr) (t : CTy) : Prop :=
  ∃ src z, c.source.get = some src ∧
    (Check.ty te).run { src with cur := c.unit } = .ok (t,z) ∧ replay c b te e = some t

inductive AnnotationIssue (c : ScanCx) (e : Expr) : Bool → TypeExpr → Tag → Prop where
  | scope (miss : ∀ t, ¬ Fits c b te e t) : AnnotationIssue c e b te .annotationScope
  | nat (same : Fits c true te e t) (nested : mentionsNat t = true) :
      AnnotationIssue c e true te .natChoice

def Accepted (c : ScanCx) (e : Expr) (b : Bool) (ann : Option TypeExpr) (w : Option CTy) : Prop :=
  Option.Rel (fun te t => Fits c b te e t ∧ (b = true → mentionsNat t = false)) ann w

variable {ann : Option TypeExpr}

private theorem annotationCases (c : ScanCx) (e : Expr) (b : Bool) (ann : Option TypeExpr) :
    (∃ w, Accepted c e b ann w ∧ annotation c b ann e = .ok w) ∨
    (∃ te tag msg, ann = some te ∧ AnnotationIssue c e b te tag ∧
      annotation c b ann e = stop c te.sp tag msg) := by
  cases ann with
  | none => exact .inl ⟨none,.none,rfl⟩
  | some te =>
    unfold annotation
    cases source : c.source.get with
    | none =>
      refine .inr ⟨te,.annotationScope,"missing declaration scope",rfl,.scope ?_,rfl⟩
      rintro _ ⟨_,_,found,_⟩; rw [source] at found; contradiction
    | some src =>
      dsimp only
      cases checked : (Check.ty te).run {src with cur := c.unit} with
      | error err =>
        refine .inr ⟨te,.annotationScope,"cannot recover checked annotation",rfl,.scope ?_,rfl⟩
        rintro _ ⟨_,_,found,read,_⟩; cases source.symm.trans found
        rw [checked] at read; contradiction
      | ok pair =>
        obtain ⟨t,z⟩ := pair
        dsimp only
        split
        · rename_i agree
          have same : Fits c b te e t := ⟨_,_,source,checked,eq_of_beq agree⟩
          split
          · rename_i nat
            obtain ⟨rfl,yes⟩ := (Bool.and_eq_true _ _).mp nat
            exact .inr ⟨te,.natChoice,"choice or bound step annotation",rfl,.nat same yes,rfl⟩
          · rename_i ok
            exact .inl ⟨some t,.some ⟨same,by simpa using ok⟩,rfl⟩
        · rename_i ne
          refine .inr ⟨te,.annotationScope,"annotation needs its declaration scope",rfl,.scope ?_,rfl⟩
          rintro _ ⟨_,_,found,read,hit⟩
          cases source.symm.trans found
          cases checked.symm.trans read
          exact ne (beq_of_eq hit)

def restricted (a : Cx) (step : Bool) (e : Expr) : Bool :=
  step && ((draw? e).isSome || (boundKey a e).isSome)

structure Eligible (a : Cx) (step : Bool) (q : Pattern) (e : Expr) : Prop where
  name : step = true → (draw? e).isSome = true → (simple q).isNone = false
  key : step = true → draw? e = none → ∀ s, ¬ Collision a e s

inductive BindingIssue (c : ScanCx) (step : Bool) (q : Pattern) (ann : Option TypeExpr)
    (e : Expr) : Span → Tag → Prop where
  | name (action : step = true) (draw : (draw? e).isSome = true)
      (bad : (simple q).isNone = true) : BindingIssue c step q ann e q.sp .choiceName
  | key {s : Span} (action : step = true) (plain : draw? e = none) (why : Collision c e s) :
      BindingIssue c step q ann e s .siteConflict
  | annotation (active : Eligible c step q e) (atType : ann = some te)
      (why : AnnotationIssue c e (restricted c step e) te tag) :
      BindingIssue c step q ann e te.sp tag

def BindingReady (c : ScanCx) (step : Bool) (q : Pattern) (ann : Option TypeExpr)
    (e : Expr) : Prop :=
  Eligible c step q e ∧ ∃ w, Accepted c e (restricted c step e) ann w

variable {q : Pattern} {sp loc : Span} {tag : Tag}

theorem AnnotationIssue.excludes {te b w} (why : AnnotationIssue c e b te tag) :
    ¬ Accepted c e b (some te) w := by
  intro pass
  cases pass with
  | some fit =>
    obtain ⟨same,nat⟩ := fit
    cases why with
    | scope miss => exact miss _ same
    | nat valid yes =>
      obtain ⟨_,_,_,_,read⟩ := same
      obtain ⟨_,_,_,_,hit⟩ := valid
      cases read.symm.trans hit
      exact Bool.noConfusion (yes.symm.trans (nat rfl))

theorem BindingIssue.excludes (why : BindingIssue c step q ann e loc tag) :
    ¬ BindingReady c step q ann e := by
  rintro ⟨ok,w,pass⟩
  cases why with
  | name act draw bad => exact Bool.noConfusion (bad.symm.trans (ok.name act draw))
  | key act plain why => exact ok.key act plain _ why
  | annotation _ atType why =>
    subst ann
    exact why.excludes pass

private theorem annotationStops (ok : Eligible c step q e)
    (bad : annotation c (restricted c step e) ann e = .error p) {ys tail} :
    suffix d c n step (.let_ q ann e sp :: ys) tail = .error p := by
  simp only [suffix,block,List.forIn_cons]
  unfold restricted at bad
  cases step with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Bool.false_and] at bad ⊢
    rw [bad]; rfl
  | true =>
    simp only [↓reduceIte,Bool.true_and] at bad ⊢
    split
    case' h_1 path fn a dom same =>
      split
      case isTrue draw =>
        have good := ok.name rfl (by simp [draw?,same,draw])
        simp [draw?,same,draw] at bad
        simp only [good,Bool.false_eq_true,↓reduceIte,bad]
        rfl
      case' isFalse no =>
        have plain : draw? e = none := by simp [draw?,same,no]
    case' h_2 no =>
      have plain : draw? e = none := by
        unfold draw?
        split
        · rename_i eq; exact False.elim (no _ _ _ _ eq)
        rfl
    all_goals
      rcases keyCases c e with ⟨_,key⟩ | ⟨_,_,clash,_⟩
      · simp only [plain,Option.isSome_none,Bool.false_or] at bad
        rw [key]
        cases h : boundKey c e <;> rw [h] at bad <;>
          simp only [Bind.bind,Except.bind,Option.isSome_none,Option.isSome_some] at bad ⊢ <;>
          rw [bad] <;> rfl
      exact False.elim (ok.key rfl plain _ clash)

private theorem eligibleCases (c : ScanCx) (step : Bool) (q : Pattern)
    (ann : Option TypeExpr) (e : Expr) :
    Eligible c step q e ∨ ∃ loc tag msg, BindingIssue c step q ann e loc tag ∧
      ∀ d n sp ys tail, suffix d c n step (.let_ q ann e sp :: ys) tail = stop c loc tag msg := by
  cases step
  · exact .inl ⟨by simp,by simp⟩
  cases draw : draw? e with
  | some dom =>
    cases name : (simple q).isNone with
    | false => exact .inl ⟨fun _ _ => name,by simp [draw]⟩
    | true =>
      refine .inr ⟨_,_,"one_of binder",.name rfl (by simp [draw]) name,?_⟩
      intro d n sp ys tail
      unfold draw? at draw
      split at draw <;> try contradiction
      rename_i eq
      split at draw <;> try contradiction
      rename_i yes
      simp only [suffix,block,List.forIn_cons,eq,yes,name,↓reduceIte]
      rfl
  | none =>
    rcases keyCases c e with ⟨clean,_⟩ | ⟨s,msg,clash,bad⟩
    · exact .inl ⟨by simp [draw],fun _ _ => clean⟩
    refine .inr ⟨_,_,msg,.key rfl draw clash,?_⟩
    intro d n sp ys tail
    simp only [suffix,block,List.forIn_cons,↓reduceIte]
    split <;> try rfl
    · rename_i eq
      simp [draw?,eq] at draw
      simp [draw,bad,stop]
      rfl
    · rw [bad]; rfl

/-- A binding either reaches its operands or stops at a name, a call
site or an annotation, independently of the suffix and both budgets. -/
theorem bindingCases (c : ScanCx) (step : Bool) (q : Pattern)
    (ann : Option TypeExpr) (e : Expr) :
    BindingReady c step q ann e ∨ ∃ loc tag msg, BindingIssue c step q ann e loc tag ∧
      ∀ d n sp ys tail, suffix d c n step (.let_ q ann e sp :: ys) tail = stop c loc tag msg := by
  rcases eligibleCases c step q ann e with ok | fail
  · rcases annotationCases c e (restricted c step e) ann with ⟨w,fit,_⟩ | ⟨te,t,msg,atType,why,err⟩
    · exact .inl ⟨ok,w,fit⟩
    exact .inr ⟨_,_,msg,.annotation ok atType why,fun _ _ _ _ _ => annotationStops ok err⟩
  exact .inr fail

theorem BindingIssue.rejects {ys tail} (why : BindingIssue c step q ann e loc tag) :
    suffix d c n step (.let_ q ann e sp :: ys) tail ≠ .ok () := by
  intro pass
  rcases bindingCases c step q ann e with ok | ⟨_,_,_,_,fail⟩
  · exact why.excludes ok
  rw [fail] at pass
  contradiction

/-- The payload of a draw may be the special map-generator syntax.
Keep this call opaque until the budget for the map keys is needed. -/
def drawDomain (d : Nat) (c : ScanCx) (n : Nat) (dom : Expr) : Result :=
  match mapsArgs dom with
  | some (keys,vals) => picks (walk d) c n keys vals
  | none => visit d c n (.value dom)

def destination (d : Nat) (c : ScanCx) (n : Nat) (t : CTy) (e : Expr) :=
  dest (walk d) c n t e

def rhs (d : Nat) (c : ScanCx) (n : Nat) (w : Option CTy) (e : Expr) : Result :=
  match w with
  | some t => if mentionsNat t then destination d c n t e else visit d c n (.value e)
  | none => visit d c n (.value e)

def ordinary (d : Nat) (c : ScanCx) (n : Nat) (q : Pattern)
    (w : Option CTy) (e : Expr) : Result := do
  rhs d c (n-1) w e
  if (simple q).isNone then
    let some t := typed c e.sp | missing c e.sp "destructured let"
    pattern c true n t q

def operands (d : Nat) (c : ScanCx) (n : Nat) (step : Bool) (q : Pattern)
    (w : Option CTy) (e : Expr) : Result := do
  if step then
    if let some dom := draw? e then return ← drawDomain d c (n-1) dom
    if let some key := boundKey c e then
      if let some (.action _ t) := c.st.callables.get? key then pattern c true (n-2) t q
      return ← visit d c (n-1) (.action e)
  ordinary d c (n - (if step then 2 else 1)) q w e

variable {w : Option CTy}

theorem Accepted.unique {u} (first : Accepted c e b ann w) (last : Accepted c e b ann u) : w = u := by
  cases first <;> cases last
  case none => rfl
  rename_i fst _ snd
  obtain ⟨⟨_,_,_,_,x⟩,_⟩ := fst
  obtain ⟨⟨_,_,_,_,y⟩,_⟩ := snd
  exact x.symm.trans y

private theorem Accepted.read (h : Accepted c e b ann w) : annotation c b ann e = .ok w := by
  rcases annotationCases c e b ann with ⟨_,other,pass⟩ | ⟨te,t,msg,rfl,why,_⟩
  · rw [h.unique other]; exact pass
  exact False.elim (why.excludes h)

private theorem passBind {α β : Type} {x : α} {f : α → Except Problem β} :
    (Except.ok x >>= f) = f x := rfl

/-- Once the source has selected the binding and checked its annotation,
the operand visit is independent of the rest of the statement loop. -/
theorem operandsRun {ys tail} (ok : Eligible c step q e)
    (fit : Accepted c e (restricted c step e) ann w) :
    suffix d c n step (.let_ q ann e sp :: ys) tail =
      (operands d c n step q w e >>= fun _ =>
        suffix d c (n - stmtCost step (.let_ q ann e sp)) step ys tail) := by
  have read := fit.read
  simp only [suffix,block,List.forIn_cons,stmtCost,operands]
  unfold restricted at read
  cases step with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Bool.false_and] at read ⊢
    rw [read]
    cases simpleName : (simple q).isNone <;> cases w <;>
      simp only [ordinary,rhs,destination,visit,value,simpleName,↓reduceIte,Bool.false_eq_true,
        Bool.not_false,passBind,bind_assoc,pure_bind,Nat.sub_sub]
    all_goals try rfl
    all_goals try split
    all_goals try simp only [bind_assoc,pure_bind]
    all_goals try rfl
    all_goals cases typed c e.sp <;> simp only [bind_assoc,pure_bind,missing] <;> rfl
  | true =>
    simp only [↓reduceIte,Bool.true_and] at read ⊢
    split
    case' h_1 path fn a dom same =>
      split
      case isTrue draw =>
        have good := ok.name rfl (by simp [draw?,same,draw])
        simp [draw?,same,draw] at read
        simp only [draw?,same,draw,good,Bool.false_eq_true,↓reduceIte,read,drawDomain,visit,value]
        cases mapsArgs dom with
        | none => cases walk d c (n-1) (.value dom) <;> rfl
        | some pair =>
          obtain ⟨k,v⟩ := pair
          dsimp only
          cases picks (walk d) c (n-1) k v <;> rfl
      case' isFalse no =>
        have plain : draw? e = none := by simp [draw?,same,no]
    case' h_2 no =>
      have plain : draw? e = none := by
        unfold draw?
        split
        · rename_i eq; exact False.elim (no _ _ _ _ eq)
        rfl
    all_goals
      rcases keyCases c e with ⟨_,key⟩ | ⟨_,_,clash,_⟩
      · simp only [plain,Option.isSome_none,Bool.false_or] at read ⊢
        rw [key]
        cases h : boundKey c e <;> rw [h] at read <;>
          simp only [Option.isSome_none,Option.isSome_some] at read <;>
          simp only [read,visit,bind_assoc,passBind]
        · cases simpleName : (simple q).isNone <;> cases w <;>
            simp only [ordinary,rhs,destination,value,simpleName,↓reduceIte,Bool.false_eq_true,
              Bool.not_true,bind_assoc,pure_bind,visit]
          all_goals try rfl
          all_goals try split
          all_goals try simp only [bind_assoc,pure_bind]
          all_goals try rfl
          all_goals cases typed c e.sp <;> simp only [bind_assoc,pure_bind,missing] <;> rfl
        · split <;> simp only [bind_assoc,pure_bind] <;> rfl
      exact False.elim (ok.key rfl plain _ clash)

theorem destinationRun {t} :
    destination d c n t e = (do
      if natNested t && (c.wantAtRec c.unit e.sp).isNone then
        if let some src := typed c e.sp then conversion c e.sp 64 src t
      expected d c (n-1) e) := by
  unfold destination dest expected
  split <;> first | rfl | split <;> rfl

def Maps (dom keys vals : Expr) : Prop :=
  ∃ pos path fn a b sp,
    dom = .mk (.call (.mk (.path ⟨[⟨"maps",pos⟩],path⟩) fn) [.mk a keys,.mk b vals]) sp

def mapPicks (d : Nat) (c : ScanCx) (n : Nat) (keys vals : Expr) := picks (walk d) c n keys vals

theorem drawRun {dom} :
    ((¬ ∃ keys vals, Maps dom keys vals) ∧ drawDomain d c n dom = visit d c n (.value dom)) ∨
    ∃ keys vals, Maps dom keys vals ∧ drawDomain d c n dom = mapPicks d c n keys vals := by
  unfold drawDomain
  cases map : mapsArgs dom with
  | none =>
    refine .inl ⟨?_,rfl⟩
    rintro ⟨_,_,shape⟩
    have hit := mapsSource.mpr shape
    rw [map] at hit
    contradiction
  | some pair => obtain ⟨k,v⟩ := pair; exact .inr ⟨k,v,mapsSource.mp map,rfl⟩

theorem Maps.run {dom keys vals} (shape : Maps dom keys vals) :
    drawDomain d c n dom = mapPicks d c n keys vals := by
  unfold drawDomain
  rw [mapsSource.mpr shape]
  rfl

theorem picksRun {keys vals} :
    mapPicks d c n keys vals = (do
      visit d c (n-1) (.value keys)
      visit d c (n-1) (.value vals)
      match enumeration c keys with
      | .error msg => stop c keys.sp .openEnumeration msg
      | .ok (.fallback _) => pure ()
      | .ok (.closed count) =>
        budget c keys.sp (n-1-count) "closed map keys"
        if count > 0 then expected d c (n-1-count) vals) := by
  rfl

/-- Dispatch checks a path or a member. The inlining budget belongs
to the whole call or the member, respectively. -/
inductive CallForm : Expr → Span → Option Expr → List Arg → Prop where
  | function {sp : Span} : CallForm (.mk (.call f args) sp) sp none args
  | method {sp : Span} : CallForm (.mk (.method x m args) sp) m.span (some x) args

def inlineCall (d : Nat) := invoke (walk d)

theorem CallForm.dispatch {pos recv args} (form : CallForm e pos recv args) :
    ((∀ s, ¬ Collision c e s) ∧
      visit (d+1) c (n+1) (.action e) = match boundKey c e with
        | some key => inlineCall d c n pos key recv args
        | none => visit d c n (.value e)) ∨
    ∃ s msg, Collision c e s ∧
      visit (d+1) c (n+1) (.action e) = stop c s .siteConflict msg := by
  rcases keyCases c e with ⟨clean,key⟩ | ⟨s,msg,bad,fail⟩
  · refine .inl ⟨clean,?_⟩
    rw [visit,walk]
    change action (walk d) c n e = _
    cases h : boundKey c e <;> rw [h] at key <;>
      cases form <;> simp only [action,Expr.k,key] <;> rfl
  · refine .inr ⟨s,msg,bad,?_⟩
    rw [visit,walk]
    change action (walk d) c n e = _
    cases form <;> simp only [action,Expr.k,fail] <;> rfl

def callScope (c : Cx) (key : String) (f : FnItem) (u : Nat) : ScanCx :=
  callable { Cx.forCall c.st u key f.name.text c.active with recs := c.recs, consts := c.consts }

def actionArgs (f : FnItem) (args : List Arg) (ps : List Check.Ty) :=
  (args.zip (ps.drop f.selfParam.toList.length)).zipIdx

def actionBody (d : Nat) (c : ScanCx) (n : Nat) (key : String) (f : FnItem) (u : Nat)
    (args : List Arg) (ps : List Check.Ty) : Result := do
  for ((.mk _ a,t),i) in actionArgs f args ps do destination d c (n-2-i) t a
  visit d (callScope c key f u) (n-2-args.length) (.block true f.body)

theorem inlineAction {key f u ps t pos recv args}
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (.action ps t)) :
    inlineCall d c n pos key recv args = (do
      budget c pos n "inline call"
      if recv.isSome != f.selfParam.isSome then stop c pos .receiverForm key
      if t == .nat then stop c pos .natActionResult key
      for r in t :: ps do layout c pos r
      if let some x := recv then visit d c (n-1) (.value x)
      if (c.recs.lookup key).isSome || c.active.contains key then stop c pos .actionCycle key
      actionBody d c n key f u args ps) := by
  simp only [inlineCall,invoke,item,sig,pure_bind,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,Bool.true_and]
  cases recv <;> rfl

/-- A choice visits its domains in order, then each arm or the block
with one further unit spent. The empty arm list still pays that unit. -/
def choiceInputs (d : Nat) (c : ScanCx) (n : Nat) (bs : List Binder) : Result := do
  for (b,i) in bs.zipIdx do
    let .mk pat dom _ := b
    if (simple pat).isSome then
      if let .in_ x := dom then
        if let some (keys,vals) := mapsArgs x then
          mapPicks d c (n-i-1) keys vals
          continue
    let _ ← domains (value (walk d)) c (n-i) .set [b]

def choiceBody (d : Nat) (c : ScanCx) (n : Nat) (s : Span) : AnyBody → Result
  | .arms [] => budget c s n "any"
  | .arms xs => do for x in xs do visit d c (n-1) (.action x)
  | .block b => visit d c (n-1) (.block true b)

theorem choiceRun {bs body s} :
    visit (d+1) c (n+1) (.action (.mk (.any bs body) s)) = (do
      choiceInputs d c n bs
      choiceBody d c (n-bs.length) s body) := by
  have paid : budget c s (n+1) "action" = .ok () := rfl
  simp only [visit,walk,action,Expr.k,Expr.sp,paid,Nat.add_sub_cancel,choiceInputs,mapPicks,
    bind_assoc,pure_bind]
  cases body with
  | block => rfl
  | arms xs => cases xs <;> rfl

/-- A map draw with a simple binder takes the indexed picks path.
Every other source uses one ordinary set domain at the same index. -/
def choiceInput (d : Nat) (c : ScanCx) (n : Nat) (b : Binder) : Result := do
  let .mk pat dom _ := b
  if (simple pat).isSome then
    if let .in_ x := dom then
      if let some (keys,vals) := mapsArgs x then
        return ← mapPicks d c (n-1) keys vals
  let _ ← domains (value (walk d)) c n .set [b]

theorem choiceInputsRun {bs} : choiceInputs d c n bs =
    (do for item in bs.zipIdx do choiceInput d c (n-item.2) item.1) := by
  unfold choiceInputs
  congr 2
  funext ⟨⟨pat,dom,sp⟩,i⟩ _
  simp only [choiceInput]
  split
  · split
    · split
      · rfl
      simp only [bind_assoc,pure_bind]
    simp only [bind_assoc,pure_bind]
  simp only [bind_assoc,pure_bind]

inductive ChoiceMap : Binder → Expr → Expr → Prop where
  | draw {sp : Span} (name : (simple pat).isSome = true) (shape : Maps x keys vals) :
      ChoiceMap (.mk pat (.in_ x) sp) keys vals

theorem ChoiceMap.run {b keys vals} (shape : ChoiceMap b keys vals) :
    choiceInput d c n b = mapPicks d c (n-1) keys vals := by
  cases shape with
  | draw name maps => simp only [choiceInput,name,mapsSource.mpr maps,↓reduceIte]

def setInput (d : Nat) (c : ScanCx) (n : Nat) (b : Binder) :=
  domains (value (walk d)) c n .set [b]

theorem choiceOrdinary {b} (plain : ¬ ∃ keys vals, ChoiceMap b keys vals) :
    choiceInput d c n b = (do let _ ← setInput d c n b) := by
  obtain ⟨pat,dom,sp⟩ := b
  simp only [choiceInput]
  split
  · rename_i name
    split
    · split
      · rename_i _ _ h
        exact False.elim (plain ⟨_,_,.draw name (mapsSource.mp h)⟩)
      rfl
    rfl
  rfl

end Failure

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
