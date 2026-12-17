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

private def atType (go : Visit) (c : ScanCx) (fuel : Nat) (e : Expr) : Result := do
  budget c e.sp fuel "expected type"
  match typed c e.sp, e.k with
  | some (.bv ..), .int _ | some (.bv ..), .unary .neg (.mk (.int _) _) => site c e.sp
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

private def record (go : Visit) (c : ScanCx) (n : Nat) (s : Span) (p : Path)
    (fs : List (Ident × Option Expr)) (base : Option Expr) : Result := do
  let some t := typed c s | missing c s "record type"
  if let .option _ := t then stop c s .optionStruct (Check.pathText p)
  let decl := fields c t p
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
  if let some b := base then atType go c n b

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
  for ((.mk _ a,t),i) in (args.zip params).zipIdx do dest go c (n-2-i) t a
  go own (n-2-args.length) (.block step f.body)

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
private def flatChild (tags : List String) : Pattern → Bool
  | .mk .wild _ => true
  | .mk (.path ⟨[x],_⟩) _ => !tags.contains x.text
  | _ => false

private inductive FlatProbe where
  | selected
  | retry
  | exhausted (site : Span)

/-- None skips an unrelated constructor. Only a refused flat strategy
can retry sequentially. Running out of fuel ends the whole match. -/
private def probePattern (name : String) (fields : List (String × List String)) :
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
      let flat := fs.all fun (x,q) => (fields.lookup x.text).any fun tags =>
        flatChild tags (q.getD (.mk (.path ⟨[x],x.span⟩) x.span))
      some (if flat then .selected else .retry)
    | .or alts => alts.findSome? (probePattern name fields n)
    | _ => some .retry

private def sequential (go : Visit) (c : ScanCx) (s : Span) (step : Bool) (t : CTy) :
    Nat → List Arm → Result
  | 0, _ => stop c s .bodyFuel "sequential arms"
  | _+1, [] => pure ()
  | n+1, .mk (.mk (.or alts) _) e sp :: rest =>
    sequential go c s step t n (alts.map (Arm.mk · e sp) ++ rest)
  | n+1, .mk p e _ :: rest => do
    pattern c false n t p
    if step then go c n (.action e) else atType go c n e
    match p with
    | .mk .wild _ | .mk (.path ⟨[],_⟩) _ => return
    | .mk (.path ⟨[x],_⟩) _ =>
      if !(ctors c t).any (·.name == x.text) then return
    | _ => pure ()
    sequential go c s step t n rest

private def matching (go : Visit) (c : ScanCx) (n : Nat) (step : Bool) (x : Expr)
    (arms : List Arm) : Result := do
  value go c n x
  let some t := typed c x.sp | missing c x.sp "scrutinee"
  let cs := ctors c t
  let retry := fun () => sequential go c x.sp step t n arms
  -- The same source names and checked field types drive both matchers.
  -- A whole-value binder selects ordered matching before any flat probe.
  if cs.isEmpty || !flatNames (cs.map (·.name)) arms then return ← retry ()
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
  | .int _ | .bool _ | .selfValue => pure ()
  | .bitVec raw =>
    let digits := if raw.startsWith "-" then raw.drop 1 else raw.toSlice
    unless (digits.takeWhile (fun x => x.isDigit || x == '_')).toString.toList.any Char.isDigit do
      stop c s .bitDigits raw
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
    | .int _ => pure ()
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
    let reached ← domains (value go) c n (if seq then .sequence else .set) bs
    unless reached do return
    let last := n-bs.length-(if seq then 1 else 0)
    atType go c last x
    if let some f := filter then atType go c last f
  | .mapOf k x bs =>
    unless keyMatches k bs do stop c k.sp .mapKey "expected binder name or ordered tuple"
    if let .tuple _ := k.k then
      let _ ← domains (value go) c n .set bs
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
  | .if_ _ _ none | .any .. | .random .. | .try_ _ | .within .. | .lambda ..
  | .guardedMatch .. | .closure .. | .hole => missing c s "not a checked value"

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

private def scanRoot (st : Check.St) (step : Bool) (r : Root) : Result :=
  let c := callable (Cx.forCall st r.unit r.key r.fn.name.text)
  walk 1001 c (if step then 1000 else 999) (.block step r.fn.body)

/-- Start only after a successful recording check. A scan of bodies does
not validate other model settings or replace the whole-model frame. -/
def scan (st : Check.St) : Result := do
  let rs ← roots st
  let c : ScanCx := { st, unit := rs.initial.unit, fn := "type_ok", key := "",
                      source := Thunk.mk fun _ => some st }
  layout c rs.initial.site rs.state
  bounds (value (walk 1001)) c rs.initial.site (some c.unit) 400 rs.state
  scanRoot st true rs.initial
  scanRoot st true rs.next
  for p in rs.tests do scanRoot st false p.val

/-- Preserve checker diagnostics separately from request and body failures. -/
def scanModel (g : Graph) (model : String) : Except Check.Diag Result :=
  (Check.checkModel g model true).map scan

private theorem splitRun {α β : Type} {x : Except Problem α} {f : α → Except Problem β} {y}
    (h : (x >>= f) = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | error _ => contradiction
  | ok _ => exact ⟨_,rfl,h⟩

private theorem suffixRoom {xs : List Stmt} {fuel left : Nat}
    {f : Stmt → Nat → Except Problem (ForInStep Nat)}
    (loop : forIn xs fuel f = .ok left) (last : 0 < left - 1)
    (cost : ∀ x n a, f x n = .ok a → ∃ j, a = .yield j ∧ j ≤ n - 1) :
    xs.length < fuel - 1 := by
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
    rw [List.length_cons]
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
    xs.length < fuel - 1 := by
  unfold block at h
  obtain ⟨z,loop,last⟩ := splitRun h
  refine suffixRoom loop (tailRoom (d := d) (step := step) (e := e) last) ?_
  intro x n a hx
  cases x <;> dsimp only at hx
  -- Follow the statement's successful branches. Even the early
  -- continuations for a draw or bound action spend at least one unit.
  all_goals
    repeat' first
      | contradiction
      | obtain ⟨_,_,hx⟩ := splitRun hx
      | split at hx
      | (cases hx; exact ⟨_,rfl,by omega⟩)

private theorem eachScan {α : Type} {xs : List α} {f : α → Result} {u : PUnit}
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

/-- Every statement spends at least one unit. The scanner must also be
able to enter the tail after the block wrapper. This is the strict bound
used at the start of both statement inductions. -/
theorem scanRoom {st : Check.St} {rs : RequestRoots st} {r : Root} {step : Bool}
    {xs : List Stmt} {e : Expr} {sp}
    (selected : roots st = .ok rs) (ok : scan st = .ok ())
    (member : if step then r = rs.initial ∨ r = rs.next else ∃ p ∈ rs.tests, r = p.val)
    (body : r.fn.body = .mk xs e sp) :
    xs.length < (if step then 999 else 998) := by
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
  have room := blockRoom (d := 999) (step := step) (xs := xs) (e := e) (sp := sp) blockOk
  cases step <;> exact room

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
