import Pipeline.Surface.Tr.Whole.Records.BodySites

/-! Source-side domain and pattern checks for #440. Keep symbolic sets
separate from domains whose values must be listed. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
open _root_.Surface
open Pipeline.Surface.Front (CTy)

def simple : Pattern → Option String
  | .mk (.path ⟨[x], _⟩) _ => some x.text
  | _ => none

def keyMatches (k : Expr) (bs : List Binder) : Bool := Id.run do
  let some names := bs.mapM fun (.mk p _ _) => simple p | return false
  match k.k with
  | .path ⟨[x],_⟩ => return names == [x.text]
  | .tuple ks =>
    let paths := ks.mapM fun e => match e.k with
      | .path ⟨[x],_⟩ => some x.text
      | _ => none
    return names.length >= 2 && paths == some names
  | _ => return false

def budget (c : Cx) (s : Span) (n : Nat) (what : String) : Result := do
  if n == 0 then stop c s .bodyFuel s!"{what} at zero remaining fuel"

/-- Pattern alternatives expand only at the head of the arm queue.
A name in a tuple binding can coincide with a constructor name. -/
def pattern (c : Cx) (binding : Bool) : Nat → CTy → Pattern → Result
  | 0, _, p => stop c p.sp .bodyFuel "pattern"
  | n+1, t, .mk k s => do
    let children (xs : List (Pattern × CTy)) (cost : Nat) := do
      for ((p,a),i) in xs.zipIdx do pattern c binding (n-cost-i) a p
      budget c s (n+1-cost-xs.length) "pattern fields"
    match k with
    | .wild | .int _ | .bool _ => pure ()
    | .bitVec raw => stop c s .bitPattern raw
    | .or _ => stop c s .nestedAlternative "alternative outside arm expansion"
    | .path p =>
      if binding && (ctors c t).any (·.name == Check.pathText p) then
        stop c s .refutableBinding (Check.pathText p)
    | .tuple ps =>
      if let .tuple ts := t then children (ps.zip ts) 1
    | .positional p ps => children (ps.zip ((fields c t p).map (·.ty))) 2
    | .named p ps _ =>
      let fs := fields c t p
      let xs := ps.filterMap fun (x,v) => do
        let f ← fs.find? (·.name == x.text)
        return (v.getD (.mk (.path ⟨[x], x.span⟩) x.span), f.ty)
      children xs 2

/-- Only concrete products need cardinalities. Saturate above the cutoff
to avoid constructing any powerset or map space in the scanner. -/
private def cap (n : Nat) := min n (maxTyVals + 1)

private def boundedPow (base exponent : Nat) : Nat :=
  if base < 2 then base ^ exponent else cap (base ^ min exponent 13)

private def intValue : Nat → Cx → Expr → Option Int
  | 0, _, _ => none
  | n+1, c, e => do
    let sub := intValue n c
    let v ← match e.k with
      | .int v => pure v
      | .unary .neg v => pure (-(← sub v))
      | .path p => do
        let .const key ← resolved c p.span | none
        let d ← c.st.consts.get? key
        intValue n { c with unit := d.valueUnit } (← d.value)
      | .binary op a b => do
        let x ← sub a
        let y ← sub b
        match op with
        | .add => pure (x+y)
        | .sub => pure (x-y)
        | .mul => pure (x*y)
        | .div => if y == 0 then none else pure (x.tdiv y)
        | .rem => if y == 0 then none else pure (x.tmod y)
        | _ => none
      | _ => none
    guard (TypedTLA.inI64b v)
    return v

private def boundValue (c : Cx) (k : String) : Option Int := do
  let (e,u,dec) ← c.st.boundExprs.get? k
  let v ← intValue 1000 { c with unit := u } e
  return if dec then v - 1 else v

private def sizeOfDomain (c : Cx) (s : Span) :
    Nat → CTy → Except Problem (Option Nat)
  | 0, _ => stop c s .bodyFuel "type domain"
  | n+1, t => do
    let size := sizeOfDomain c s n
    let productOf (ts : List CTy) := do
      let mut acc := some 1
      for a in ts do
        let b ← sizeOfDomain c s (n-1) a
        acc := (fun x y => cap (x*y)) <$> acc <*> b
      if acc.any (· > maxTyVals) then stop c s .productSize s!"product exceeds {maxTyVals}"
      pure acc
    match t with
    | .bool => return some 2
    | .range lo hi => return (fun l h => cap (h-l+1).toNat) <$> boundValue c lo <*> boundValue c hi
    | .set a => return boundedPow 2 <$> (← size a)
    | .map k v =>
      let x ← size k
      let y ← size v
      return (fun keys vals => boundedPow (vals+1) keys) <$> x <*> y
    | .tuple ts => productOf ts
    | .option _ | .def_ _ =>
      if let .def_ i := t then
        match c.st.types[i]? with
        | some {kind := .struct fs, ..} => return ← productOf (fs.map (·.ty))
        | some {kind := .atoms xs, ..} => return some xs.length
        | some {kind := .variant _, ..} => pure ()
        | _ => stop c s .unenumerableType s!"type {i}"
      let mut total := some 0
      for k in ctors c t do
        let a ← productOf (k.fields.map (·.ty))
        total := (fun x y => cap (x+y)) <$> total <*> a
      return total
    | _ => stop c s .unenumerableType "no finite domain rule"

abbrev ValueVisit := Cx → Nat → Expr → Result

/-- Walk the bounds in the unit of each canonical expression. The generated
check starts each expression at a new budget. A binder inherits its budget. -/
def bounds (visit : ValueVisit) (c : Cx) (s : Span) (main : Option Nat) :
    Nat → CTy → Result
  | 0, _ => if main.isSome then stop c s .typeCheckDepth "generated check depth 400"
            else stop c s .bodyFuel "type binder"
  | n+1, t => do
    if main.isSome && natNested t then return
    let go := bounds visit c s main n
    match t with
    | .range lo hi =>
      for key in [lo,hi] do
        let some (e,u,_) := c.st.boundExprs.get? key | missing c s s!"range bound {key}"
        visit { c with unit := u } (if main.isSome then 998 else n-2) e
    | .tuple ts => ts.forM go
    | .map a b => go a; go b
    | .seq a | .option a | .set a => go a
    | .def_ i =>
      if c.st.opaqueTys.contains i then return
      match c.st.types[i]? with
      | some {kind := .struct fs, ..} =>
        if main.isNone || c.st.typeUnits[i]? == main then for f in fs do go f.ty
      | some {kind := .variant cs, ..} => for k in cs do for f in k.fields do go f.ty
      | _ => pure ()
    | _ => pure ()

/-- Free source dependencies make a mandatory set enumeration open.
Sequence literals are traversed directly and may contain live variables. -/
private def openDomain (c : Cx) : Nat → Expr → Bool
  | 0, _ => false
  | n+1, e =>
    let go := openDomain c n
    match e.k with
    | .selfValue => true
    | .path p => match resolved c p.span with | some (.local_ _) => true | _ => false
    | .binary _ a b | .index a b | .range a b _ => go a || go b
    | .set xs | .tuple xs | .seq xs => xs.any go
    | .map xs => xs.any (fun (k,v) => go k || go v)
    | .component x .. | .field x _ | .unary _ x => go x
    | .call _ args => args.any fun (.mk _ a) => go a
    | .method x _ args => go x || args.any fun (.mk _ a) => go a
    | .struct _ _ fs base => base.any go || fs.any fun (x,v) =>
      match v with
      | some a => go a
      | none => match resolved c x.span with | some (.local_ _) => true | _ => false
    | _ => false

/-- Count closed integer keys without materializing a range. Repetitions
in a literal set cost just one pick. An open key set uses symbolic choice. -/
def keyCount : Nat → Cx → Expr → Option Nat
  | 0, _, _ => none
  | n+1, c, e => do
    match e.k with
    | .path p =>
      let .const key ← resolved c p.span | none
      let d ← c.st.consts.get? key
      keyCount n { c with unit := d.valueUnit } (← d.value)
    | .range l h incl =>
      let lo ← intValue n c l
      let hi ← intValue n c h
      return (hi - lo + (if incl then 1 else 0)).toNat
    | .set xs =>
      guard (!(typed c e.sp).any fun t => match t with | .set (.bv ..) => true | _ => false)
      return (← xs.mapM (intValue n c)).eraseDups.length
    | _ => none

/-- Recognize a non-quotable value at a concrete element site. A type
alone would reject empty collections even though no value needs quoting. -/
private def unquotable (c : Cx) : Nat → Expr → Bool
  | 0, _ => false
  | n+1, e =>
    let go := unquotable c n
    (typed c e.sp).any Check.isBv || match e.k with
    | .set xs | .tuple xs | .seq xs => xs.any go
    | .map xs => xs.any fun (k,v) => go k || go v
    | .struct _ _ fs _ => fs.any fun (_,v) => v.any go
    | .path p => Id.run do
      let some (.const key) := resolved c p.span | return false
      let some d := c.st.consts.get? key | return false
      return d.value.any (unquotable { c with unit := d.valueUnit } n)
    | _ => false

inductive Mode where
  | set | sequence | sum | choose
  deriving BEq

/-- An empty sequence fold never visits the remaining binders or projection. -/
def domains (visit : ValueVisit) (c : Cx) (fuel : Nat) (mode : Mode) (bs : List Binder) :
    Except Problem Bool := do
  for (.mk p d s, i) in bs.zipIdx do
    let n := fuel - i
    budget c s n "binder"
    if mode == .sequence && (simple p).isNone then stop c s .sequenceBinder "expected a name"
    let some t := c.patTyRec c.unit p.sp | missing c p.sp "binder type"
    layout c p.sp t
    if (simple p).isNone then pattern c true (n-1) t p
    match d with
    | .type _ =>
      bounds visit c s none (n-2) t
      let size ← sizeOfDomain c s (n-2) t
      if mode == .sequence && size == some 0 then return false
    | .in_ e =>
      if let some (.seq _) := typed c e.sp then
        if mode == .sum then stop c e.sp .sequenceSum "sum over Seq"
        if mode == .sequence then
          let .seq xs := e.k | stop c e.sp .sequenceDomain "nonliteral sequence"
          if xs.isEmpty then return false
          for x in xs do visit c (n-2) x
          continue
      visit c (n-2) e
      if mode == .sequence then
        if openDomain c n e then stop c e.sp .openEnumeration "sequence over an open set"
        if unquotable c n e then stop c e.sp .openEnumeration "set element cannot be quoted"
        if keyCount n c e == some 0 then return false
  return true

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
