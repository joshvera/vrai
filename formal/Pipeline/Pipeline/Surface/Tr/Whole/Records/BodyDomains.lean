import Pipeline.Surface.Tr.Whole.Records.BodyValues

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
    | .wild =>
      if binding && (ctors c t).any (·.name == "_") then stop c s .refutableBinding "_"
    | .int _ | .bool _ => pure ()
    | .bitVec raw => stop c s .bitPattern raw
    | .or _ => stop c s .nestedAlternative "alternative outside arm expansion"
    | .path p =>
      if binding then
        if (ctors c t).any (·.name == Check.pathText p) then
          stop c s .refutableBinding (Check.pathText p)
      else if (c.lookupCtor t p).isSome then
        -- Even a nullary constructor enters payload and then subPats [].
        children [] 2
    | .tuple ps =>
      if let .tuple ts := t then children (ps.zip ts) 1
    | .positional p ps =>
      let some fs := constructorFields c t p | missing c s "positional constructor"
      children (ps.zip (fs.map (·.ty))) 2
    | .named p ps _ =>
      let some fs := constructorFields c t p | missing c s "named constructor"
      let xs := ps.filterMap fun (x,v) => do
        let f ← fs.find? (·.name == x.text)
        return (v.getD (.mk (.path ⟨[x], x.span⟩) x.span), f.ty)
      children xs 2

/-- Only concrete products need cardinalities. Saturate above the cutoff
to avoid constructing any powerset or map space in the scanner. -/
private def cap (n : Nat) := min n (maxTyVals + 1)

private def boundedPow (base exponent : Nat) : Nat :=
  if base < 2 then base ^ exponent else cap (base ^ min exponent 13)

private def sizeOfDomain (c : Cx) (s : Span) :
    Nat → CTy → Except Problem Nat
  | 0, _ => stop c s .bodyFuel "type domain"
  | n+1, t => do
    let size := sizeOfDomain c s n
    let productOf (ts : List CTy) := do
      let mut acc := 1
      for a in ts do
        let b ← sizeOfDomain c s (n-1) a
        acc := cap (acc*b)
      if acc > maxTyVals then stop c s .productSize s!"product exceeds {maxTyVals}"
      pure acc
    match t with
    | .bool => return 2
    | .range lo hi =>
      let some l := boundValue c lo | stop c s .openEnumeration lo
      let some h := boundValue c hi | stop c s .openEnumeration hi
      return cap (h-l+1).toNat
    | .set a => return boundedPow 2 (← size a)
    | .map k v =>
      let x ← size k
      let y ← size v
      return boundedPow (y+1) x
    | .tuple ts => productOf ts
    | .option _ | .def_ _ =>
      if let .def_ i := t then
        match c.st.types[i]? with
        | some {kind := .struct fs, ..} => return ← productOf (fs.map (·.ty))
        | some {kind := .atoms xs, ..} => return xs.length
        | some {kind := .variant _, ..} => pure ()
        | _ => stop c s .unenumerableType s!"type {i}"
      let mut total := 0
      for k in ctors c t do
        let a ← productOf (k.fields.map (·.ty))
        total := cap (total+a)
      return total
    | _ => stop c s .unenumerableType "no finite domain rule"

/-- The recording key can outlive a declaration boundary (constant
values), or refer to an earlier one (retained bounds). Keep the source
type scope separate from the final state used for annotation replay. -/
structure ScanCx extends Cx where
  source : Thunk (Option Check.St)

instance : Coe ScanCx Cx := ⟨ScanCx.toCx⟩

abbrev ValueVisit := ScanCx → Nat → Expr → Result

/-- Walk the bounds in the unit of each canonical expression. The generated
check starts each expression at a new budget. A binder inherits its budget. -/
def bounds (visit : ValueVisit) (c : ScanCx) (s : Span) (main : Option Nat) :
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
        let scope := c.st.boundContext key
        visit { c with unit := u, key := c.st.boundOwner key, source := Thunk.mk fun _ => some scope }
          (if main.isSome then 998 else n-2) e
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

inductive Mode where
  | set | union | sequence | sum | choose
  deriving BEq

/-- For a closed element type, tyDom spends one unit on Bool or atoms.
Each set layer enters typeDom and then tyDom again. -/
private def outerEnumeration (c : Cx) (s : Span) : CTy → Nat → Result
  | .set t, n => outerEnumeration c s t (n-2)
  | _, n => budget c s n "outer set enumeration"

/-- An empty sequence fold never visits the remaining binders or projection. -/
def domains (visit : ValueVisit) (c : ScanCx) (fuel : Nat) (mode : Mode) (bs : List Binder) :
    Except Problem Bool := do
  let count := bs.length
  for (.mk p d s, i) in bs.zipIdx do
    let n := fuel - i
    budget c s n "binder"
    if mode == .sequence && (simple p).isNone then stop c s .sequenceBinder "expected a name"
    typeSite c p.sp .pattern
    let some t := c.patTyRec c.unit p.sp | missing c p.sp "binder type"
    layout c p.sp t
    if (simple p).isNone then pattern c true (n-1) t p
    match d with
    | .type _ =>
      bounds visit c s none (n-2) t
      let size ← sizeOfDomain c s (n-2) t
      if mode == .sequence && size == 0 then return false
    | .in_ e =>
      if let some (.seq _) := typed c e.sp then
        if mode == .sum then stop c e.sp .sequenceSum "sum over Seq"
        if mode == .sequence then
          let .seq xs := e.k | stop c e.sp .sequenceDomain "nonliteral sequence"
          if xs.isEmpty then return false
          for x in xs do visit c (n-2) x
          continue
      visit c (n-2) e
      -- trUnion probes the type separately from translating the domain.
      -- Exhaustion propagates even when the symbolic union would fit.
      if mode == .union && i+1 < count && c.toCx.closedValues t then
        outerEnumeration c s t (n-1)
      if mode == .sequence then
        match enumeration c e with
        | .error msg | .ok (.fallback msg) => stop c e.sp .openEnumeration msg
        | .ok (.closed 0) => return false
        | .ok (.closed _) => pure ()
  return true

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
