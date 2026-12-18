import Pipeline.Surface.Tr.Whole.Records.BodySites

/-! F0019, #440. Evaluate source observations needed for enumerations.
Only a known cardinality permits mandatory enumeration. A known failure
permits the symbolic maps fallback, but an unknown strategy is a limit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
open _root_.Surface

private inductive Fact where
  | int (i : Int)
  | bool (b : Bool)
  | atom (ty index : Nat)
  | count (size : Nat)
  | unquotable
  deriving BEq

/-- Unknowns must escape even unused let values and arguments. They
cannot inhabit the environment or be hidden by a later known value. -/
private inductive Failure where
  | unknown
  | failed (reason : String)

private abbrev Env := List (String × Fact)
private abbrev Eval := Except Failure Fact

private def checked (i : Int) : Eval :=
  if TypedTLA.inI64b i then .ok (.int i) else .error (.failed "integer outside checked range")

private def scalar : Fact → Bool
  | .int _ | .bool _ | .atom .. => true
  | _ => false

private def combine (op : BinaryOp) (a b : Fact) : Eval := do
  if scalar a && scalar b then
    if op == .eq then return .bool (a == b)
    if op == .ne then return .bool (a != b)
  match op, a, b with
  | .add, .int x, .int y => checked (x+y)
  | .sub, .int x, .int y => checked (x-y)
  | .mul, .int x, .int y => checked (x*y)
  | .div, .int x, .int y => if y == 0 then throw (.failed "division by zero") else checked (x.tdiv y)
  | .rem, .int x, .int y => if y == 0 then throw (.failed "remainder by zero") else checked (x.tmod y)
  | .lt, .int x, .int y => return .bool (x < y)
  | .le, .int x, .int y => return .bool (x ≤ y)
  | .gt, .int x, .int y => return .bool (x > y)
  | .ge, .int x, .int y => return .bool (x ≥ y)
  | .and, .bool true, _ | .or, .bool false, _ | .implies, .bool true, _ => return b
  | _, _, _ => throw .unknown

private def aggregate (xs : List Fact) : Eval :=
  if xs.contains .unquotable then .ok .unquotable else .error .unknown

/-- Check the destination before discarding a value or counting set
elements. A cardinality cannot certify the sign of nested components. -/
private def convert (src : Option Check.Ty) (dst : Check.Ty) (v : Fact) : Eval := do
  if dst == .nat then
    let .int i := v | throw .unknown
    if i < 0 then throw (.failed "negative integer at Nat")
  else if natNested dst && src != some dst then throw .unknown
  return v

private def declared (c : Cx) (e : Expr) (t : Check.Ty) (v : Fact) : Eval :=
  if (c.wantAtRec c.unit e.sp).isSome then .ok v else convert (typed c e.sp) t v

/-- At the outer site a live local is free. A callee instead sees the
evaluated arguments. A lexical self shadows the receiver for paths only. -/
private def observe : Nat → Cx → Env → Option Fact → Expr → Eval
  | 0, _, _, _, _ => .error .unknown
  | n+1, c, env, receiver, e => do
    let go := observe n c env receiver
    let read (s : Span) : Eval := do
      match resolved c s with
      | some (.local_ x) =>
        let value := env.lookup x <|> (if x == "self" then receiver else none)
        let some v := value | throw (.failed s!"free variable {x}")
        return v
      | some (.atom i j) => return .atom i j
      | some (.const k) =>
        let some d := c.st.consts.get? k | throw .unknown
        let some v := d.value | throw .unknown
        let some t := c.st.constTys.get? k | throw .unknown
        let own := { c with unit := d.valueUnit }
        declared own v t (← observe n own [] none v)
      | _ => throw .unknown
    let block (ctx : Cx) (locals : Env) (self : Option Fact) (b : Block) : Eval := do
      let .mk stmts tail _ := b
      let mut scope := locals
      for stmt in stmts do
        let .let_ (.mk pat _) ann v _ := stmt | throw .unknown
        let name ← match pat with
          | .path ⟨[x],_⟩ => pure x.text
          | .wild => pure "_"
          | _ => throw .unknown
        let x ← observe n ctx scope self v
        let x ← match ann with
          | none => pure x
          | some te => do
            let .ok (t,_) := (Check.ty te).run { ctx.st with cur := ctx.unit } | throw .unknown
            declared ctx v t x
        scope := (name, x) :: scope
      observe n ctx scope self tail
    let invoke (s : Span) (recv : Option Fact) (args : List Arg) : Eval := do
      let actual ← args.mapM fun (.mk _ a) => go a
      let some (.fn k) := resolved c s | aggregate actual
      if c.active.contains k then throw .unknown
      let some (f,u) := c.st.fnDefs.get? k | throw .unknown
      let some (.fn ps result) := c.st.callables.get? k | throw .unknown
      let ts := ps.drop recv.toList.length
      if ts.length != args.length || f.params.length != args.length then throw .unknown
      let values ← ((args.zip ts).zip actual).mapM fun ((.mk _ a,t),v) => declared c a t v
      let params := f.params.map fun (.mk x _ _) => x.text
      let scope := params.zip values
      let own := Cx.forCall c.st u k f.name.text c.active
      let .mk _ tail _ := f.body
      declared own tail result (← block own scope recv f.body)
    let v ← match e.k with
      | .int i => checked i
      | .bool b => pure (.bool b)
      | .bitVec _ => pure .unquotable
      | .path p | .genericPath p _ _ => read p.span
      | .selfValue =>
        let some v := receiver | throw (.failed "free receiver")
        pure v
      | .block b => block c env receiver b
      | .if_ cond yes (some no) =>
        match ← go cond with
        | .bool true => block c env receiver yes
        | .bool false => go no
        | _ => throw .unknown
      | .unary .neg (.mk (.int i) _) => checked (-i)
      | .unary op a =>
        match op, ← go a with
        | .neg, .int i => checked (-i)
        | .not, .bool b => pure (.bool !b)
        | _, _ => throw .unknown
      | .binary op a b =>
        let x ← go a
        match op, x with
        | .and, .bool false => pure (.bool false)
        | .or, .bool true | .implies, .bool false => pure (.bool true)
        | _, _ => combine op x (← go b)
      | .range l h incl =>
        match ← go l, ← go h with
        | .int lo, .int hi => pure (.count (hi-lo+(if incl then 1 else 0)).toNat)
        | _, _ => throw .unknown
      | .set xs =>
        let vs ← xs.mapM go
        if vs.all scalar then pure (.count vs.eraseDups.length) else aggregate vs
      | .tuple xs | .seq xs => aggregate (← xs.mapM go)
      | .map xs => aggregate (← (xs.flatMap fun (k,v) => [k,v]).mapM go)
      | .struct _ _ fs base =>
        let inherited ← base.toList.mapM go
        let vals ← fs.mapM fun (id,v) => match v with
          | some x => go x
          | none => read id.span
        aggregate (inherited ++ vals)
      | .call (.mk (.path p) _) args | .call (.mk (.genericPath p _ _) _) args =>
        invoke p.span none args
      | .method x m args => invoke m.span (some (← go x)) args
      | .field x m => invoke m.span (some (← go x)) []
      | .component x .. => discard (go x); throw .unknown
      | .index (.mk (.seq xs) _) i =>
        let vs ← xs.mapM go
        match ← go i with
        | .int j =>
          if j < 0 then throw (.failed "negative sequence index")
          let some v := vs[j.toNat]? | throw (.failed "sequence index out of bounds")
          pure v
        | _ => throw .unknown
      | .index x i => discard (go x); discard (go i); throw .unknown
      | _ => throw .unknown
    if let some w := c.wantAtRec c.unit e.sp then
      let some src := typed c e.sp | throw .unknown
      return ← convert (some src) w v
    if (typed c e.sp).any Check.isBv then return .unquotable
    return v

def boundValue (c : Cx) (k : String) : Option Int := do
  let (e,u,dec) ← c.st.boundExprs.get? k
  let .int v ← (observe 1000 { c with unit := u, key := c.st.boundOwner k } [] none e).toOption | none
  return if dec then v - 1 else v

inductive Enumeration where
  | closed (size : Nat)
  | fallback (reason : String)

def enumeration (c : Cx) (d : Expr) : Except String Enumeration :=
  match observe 1000 c [] none d with
  | .ok (.count n) => .ok (.closed n)
  | .error (.failed msg) => .ok (.fallback msg)
  | .ok .unquotable => .ok (.fallback "set element cannot be quoted")
  | .error .unknown | .ok _ => .error "no known enumeration or cardinality"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
