import Pipeline.Surface.Tr.Whole.Records.BodySites

/-! F0019, #440. Evaluate source observations needed for enumerations.
A failed evaluation rules out mandatory enumeration. Unknown values supply
no evidence of a failure and cannot trigger a cardinality limit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
open _root_.Surface

private inductive Fact where
  | int (i : Int)
  | bool (b : Bool)
  | atom (ty index : Nat)
  | count (size : Nat)
  | unquotable
  | unknown
  deriving BEq

private abbrev Env := List (String × Fact)
private abbrev Eval := Except String Fact

private def checked (i : Int) : Eval :=
  if TypedTLA.inI64b i then .ok (.int i) else .error "integer outside checked range"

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
  | .div, .int x, .int y => if y == 0 then throw "division by zero" else checked (x.tdiv y)
  | .rem, .int x, .int y => if y == 0 then throw "remainder by zero" else checked (x.tmod y)
  | .lt, .int x, .int y => return .bool (x < y)
  | .le, .int x, .int y => return .bool (x ≤ y)
  | .gt, .int x, .int y => return .bool (x > y)
  | .ge, .int x, .int y => return .bool (x ≥ y)
  | .and, .bool true, _ | .or, .bool false, _ | .implies, .bool true, _ => return b
  | _, _, _ => return .unknown

private def aggregate (xs : List Fact) : Fact :=
  if xs.contains .unquotable then .unquotable else .unknown

/-- At the outer site a live local is free. A callee instead sees the
evaluated arguments. Do not read a branch which the guard skips. -/
private def observe : Nat → Cx → Env → Expr → Eval
  | 0, _, _, _ => .ok .unknown
  | n+1, c, env, e => do
    let go := observe n c env
    let read (s : Span) : Eval := do
      match resolved c s with
      | some (.local_ x) =>
        let some v := env.lookup x | throw s!"free variable {x}"
        return v
      | some (.atom i j) => return .atom i j
      | some (.const k) =>
        let some d := c.st.consts.get? k | return .unknown
        let some v := d.value | return .unknown
        observe n { c with unit := d.valueUnit } [] v
      | _ => return .unknown
    let block (ctx : Cx) (locals : Env) (b : Block) : Eval := do
      let .mk stmts tail _ := b
      let mut scope := locals
      for stmt in stmts do
        let .let_ (.mk (.path ⟨[x],_⟩) _) _ v _ := stmt | return .unknown
        scope := (x.text, ← observe n ctx scope v) :: scope
      observe n ctx scope tail
    let invoke (s : Span) (recv : Option Fact) (args : List Arg) : Eval := do
      let actual ← args.mapM fun (.mk _ a) => go a
      let some (.fn k) := resolved c s | return aggregate actual
      if c.stack.contains k then return .unknown
      let some (f,u) := c.st.fnDefs.get? k | return .unknown
      let params := f.params.map fun (.mk x _ _) => x.text
      let scope := (recv.toList.map ("self", ·)) ++ params.zip actual
      block { c with unit := u, key := k, stack := k :: c.stack } scope f.body
    let v ← match e.k with
      | .int i => checked i
      | .bool b => pure (.bool b)
      | .bitVec _ => pure .unquotable
      | .path p | .genericPath p _ _ => read p.span
      | .selfValue =>
        let some v := env.lookup "self" | throw "free receiver"
        pure v
      | .block b => block c env b
      | .if_ cond yes (some no) =>
        match ← go cond with
        | .bool true => block c env yes
        | .bool false => go no
        | _ => pure .unknown
      | .unary .neg (.mk (.int i) _) => checked (-i)
      | .unary op a =>
        match op, ← go a with
        | .neg, .int i => checked (-i)
        | .not, .bool b => pure (.bool !b)
        | _, _ => pure .unknown
      | .binary op a b =>
        let x ← go a
        match op, x with
        | .and, .bool false => pure (.bool false)
        | .or, .bool true | .implies, .bool false => pure (.bool true)
        | .and, .unknown | .or, .unknown | .implies, .unknown => pure .unknown
        | _, _ => combine op x (← go b)
      | .range l h incl =>
        match ← go l, ← go h with
        | .int lo, .int hi => pure (.count (hi-lo+(if incl then 1 else 0)).toNat)
        | _, _ => pure .unknown
      | .set xs =>
        let vs ← xs.mapM go
        if vs.all scalar then pure (.count vs.eraseDups.length) else pure (aggregate vs)
      | .tuple xs | .seq xs => pure (aggregate (← xs.mapM go))
      | .map xs => pure (aggregate (← (xs.flatMap fun (k,v) => [k,v]).mapM go))
      | .struct _ _ fs base =>
        let inherited ← base.toList.mapM go
        let vals ← fs.mapM fun (id,v) => match v with
          | some x => go x
          | none => read id.span
        pure (aggregate (inherited ++ vals))
      | .call (.mk (.path p) _) args | .call (.mk (.genericPath p _ _) _) args =>
        invoke p.span none args
      | .method x m args => invoke m.span (some (← go x)) args
      | .field x m => invoke m.span (some (← go x)) []
      | .component x .. => discard (go x); pure .unknown
      | .index x i => discard (go x); discard (go i); pure .unknown
      | _ => pure .unknown
    if (typed c e.sp).any Check.isBv then return .unquotable
    return v

def boundValue (c : Cx) (k : String) : Option Int := do
  let (e,u,dec) ← c.st.boundExprs.get? k
  let .int v ← (observe 1000 { c with unit := u } [] e).toOption | none
  return if dec then v - 1 else v

/-- Closed map keys are optional. A set used to build a sequence must
instead evaluate successfully and every element must be quotable. -/
def enumeration (c : Cx) (d : Expr) : Except String (Option Nat) := do
  match ← observe 1000 c [] d with
  | .count n => return some n
  | .unquotable => throw "set element cannot be quoted"
  | _ => return none

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
