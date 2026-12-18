import Pipeline.Surface.Tr.Whole.Records.BodySites

/-! F0019, #440. Evaluate source observations needed for enumerations.
Only a known cardinality permits mandatory enumeration. A known failure
permits the symbolic maps fallback, but an unknown strategy is a limit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
open _root_.Surface

inductive Fact where
  | int (i : Int)
  | bool (b : Bool)
  | atom (ty index : Nat)
  | count (size : Nat)
  | unquotable
  deriving BEq

/-- Unknowns must escape even unused let values and arguments. They
cannot inhabit the environment or be hidden by a later known value. -/
inductive Failure where
  | unknown
  | failed (reason : String)

abbrev Env := List (String × Fact)
abbrev Eval := Except Failure Fact

def checked (i : Int) : Eval :=
  if TypedTLA.inI64b i then .ok (.int i) else .error (.failed "integer outside checked range")

namespace Observation

def scalar : Fact → Bool
  | .int _ | .bool _ | .atom .. => true
  | _ => false

def combine (op : BinaryOp) (a b : Fact) : Eval := do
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

def aggregate (xs : List Fact) : Eval :=
  if xs.contains .unquotable then .ok .unquotable else .error .unknown

/-- Check the destination before discarding a value or counting set
elements. A cardinality cannot certify the sign of nested components. -/
def convert (src : Option Check.Ty) (dst : Check.Ty) (v : Fact) : Eval := do
  if dst == .nat then
    let .int i := v | throw .unknown
    if i < 0 then throw (.failed "negative integer at Nat")
  else if natNested dst && src != some dst then throw .unknown
  return v

def declared (c : Cx) (e : Expr) (t : Check.Ty) (v : Fact) : Eval :=
  if (c.wantAtRec c.unit e.sp).isSome then .ok v else convert (typed c e.sp) t v

/-- Each helper takes the observation at the remaining depth. Local
paths consult the lexical scope first. Constants start in their own
unit with no locals or receiver. -/
def read (sub : Cx → Env → Option Fact → Expr → Eval)
    (c : Cx) (env : Env) (receiver : Option Fact) (s : Span) : Eval := do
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
    declared own v t (← sub own [] none v)
  | _ => throw .unknown

/-- Statements extend the lexical scope in order. The initializer
and the tail each use the same remaining depth and receiver. -/
def block (sub : Cx → Env → Option Fact → Expr → Eval)
    (ctx : Cx) (locals : Env) (self : Option Fact) (b : Block) : Eval := do
  let .mk stmts tail _ := b
  let mut scope := locals
  for stmt in stmts do
    let .let_ (.mk pat _) ann v _ := stmt | throw .unknown
    let name ← match pat with
      | .path ⟨[x],_⟩ => pure x.text
      | .wild => pure "_"
      | _ => throw .unknown
    let x ← sub ctx scope self v
    let x ← match ann with
      | none => pure x
      | some te => do
        let .ok (t,_) := (Check.ty te).run { ctx.st with cur := ctx.unit } | throw .unknown
        declared ctx v t x
    scope := (name, x) :: scope
  sub ctx scope self tail

/-- Actuals use the caller's scope. The callee starts with its
converted parameters and only the receiver of this invocation. -/
def invoke (sub : Cx → Env → Option Fact → Expr → Eval)
    (c : Cx) (env : Env) (receiver : Option Fact)
    (s : Span) (recv : Option Fact) (args : List Arg) : Eval := do
  let go := sub c env receiver
  let actual ← args.mapM fun (.mk _ a) => go a
  let some (.fn k) := resolved c s | aggregate actual
  if c.active.contains k then throw .unknown
  let some (f,u) := c.st.fnDefs.get? k | throw .unknown
  let some (.fn ps result) := c.st.callables.get? k | throw .unknown
  -- A substituted free variable can leave the receiver fact absent.
  -- The signature still reserves the receiver parameter.
  let ts := ps.drop f.selfParam.toList.length
  if ts.length != args.length || f.params.length != args.length then throw .unknown
  let values ← ((args.zip ts).zip actual).mapM fun ((.mk _ a,t),v) => declared c a t v
  let params := f.params.map fun (.mk x _ _) => x.text
  let scope := params.zip values
  let own := Cx.forCall c.st u k f.name.text c.active
  let .mk _ tail _ := f.body
  declared own tail result (← block sub own scope recv f.body)

def finish (c : Cx) (s : Span) (v : Fact) : Eval := do
  if let some w := c.wantAtRec c.unit s then
    let some src := typed c s | throw .unknown
    return ← convert (some src) w v
  if (typed c s).any Check.isBv then return .unquotable
  return v

/-- Only the outer term matters to rangeExcl and inlineFn. Follow
transparent source forms without evaluating an operand a second time.
A strict term forces the observed failure even at an exclusive end. -/
inductive Head where
  | literal (i : Int)
  | var
  | strict
  | uncertain

def variableAt (c : Cx) (e : Expr) : Bool :=
  (c.wantAtRec c.unit e.sp).isNone && match e.k with
    | .selfValue => true
    | .path p | .genericPath p _ _ => (resolved c p.span).any (· matches .local_ _)
    | _ => false

def inlined (sub : Cx → Expr → Head) (c : Cx) (s : Span) (method : Bool) : Head := Id.run do
  let some (.fn k) := resolved c s | return .uncertain
  let some (f,u) := c.st.fnDefs.get? k | return .uncertain
  if c.active.contains k || f.selfParam.isSome != method || !f.params.isEmpty then
    return .uncertain
  let .mk [] tail _ := f.body | return .strict
  return sub (Cx.forCall c.st u k f.name.text c.active) tail

def head : Nat → Cx → Expr → Head
  | 0, _, _ => .uncertain
  | n+1, c, e =>
    if variableAt c e then .var else
    match e.k with
    | .int i => .literal i
    | .unary .neg (.mk (.int i) _) => .literal (-i)
    | .block (.mk [] tail _) => head n c tail
    | .path p | .genericPath p _ _ =>
      match resolved c p.span with
      | some (.const key) =>
        match c.st.consts.get? key with
        | some d => match d.value with
          | some v => head n {c with unit := d.valueUnit} v
          | none => .uncertain
        | none => .uncertain
      | _ => .uncertain
    | .call (.mk (.path p) _) [] | .call (.mk (.genericPath p _ _) _) [] =>
      inlined (head n) c p.span false
    | .method x m [] | .field x m =>
      if variableAt c x then inlined (head n) c m.span true else .uncertain
    | .binary .. | .unary .. | .if_ .. | .block .. => .strict
    | _ => .uncertain

/-- A variable receiver is substituted directly. If it is free, only
an actual read in the callee fails. Other receivers are let-bound. -/
def member (sub : Cx → Env → Option Fact → Expr → Eval) (n : Nat)
    (c : Cx) (env : Env) (receiver : Option Fact) (x : Expr) (s : Span) (args : List Arg) : Eval :=
  match sub c env receiver x with
  | .ok v => invoke sub c env receiver s (some v) args
  | .error .unknown => .error .unknown
  | .error (.failed msg) =>
    match resolved c s with
    | some (.fn _) => match head n c x with
      | .var => invoke sub c env receiver s none args
      | .uncertain => .error .unknown
      | _ => .error (.failed msg)
    | _ => .error (.failed msg)

/-- rangeExcl replaces just an integer literal with its checked
predecessor. Recover the original exclusive end for counting only. -/
def upper (n : Nat) (c : Cx) (e : Expr) (inclusive : Bool) (result : Eval) : Eval :=
  match inclusive, result with
  | false, .error (.failed _) =>
    match head n c e with
    | .literal i =>
      if !TypedTLA.inI64b i && TypedTLA.inI64b (i-1) then .ok (.int i) else result
    | .var | .strict => result
    | .uncertain => .error .unknown
  | _, _ => result

/-- Unfold one constructor with `rw [observe_mk, Observation.step]`. All recursive calls use the same predecessor depth. -/
def step (n : Nat) (sub : Cx → Env → Option Fact → Expr → Eval)
    (c : Cx) (env : Env) (receiver : Option Fact) (s : Span) (k : ExprKind) : Eval := do
  let go := sub c env receiver
  let v ← match k with
    | .int i => checked i
    | .bool b => pure (.bool b)
    | .bitVec _ => pure .unquotable
    | .path p | .genericPath p _ _ => read sub c env receiver p.span
    | .selfValue =>
      let some v := receiver | throw (.failed "free receiver")
      pure v
    | .block b => block sub c env receiver b
    | .if_ cond yes (some no) =>
      match ← go cond with
      | .bool true => block sub c env receiver yes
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
      let lower ← go l
      match lower, ← upper n c h incl (go h) with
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
        | none => read sub c env receiver id.span
      aggregate (inherited ++ vals)
    | .call (.mk (.path p) _) args | .call (.mk (.genericPath p _ _) _) args =>
      invoke sub c env receiver p.span none args
    | .method x m args => member sub n c env receiver x m.span args
    | .field x m => member sub n c env receiver x m.span []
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
  finish c s v

end Observation

/-- At the outer site a live local is free. A callee instead sees the
evaluated arguments. A lexical self shadows the receiver for paths only. -/
def observe : Nat → Cx → Env → Option Fact → Expr → Eval
  | 0, _, _, _, _ => .error .unknown
  | n+1, c, env, receiver, e =>
    Observation.step n (observe n) c env receiver e.sp e.k

theorem observe_zero (c : Cx) (env : Env) (receiver : Option Fact) (e : Expr) :
    observe 0 c env receiver e = .error .unknown := rfl

theorem observe_succ (n : Nat) (c : Cx) (env : Env) (receiver : Option Fact) (e : Expr) :
    observe (n+1) c env receiver e =
      Observation.step n (observe n) c env receiver e.sp e.k := rfl

section Equations
variable (n : Nat) (c : Cx) (env : Env) (receiver : Option Fact) (s : Span)

/-- Reduce a constructor without unfolding recursive observations.
Unfold `Observation.step` on the right to obtain its transition. -/
theorem observe_mk (k : ExprKind) :
    observe (n+1) c env receiver (.mk k s) = Observation.step n (observe n) c env receiver s k := rfl

theorem observe_block (b : Block) :
    observe (n+1) c env receiver (.mk (.block b) s) =
      (Observation.block (observe n) c env receiver b >>= Observation.finish c s) := rfl

theorem observe_call (p : _root_.Surface.Path) (site : Span) (args : List Arg) :
    observe (n+1) c env receiver (.mk (.call (.mk (.path p) site) args) s) =
      (Observation.invoke (observe n) c env receiver p.span none args >>= Observation.finish c s) := rfl

theorem observe_genericCall (p : _root_.Surface.Path) (ts : List TypeExpr) (member)
    (site : Span) (args : List Arg) :
    observe (n+1) c env receiver (.mk (.call (.mk (.genericPath p ts member) site) args) s) =
      (Observation.invoke (observe n) c env receiver p.span none args >>= Observation.finish c s) := rfl

theorem observe_method (x : Expr) (m : Ident) (args : List Arg) :
    observe (n+1) c env receiver (.mk (.method x m args) s) = (do
      let v ← Observation.member (observe n) n c env receiver x m.span args
      Observation.finish c s v) := rfl

theorem observe_field (x : Expr) (m : Ident) :
    observe (n+1) c env receiver (.mk (.field x m) s) = (do
      let v ← Observation.member (observe n) n c env receiver x m.span []
      Observation.finish c s v) := rfl

theorem Observation.block_nil (sub : Cx → Env → Option Fact → Expr → Eval) (tail : Expr) :
    Observation.block sub c env receiver (.mk [] tail s) = sub c env receiver tail := by
  simp only [Observation.block, List.forIn_nil, pure_bind]

theorem Observation.block_let (sub : Cx → Env → Option Fact → Expr → Eval)
    (x : Ident) (site pat stmt : Span) (v : Expr) (rest : List Stmt) (tail : Expr) :
    Observation.block sub c env receiver
      (.mk (.let_ (.mk (.path ⟨[x],site⟩) pat) none v stmt :: rest) tail s) = (do
        let a ← sub c env receiver v
        Observation.block sub c ((x.text,a) :: env) receiver (.mk rest tail s)) := by
  simp only [Observation.block, List.forIn_cons, pure_bind, bind_assoc]

end Equations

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

theorem enumeration_eq (c : Cx) (e : Expr) :
    enumeration c e = match observe 1000 c [] none e with
    | .ok (.count n) => .ok (.closed n)
    | .error (.failed msg) => .ok (.fallback msg)
    | .ok .unquotable => .ok (.fallback "set element cannot be quoted")
    | .error .unknown | .ok _ => .error "no known enumeration or cardinality" := rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
