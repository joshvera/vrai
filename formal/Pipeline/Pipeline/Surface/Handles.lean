import Pipeline.Surface.Ast

/-!
# The handle discipline of the effect form (F0019 S3c)

`elabFx` reads a model with effects as a workload over one ambient handle: an operation is
`FAct.op`, the handler's state is not a value of the workload, and the handle the source
names is `preE`. That reading is the source's own only if the source uses its handle
linearly. A source that operates on a handle twice, drops the handle an operation returned,
or keeps a copy of it means something else in spock (the handle is a value there: the copy is
the old handler state), and a verdict about the effect form would be about another model.

`checkHandles` decides the discipline on the source, for the actions of the state that the
model reaches (its settings and the actions they call), and `elabFx` refuses a model it
does not accept. It follows `formal/Discipline`'s `WT` (opacity and linearity) on the forms
the effect form has, with one live handle:

* the handle is the state's carrier field (`self.net`), a local an operation or `let`
  bound it to, or what `I::new()` made in `init`;
* it is only an operation's receiver (`let (h, r) = h0.op(..)`, `op` declared by the
  interface), renamed by `let h = h0`, or put back in the state the action yields
  (`State { net: h, .. }`, `State { ..self }`, `self`); every other mention is refused;
* a name whose handle was used is used up: a later mention is refused;
* on every path the action yields a state that holds the one live handle: a handle left in a
  local, or a state whose handle moved, is refused;
* a state that holds the handle (`self`, a local bound to `self` or to a state an action
  returned) is read only through its other fields and its functions;
* only the model's `init` (and the actions without `self` it calls) makes a handle, and only
  when none is live.

The commit rule is not part of this check: `FxSafe` decides it per reachable state
(`FxModel.Committed`). Rust's checks (`spock_types/src/effects`) are stricter in places: a
renamed handle whose old name is then used is refused here as there, and dead aliases are
refused here too (`formal/Discipline` accepts them).
-/

namespace Pipeline.Surface.Handles

/-- What a local holds, for the check. Data locals are not listed. -/
inductive Kind where
  /-- the live handle -/
  | handle
  /-- a state that holds the live handle in its carrier field -/
  | live
  /-- a state whose handle moved out; its other fields can be read -/
  | moved
  /-- a name whose handle (or state) was used -/
  | spent
  deriving DecidableEq, Repr

/-- What the check knows about the model. -/
structure Cx where
  /-- the state struct -/
  state : String
  /-- the carrier field's name -/
  carrier : String
  /-- the interface the carrier holds, and its operations with a receiver -/
  iface : String
  ops : List String
  /-- the reads of the handler (`&self`): they leave it as it is, so they take it anywhere -/
  reads : List String := []
  /-- the names a handler is called by: the bound interfaces and their handler structs -/
  handlerNames : List String
  /-- the state's actions and functions -/
  acts : List FnItem

def Cx.fns (cx : Cx) : List FnItem := cx.acts.filter (·.kind == .fn)

abbrev Env := List (String × Kind)

abbrev C := Except String

def Env.kind (env : Env) (x : String) : Option Kind := env.lookup x

def Env.set (env : Env) (x : String) (k : Kind) : Env := (x, k) :: env.filter (·.1 != x)

def Env.drop (env : Env) (x : String) : Env := env.filter (·.1 != x)

/-- The number of live handles: a `handle` local or a `live` state. -/
def Env.lives (env : Env) : Nat :=
  (env.filter fun (_, k) => k == .handle || k == .live).length

def Cx.isState (cx : Cx) (t : String) : Bool := t == cx.state || t == "Self"

def Cx.act? (cx : Cx) (n : String) : Option FnItem :=
  cx.acts.find? fun f => f.name == n && f.kind == .action

/-- The local an expression names: `x` or `self`. -/
def nameOf : Expr → Option String
  | .path [x] => some x
  | .selfValue => some "self"
  | _ => none

def patNames : Nat → Pattern → List String
  | 0, _ => []
  | _ + 1, .path [x] => [x]
  | n + 1, .positional _ ps => ps.flatMap (patNames n)
  | n + 1, .named _ fs _ => fs.flatMap fun
    | (f, none) => [f]
    | (_, some p) => patNames n p
  | n + 1, .tuple ps => ps.flatMap (patNames n)
  | n + 1, .or ps => ps.flatMap (patNames n)
  | _, _ => []

def binderNames (n : Nat) : List Binder → List String
  | [] => []
  | .mk p _ :: bs => patNames n p ++ binderNames n bs

def binderDoms : List Binder → List Expr
  | [] => []
  | .mk _ (.in_ e) :: bs => e :: binderDoms bs
  | .mk _ (.type _) :: bs => binderDoms bs

def stmtExprs : List Stmt → List Expr
  | [] => []
  | .let_ _ _ v :: ss => v :: stmtExprs ss
  | .require c :: ss => c :: stmtExprs ss
  | .requireLet _ v :: ss => v :: stmtExprs ss

def stmtNames (n : Nat) : List Stmt → List String
  | [] => []
  | .let_ p _ _ :: ss => patNames n p ++ stmtNames n ss
  | .requireLet p _ :: ss => patNames n p ++ stmtNames n ss
  | .require _ :: ss => stmtNames n ss

def blockExprs : Block → List Expr
  | .mk ss t => stmtExprs ss ++ [t]

def argExprs : List Arg → List Expr
  | [] => []
  | .mk _ v :: as => v :: argExprs as

/-- The direct subexpressions of an expression, and the names it binds around them. -/
def subs (n : Nat) : Expr → List Expr × List String
  | .tuple es | .set es | .seq es => (es, [])
  | .setOf v bs f | .seqOf v bs f => (v :: binderDoms bs ++ f.toList, binderNames n bs)
  | .map kvs => (kvs.flatMap fun (k, v) => [k, v], [])
  | .mapOf k v bs => (k :: v :: binderDoms bs, binderNames n bs)
  | .struct _ fs b => (fs.filterMap (·.2) ++ b.toList, [])
  | .call c as => (c :: argExprs as, [])
  | .method r _ as => (r :: argExprs as, [])
  | .field b _ | .component b _ | .unary _ b => ([b], [])
  | .index a b | .binary _ a b | .range a b _ => ([a, b], [])
  | .if_ c (.mk ss t) o => (c :: stmtExprs ss ++ t :: o.toList, stmtNames n ss)
  | .match_ s arms => (s :: arms.map fun (.mk _ b) => b,
      arms.flatMap fun (.mk p _) => patNames n p)
  | .block (.mk ss t) | .within _ (.mk ss t) => (stmtExprs ss ++ [t], stmtNames n ss)
  | .quant _ bs (.mk ss t) => (binderDoms bs ++ stmtExprs ss ++ [t], binderNames n bs ++ stmtNames n ss)
  | .any bs (.arms as) => (binderDoms bs ++ as, binderNames n bs)
  | .any bs (.block (.mk ss t)) => (binderDoms bs ++ stmtExprs ss ++ [t], binderNames n bs ++ stmtNames n ss)
  | .random x s (.mk ss t) => (s :: stmtExprs ss ++ [t], x :: stmtNames n ss)
  | .closure ps b => ([b], ps.map fun (.mk x _) => x)
  | _ => ([], [])

/-- The handle as a receiver: a `handle` local, or the carrier field of a `live` state. -/
def Cx.recv? (cx : Cx) (env : Env) : Expr → Option (String × Kind)
  | .path [h] => if env.kind h == some .handle then some (h, .handle) else none
  | .field b f => match nameOf b with
    | some s => if f == cx.carrier && env.kind s == some .live then some (s, .live) else none
    | none => none
  | _ => none

/-- Use the handle up: the local is spent, or the state's handle moved. -/
def use (env : Env) : String × Kind → Env
  | (h, .handle) => env.set h .spent
  | (s, _) => env.set s .moved

def held (env : Env) (x : String) : Bool := (env.kind x).isSome

/-- **Data**: an expression that is no handle. It names no handle and no used-up local, reads
a state that holds a handle only through its other fields and its functions, and makes or
calls no handler. -/
def data (cx : Cx) : Nat → Env → Expr → C Unit
  | 0, _, _ => throw "the handle discipline: out of fuel"
  | n + 1, env, e => do
    match nameOf e with
    | some x => match env.kind x with
      | some .handle => throw s!"{x} holds a {cx.iface}: a handle is only an operation's receiver or put back into the state"
      | some .spent => throw s!"{x} was used up: its {cx.iface} moved"
      | some _ => throw s!"{x} is a state that holds a {cx.iface}: read only its fields and functions"
      | none => return ()
    | none => pure ()
    match e with
    | .field b f =>
      match nameOf b with
      | some s =>
        match env.kind s with
        | some .live | some .moved =>
          if f == cx.carrier then throw s!"{s}.{f} is a {cx.iface}: a handle is only an operation's receiver or put back into the state"
          return ()
        | _ => data cx n env b
      | none => data cx n env b
    | .method r m as =>
      match nameOf r with
      | some s =>
        match env.kind s with
        | some .live | some .moved =>
          if (cx.act? m).isSome then
            throw s!"the action {m} of a state in an expression: call it in a `let` or as the result"
          for a in argExprs as do data cx n env a
        | some .handle =>
          if cx.reads.contains m then for a in argExprs as do data cx n env a
          else for x in r :: argExprs as do data cx n env x
        | _ => for x in r :: argExprs as do data cx n env x
      | none =>
        if (cx.recv? env r).isSome then
          if cx.reads.contains m then
            for a in argExprs as do data cx n env a
            return ()
          throw s!"an operation on the {cx.iface} outside a `let`"
        for x in r :: argExprs as do data cx n env x
    | .call (.path [t, f]) as =>
      if cx.handlerNames.contains t then
        throw s!"{t}::{f} in an expression: only the model's init makes a {cx.iface}, in a `let`"
      if cx.isState t && (cx.act? f).isSome then
        throw s!"the action {f} of the state in an expression: call it in a `let` or as the result"
      for a in argExprs as do data cx n env a
    | .struct [t] _ _ =>
      if cx.handlerNames.contains t then throw s!"{t} \{ .. } makes a handler outside the handler"
      let (es, _) := subs n e
      for x in es do data cx n env x
    | _ =>
      let (es, bound) := subs n e
      if let some x := bound.find? (held env) then
        throw s!"{x} is bound again while it holds a handle or was used up"
      for x in es do data cx n env x

/-- What `let p = v` does to the handle. `acts` collects the state's actions called. -/
structure St where
  env : Env
  acts : List String := []

def bindData (n : Nat) (st : St) (p : Pattern) : C St := do
  let xs := patNames n p
  if let some x := xs.find? fun x => st.env.kind x == some .handle || st.env.kind x == some .live then
    throw s!"{x} is bound again while it holds a handle: the handle is dropped"
  return { st with env := xs.foldl Env.drop st.env }

/-- `let p = v`. -/
def letB (cx : Cx) (mayMake : Bool) (n : Nat) (st : St) (p : Pattern) (v : Expr) : C St := do
  let env := st.env
  -- the handle a pattern binds: `h` or `(h, ..)`
  let handlePat : Pattern → C (String × List Pattern)
    | .path [h] => pure (h, [])
    | .tuple (.path [h] :: rest) => pure (h, rest)
    | .tuple (.wild :: _) => throw s!"the {cx.iface} an operation returned is dropped"
    | _ => throw s!"bind the {cx.iface} an operation returns to a name"
  let afterOp (env : Env) (r : String × Kind) (args : List Expr) : C St := do
    for a in args do data cx n env a
    let env := use env r
    let (h, rest) ← handlePat p
    let st ← rest.foldlM (bindData n) { st with env }
    if st.env.kind h == some .handle || st.env.kind h == some .live then
      throw s!"{h} is bound again while it holds a handle: the handle is dropped"
    return { st with env := st.env.set h .handle }
  match v with
  -- an operation on the handle
  | .method r m as =>
    match cx.recv? env r with
    | some rk =>
      if cx.reads.contains m then
        -- a read: the handle stays live where it was
        for a in argExprs as do data cx n env a
        bindData n st p
      else
      if !cx.ops.contains m then throw s!"{cx.iface} has no operation {m}"
      afterOp env rk (argExprs as)
    | none =>
      -- an action of a state that holds the handle
      match nameOf r with
      | some s =>
        if env.kind s == some .live && (cx.act? m).isSome then
          for a in argExprs as do data cx n env a
          let (x, rest) ← match p with
            | .path [x] => pure (x, [])
            | .tuple (.path [x] :: rest) => pure (x, rest)
            | _ => throw s!"bind the state the action {m} yields to a name"
          let st ← rest.foldlM (bindData n) { st with env := env.set s .spent }
          if st.env.kind x == some .handle || st.env.kind x == some .live then
            throw s!"{x} is bound again while it holds a handle: the handle is dropped"
          return St.mk (st.env.set x .live) (m :: st.acts)
        else
          data cx n env v
          bindData n st p
      | none =>
        data cx n env v
        bindData n st p
  | .call (.path [t, f]) as =>
    if cx.handlerNames.contains t then
      if cx.ops.contains f then
        match as with
        | .mk _ r :: rest =>
          match cx.recv? env r with
          | some rk => afterOp env rk (argExprs rest)
          | none => throw s!"{t}::{f} on something that is not the live {cx.iface}"
        | [] => throw s!"{t}::{f} without its receiver"
      else
        if !mayMake then throw s!"only the model's init makes a {cx.iface}"
        if env.lives != 0 then throw s!"a second {cx.iface}: the calculus has one live handle"
        for a in argExprs as do data cx n env a
        let .path [h] := p | throw s!"bind the {cx.iface} {t}::{f} makes to a name"
        return { st with env := env.set h .handle }
    else if cx.isState t && (cx.act? f).isSome then
      -- an action of the state called by its type: a constructor without `self`
      let some fn := cx.act? f | throw "unreachable"
      if fn.selfParam then throw s!"call the action {f} on a state"
      if env.lives != 0 then throw s!"a second {cx.iface}: {t}::{f} makes a state while one is live"
      if !mayMake then throw s!"only the model's init makes a {cx.iface}"
      for a in argExprs as do data cx n env a
      let .path [x] := p | throw s!"bind the state {t}::{f} yields to a name"
      return St.mk (env.set x .live) (f :: st.acts)
    else
      data cx n env v
      bindData n st p
  | _ =>
    match nameOf v with
    | some y =>
      match env.kind y with
      | some .spent => throw s!"{y} was used up: its {cx.iface} moved"
      | some k =>
        -- a renaming moves the handle (or the state) to the new name
        let .path [x] := p | throw s!"{y} holds a handle: bind it to a name"
        return { st with env := (env.set y .spent).set x k }
      | none => bindData n st p
    | none =>
      match v with
      | .field b f =>
        match nameOf b with
        | some s =>
          if f == cx.carrier && env.kind s == some .live then
            let .path [x] := p | throw s!"bind {s}.{f} to a name"
            return { st with env := (env.set s .moved).set x .handle }
          else
            data cx n env v
            bindData n st p
        | none =>
          data cx n env v
          bindData n st p
      | _ =>
        data cx n env v
        bindData n st p

/-- The handle at the end of a path: none may be live. -/
def closed (cx : Cx) (env : Env) : C Unit :=
  if env.lives == 0 then pure ()
  else throw s!"the {cx.iface} is dropped: put it back into the state the action yields"

mutual
/-- `stmts; tail`, where `tail` is the state the action yields. -/
def block (cx : Cx) (mayMake : Bool) : Nat → St → List Stmt → Expr → C (List String)
  | 0, _, _, _ => throw "the handle discipline: out of fuel"
  | n + 1, st, [], tail => result cx mayMake n st tail
  | n + 1, st, .let_ p _ v :: ss, tail => do
    let st ← letB cx mayMake n st p v
    block cx mayMake n st ss tail
  | n + 1, st, .require c :: ss, tail => do
    data cx n st.env c
    block cx mayMake n st ss tail
  | n + 1, st, .requireLet p v :: ss, tail => do
    data cx n st.env v
    let st ← bindData n st p
    block cx mayMake n st ss tail

/-- The state an action yields: it holds the one live handle. -/
def result (cx : Cx) (mayMake : Bool) : Nat → St → Expr → C (List String)
  | 0, _, _ => throw "the handle discipline: out of fuel"
  | n + 1, st, e => do
    let env := st.env
    match e with
    | .struct [t] fs base =>
      if !cx.isState t then
        data cx n env e
        closed cx env
        return st.acts
      for (f, v) in fs do
        if f != cx.carrier then
          match v with
          | some v => data cx n env v
          | none => data cx n env (.path [f])
      let env ← match fs.lookup cx.carrier with
        | some v =>
          let v := v.getD (.path [cx.carrier])
          match cx.recv? env v with
          | some rk => pure (use env rk)
          | none => match nameOf v with
            | some x => throw s!"{cx.state}.{cx.carrier} gets {x}, which is not the live {cx.iface}"
            | none => throw s!"{cx.state}.{cx.carrier} gets something that is not the live {cx.iface}"
        | none =>
          match base.bind nameOf with
          | some s =>
            if env.kind s == some .live then pure (env.set s .spent)
            else throw s!"{cx.state} \{ ..{s} } without its {cx.carrier}: {s} holds no live {cx.iface}"
          | none => throw s!"{cx.state} \{ .. } without its {cx.carrier}"
      -- the base, if any, may still be read for its other fields
      match base with
      | some b => match nameOf b with
        | some s => if env.kind s == some .live then
            throw s!"two handles in one state: {s} still holds its {cx.iface}"
        | none => data cx n env b
      | none => pure ()
      closed cx env
      return st.acts
    | .if_ c (.mk ss t) (some o) => do
      data cx n env c
      let a ← block cx mayMake n st ss t
      let b ← result cx mayMake n st o
      return a ++ b
    | .if_ _ _ none => throw "an `if` without `else` as an action's result"
    | .match_ s arms => do
      data cx n env s
      let mut acc := st.acts
      for .mk p b in arms do
        let st' ← bindData n st p
        acc := acc ++ (← result cx mayMake n st' b)
      return acc
    | .any bs body => do
      for d in binderDoms bs do data cx n env d
      let st ← (binderNames n bs).foldlM (fun st x => bindData n st (.path [x])) st
      match body with
      | .arms as =>
        let mut acc := st.acts
        for a in as do acc := acc ++ (← result cx mayMake n st a)
        return acc
      | .block (.mk ss t) => block cx mayMake n st ss t
    | .tuple (first :: rest) => do
      -- an action that yields the state and values: the state first
      for x in rest do data cx n env x
      result cx mayMake n st first
    | .block (.mk ss t) => block cx mayMake n st ss t
    | .within _ (.mk ss t) => block cx mayMake n st ss t
    | .random x s (.mk ss t) => do
      data cx n env s
      let st ← bindData n st (.path [x])
      block cx mayMake n st ss t
    | _ =>
      match nameOf e with
      | some s =>
        match env.kind s with
        | some .live => closed cx (env.set s .spent); return st.acts
        | some .moved => throw s!"{s} is a state whose {cx.iface} moved: put the {cx.iface} back into it"
        | some .spent => throw s!"{s} was used up: its {cx.iface} moved"
        | _ => data cx n env e; closed cx env; return st.acts
      | none =>
        -- an action of a live state, or of the state's type, as the result
        let st' ← letB cx mayMake n st (.path ["__result"]) e
        if st'.env.kind "__result" == some .live then
          closed cx (st'.env.set "__result" .spent)
          return st'.acts
        data cx n env e
        closed cx env
        return st.acts
end

/-- One action of the state: `self` holds the live handle, a constructor (no `self`) holds
none and may make one if `mayMake`. Returns the state's actions it calls. -/
def action (cx : Cx) (fuel : Nat) (mayMake : Bool) (f : FnItem) : C (List String) := do
  let env : Env := if f.selfParam then [("self", .live)] else []
  for .mk x _ in f.params do
    if x == "self" then throw "a parameter named self"
  let .mk ss t := f.body
  (block cx (mayMake && !f.selfParam) fuel (St.mk env []) ss t).mapError fun e =>
    s!"{cx.state}::{f.name}: {e}"

/-- The actions of the state a model's settings name. -/
def settingActs (cx : Cx) (n : Nat) : Expr → List String
  | .path [t, f] => if cx.isState t && (cx.act? f).isSome then [f] else []
  | e => match n with
    | 0 => []
    | n + 1 => (subs n e).1.flatMap (settingActs cx n)

/-- The names called as methods in an expression, and the actions and functions of the state
named by a path (`State::f`). -/
def calledNames (cx : Cx) : Nat → Expr → List String
  | 0, _ => []
  | n + 1, e =>
    let here := match e with
      | .method _ m _ => [m]
      | .path [t, f] => if cx.isState t then [f] else []
      | .call (.path [t, f]) _ => if cx.isState t then [f] else []
      | _ => []
    here ++ (subs n e).1.flatMap (calledNames cx n)

/-- A function of the state over `self`: `self` is read only through its fields other than the
carrier and its functions. Under the effect form the carrier holds no handler state, so a
function that reads it, or compares or passes `self`, would mean something else. -/
def function (cx : Cx) (fuel : Nat) (f : FnItem) : C Unit :=
  if !f.selfParam then pure () else
  (data cx fuel [("self", .live)] (.block f.body)).mapError fun e => s!"{cx.state}::{f.name}: {e}"

/-- **The check**: every action of the state the model reaches, from `init` (which may make
the handle) and from the other settings (which may not). -/
def check (cx : Cx) (init : Option String) (others : List String) (settings : List Expr)
    (fuel : Nat) : C Unit := do
  let rec go : Nat → List (String × Bool) → List (String × Bool) → C (List (String × Bool))
    | 0, _, _ => throw "the handle discipline: out of fuel"
    | _ + 1, [], done => pure done
    | k + 1, (a, mk) :: todo, done =>
      if done.contains (a, mk) then go k todo done else do
        let some f := cx.act? a | go k todo ((a, mk) :: done)
        let called ← action cx fuel mk f
        go k (todo ++ called.map (·, mk)) ((a, mk) :: done)
  let reached ← go (fuel * 4) (init.toList.map (·, true) ++ others.map (·, false)) []
  -- the state's functions those actions and the settings call, and the functions they call
  let fns := cx.fns
  let rec close : Nat → List String → List String → List String
    | 0, _, done => done
    | _ + 1, [], done => done
    | k + 1, m :: todo, done =>
      if done.contains m then close k todo done else
      match fns.find? (·.name == m) with
      | some f => close k (todo ++ calledNames cx fuel (.block f.body)) (m :: done)
      | none => close k todo done
  let roots := (reached.filterMap fun (a, _) => cx.act? a).flatMap (fun f => calledNames cx fuel (.block f.body))
    ++ settings.flatMap (calledNames cx fuel)
  for m in close (fuel * 4) roots [] do
    if let some f := fns.find? (·.name == m) then function cx fuel f

end Pipeline.Surface.Handles
