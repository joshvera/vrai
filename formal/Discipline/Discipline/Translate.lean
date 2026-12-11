import Discipline.Check

/-!
# From IR action bodies to terms

`translate` reads a model action's body (`SpockIR.Step`) as a term of the calculus (`ITm`), or
refuses it with a reason. It is untrusted for the discipline: whatever it builds, `disciplineB`
decides `WT` and `SCommitted` of the result (`Discipline.Check`). It is trusted for meaning
until `Discipline.Faithful` proves that the term means the action.

## The model the translation assumes

A model has **one carrier field**: one field `cf` of the state struct holds the handler (an
interface bound to a handler struct, after substitution), or a map from keys to handlers
(`Map<K, H>`, a **per-key carrier**). The handler's type is the type of `self` of the operations
(actions with an `op` mark). Two carrier fields are refused: the calculus has one live handle.

On a per-key carrier the handle is the whole map, and an operation on the instance at a key is
an operation at that key on it (`OpE.call n (some k) args`, `Discipline.hd`). The surface forms
are fixed: the receiver `s.cf[k]` for a state `s` and a local `k`, which then holds the key
(shape `key`); the result, the instance the operation returned, put back in a yield by
`{..s, cf[k]: h}` (the IR of `State { ..s, cf: s.cf.update(k, h) }`) with the same `s` and `k`;
and in `init`, the constructor's handler put at every key by `{ x -> h for x: D }`, which is an
operation `fill` on the handle (until then the constructor's instance) with the map the IR
builds as its datum.

## Shapes

Each IR local of a frame has a **shape**, what it holds besides data:

* `data`: a value without a handler;
* `st h`: a state, whose carrier field holds the handle `h` (or held it: after an operation,
  `self` keeps its old handler, which nothing may read);
* `hnd h`: the handle `h` itself;
* `pair h`: an operation's result `(h, r)`.

On a per-key carrier:

* `key av`: a datum, the key of the operation whose arguments (key first) the variable `av`
  holds;
* `inst h h₀ av`: the instance the operation at that key returned; the handle `h` is the map of
  the handle `h₀` with this instance put back at the key;
* `pairAt h h₀ av`: such an operation's result `(instance, r)`.

An operation on an `inst` local is one more operation at its key (`ADesc.argsK` reads the key
from `av`); its result is related to the same `h₀` and `av`, since two updates at one key are
the last.

The frame datum is the placeholder environment: what the IR computes when every handler value
is `P`. A local of shape `st h` holds a state whose carrier field holds `P` (or whatever the
placeholder computation put there, which nothing reads); `hnd` and `pair` locals hold `P` and
`(P, r)`.

## Types

`Layout.of` also refuses a model in which a handler's representation could reach data other
than through the carrier: a state field other than the carrier, or an operation's result type,
whose type can hold a handler, and a handler struct literal in a model action or a function.
Without these checks the theorems still hold (the driver must then return the model's
representation, through `HSim`), but surface opacity would not.

## Expressions

An expression is **clean** in a frame (`cleanE`) when it reads no handler: every local it reads
is `data`, except `s.k` for `s : st _` and `k ≠ cf`, `p.1` for `p : pair _`, and a state passed
whole to a function whose body is clean with that parameter a state (`fnsClean`). A clean
expression has the same value in the real and the placeholder environment. The forms that pass
a handler on are fixed:

* `let l = b` for `b` not data (an alias), `let l = p.0` for `p : pair h` (the handle);
* the receiver of an operation: `s.cf` for `s : st h`, or `l : hnd h`;
* `self` passed to a bound model action: `s : st h`;
* a yield: `s : st h`; `{..s, cf: l, …}` with `l : hnd h` and the other updates clean and off
  `cf`; `{..s, …}` with no update of `cf`; `State { …, cf: l, … }` with `l : hnd h`.
-/

namespace Discipline

open SpockIR
open Composed.Source (Var)

/-! ## Op marks -/

/-- An action's `op` mark (`spock_ir::OpSite`). -/
structure OpMark where
  iface : String
  op : String
  res : Bool
  /-- The result type, `T` of `-> (H, T)`. -/
  resTy : Option TyId := none
  /-- Whether it is the interface's constructor (`spock_ir::OpSite::ctor`: it takes no
  `self`). -/
  ctor : Bool := false
  deriving Repr

/-- The `op` marks of a program's actions, read from its JSON (the mirror `SpockIR.Action`
does not keep them). -/
def decodeOpMarks (j : Lean.Json) : Except String (Array (Option OpMark)) := do
  let acts ← arr (← field j "actions")
  let marks ← acts.mapM fun a => match fieldOpt a "op" with
    | none => pure none
    | some m => do
      let i ← str (← field m "interface")
      let o ← str (← field m "op")
      let r ← match fieldOpt m "res" with
        | some t => some <$> nat t
        | none => pure none
      let c ← match fieldOpt m "ctor" with
        | some (.bool b) => pure b
        | some _ => throw "op.ctor is not a Bool"
        | none => pure false
      pure (some { iface := i, op := o, res := r.isSome, resTy := r, ctor := c })
  return marks.toArray

/-! ## The model's handler layout -/

/-- What the translation knows of a model. -/
structure Layout where
  prog : Program
  marks : Array (Option OpMark)
  /-- The handler struct types. -/
  handlers : List TypeId
  /-- The carrier field of the state struct. -/
  cf : Nat
  /-- The handlers' own actions: operations, actions on a handler, and what they bind. -/
  inner : List ActionId
  /-- The interface's constructor (the operation `new`). -/
  ctor : ActionId
  /-- On a per-key carrier (`Map<K, H>`), the key type `K`. -/
  key : Option TyId := none

def Layout.mark (L : Layout) (a : ActionId) : Option OpMark := (L.marks[a]?).getD none

/-- The handler action that implements the operation `n`: the first with its mark. -/
def Layout.impl (L : Layout) (n : OpName) : Option ActionId :=
  (List.range L.marks.size).find? fun a => match L.mark a with
    | some m => m.iface == n.1 && m.op == n.2
    | none => false

def tyDef (p : Program) (t : TyId) : Option TypeId :=
  match p.tys[t]? with
  | some (.defn d) => some d
  | _ => none

/-- Every action a step binds. -/
def Step.binds : Step → List ActionId
  | .yield _ | .stop | .random .. => []
  | .let_ _ _ k | .oneOf _ _ k => Step.binds k
  | .any bs => bindsL bs
  | .ite _ t e => Step.binds t ++ Step.binds e
  | .match_ _ arms => bindsA arms
  | .bind _ a _ k => a :: Step.binds k
where
  bindsL : List Step → List ActionId
    | [] => []
    | b :: bs => Step.binds b ++ bindsL bs
  bindsA : List (Pattern × Step) → List ActionId
    | [] => []
    | (_, b) :: bs => Step.binds b ++ bindsA bs

def closeInner (p : Program) : Nat → List ActionId → List ActionId → List ActionId
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | n + 1, a :: todo, acc =>
    if acc.contains a then closeInner p n todo acc
    else
      let more := match p.actions[a]? with
        | some act => Step.binds act.body
        | none => []
      closeInner p n (more ++ todo) (a :: acc)

/-- Whether values of type `t` can hold a handler of `hs`. A type met again on the way (a
recursive type) holds one only through another path. -/
def tyHolds (p : Program) (hs : List TypeId) : Nat → List TypeId → TyId → Bool
  | 0, _, _ => true
  | n + 1, seen, t => match p.tys[t]? with
    | some (.defn d) =>
      if hs.contains d then true
      else if seen.contains d then false
      else match p.types[d]? with
        | some { kind := .struct fs, .. } => fs.any fun f => tyHolds p hs n (d :: seen) f.ty
        | some { kind := .variant cs, .. } =>
          cs.any fun c => c.fields.any fun f => tyHolds p hs n (d :: seen) f.ty
        | _ => false
    | some (.set e) | some (.seq e) => tyHolds p hs n seen e
    | some (.map k v) => tyHolds p hs n seen k || tyHolds p hs n seen v
    | some (.tuple ts) => ts.any (tyHolds p hs n seen)
    | _ => false

/-- The direct subexpressions of an expression. -/
def Expr.kids : Expr → List Expr
  | .mk k _ =>
    let dom : Domain → List Expr
      | .set e | .seq e => [e]
      | .type _ => []
    match k with
    | .bool _ | .int _ | .atom .. | .const _ | .local_ _ | .bitvec _ => []
    | .field e _ | .component e _ | .unary _ e => [e]
    | .index a b | .binary _ a b => [a, b]
    | .builtin _ es | .call _ es | .struct _ es | .ctor _ _ es | .tuple es | .set es | .seq es
    | .enabled _ es => es
    | .ite a b c => [a, b, c]
    | .match_ s arms => s :: arms.map (·.2)
    | .let_ _ v b => [v, b]
    | .map es => es.flatMap fun (a, b) => [a, b]
    | .update b ups => b :: ups.flatMap fun (path, v) =>
        (path.filterMap fun | .index e => some e | _ => none) ++ [v]
    | .quant _ bs body | .sumOf bs body => bs.flatMap (dom ·.2) ++ [body]
    | .setOf bs f body | .seqOf bs f body => bs.flatMap (dom ·.2) ++ f.toList ++ [body]
    | .choose _ d body | .mapOf _ d body => dom d ++ [body]

/-- Some subexpression of `e` satisfies `q`. -/
def Expr.any (q : Expr → Bool) : Nat → Expr → Bool
  | 0, _ => true
  | n + 1, e => q e || (Expr.kids e).any (Expr.any q n)

/-- The expressions of a step, not those of the steps under it. -/
def Step.exprs : Step → List Expr
  | .yield e => [e]
  | .stop => []
  | .let_ _ v _ => [v]
  | .oneOf _ d _ | .random _ d _ => match d with
    | .set e | .seq e => [e]
    | .type _ => []
  | .any _ => []
  | .ite c _ _ => [c]
  | .match_ s _ => [s]
  | .bind _ _ args _ => args

/-- Some expression of a step body satisfies `q` (fuel-bounded, `true` past it). -/
def Step.anyExpr (q : Expr → Bool) : Nat → Step → Bool
  | 0, _ => true
  | n + 1, s => (Step.exprs s).any (Expr.any q n) || match s with
    | .let_ _ _ k | .oneOf _ _ k | .bind _ _ _ k => Step.anyExpr q n k
    | .any bs => bs.any (Step.anyExpr q n)
    | .ite _ t e => Step.anyExpr q n t || Step.anyExpr q n e
    | .match_ _ arms => arms.any fun (_, b) => Step.anyExpr q n b
    | _ => false

/-- The layout of a model, or why it is outside the calculus. -/
def Layout.of (p : Program) (marks : Array (Option OpMark)) : Except String Layout := do
  let ops := (List.range p.actions.size).filter fun a => ((marks[a]?).getD none).isSome
  let handlers := (ops.filterMap fun a => do
      let act ← p.actions[a]?
      if act.params = 0 then none
      let l ← act.locals[0]?
      tyDef p l.ty).eraseDups
  if handlers.isEmpty then throw "no interface operations"
  let some sd := p.types[p.state]? | throw "no state type"
  let fields ← match sd.kind with
    | .struct fs => pure fs
    | _ => throw "the state is not a struct"
  let isH (t : TyId) : Bool := match tyDef p t with
    | some d => handlers.contains d
    | none => false
  let keyOf (t : TyId) : Option TyId := match p.tys[t]? with
    | some (.map k v) => if isH v then some k else none
    | _ => none
  let cfs := (fields.zipIdx.filter fun (f, _) => isH f.ty || (keyOf f.ty).isSome).map (·.2)
  let cf ← match cfs with
    | [i] => pure i
    | [] => throw "no carrier field in the state"
    | _ => throw s!"{cfs.length} carrier fields: the calculus has one live handle"
  let onHandler := (List.range p.actions.size).filter fun a => match p.actions[a]? with
    | some act => act.params > 0 && (act.locals[0]?.map (isH ·.ty)).getD false
    | none => false
  let inner := closeInner p (p.actions.size * p.actions.size + 1) (ops ++ onHandler) []
  -- Opacity on types: a handler's representation reaches the model only in the carrier field.
  let nT := p.types.size + 1
  for (f, i) in fields.zipIdx do
    if i != cf && tyHolds p handlers nT [] f.ty then
      throw s!"the state field {f.name} can hold a handler outside the carrier field"
  for a in ops do
    match ((marks[a]?).getD none).bind (·.resTy) with
    | some r => if tyHolds p handlers nT [] r then
        throw "an operation whose result can hold a handler"
    | none => pure ()
  let builds (e : Expr) : Bool := match e with
    | .mk (.struct d _) _ => handlers.contains d
    | _ => false
  -- The model's own actions (init, next, actions of the state); handler structs the model does
  -- not bind are dead code here.
  for a in List.range p.actions.size do
    if let some act := p.actions[a]? then
      let ofState := act.params > 0 &&
        (act.locals[0]?.map fun l => tyDef p l.ty == some p.state).getD false
      if a == p.model.init || a == p.model.next || ofState then
        if Step.anyExpr builds 100000 act.body then
          throw s!"{act.name} builds a handler value"
  for fn in p.fns do
    if Expr.any builds 100000 fn.body then throw s!"{fn.name} builds a handler value"
  let ctor ← match ops.filter fun a => (((marks[a]?).getD none).map (·.ctor)).getD false with
    | [a] => pure a
    | cs => throw s!"{cs.length} interface constructors"
  let key := (fields[cf]?).bind fun f => keyOf f.ty
  return { prog := p, marks, handlers, cf, inner, ctor, key }

/-! ## Shapes and clean expressions -/

inductive Shape where
  | data
  | st (h : Var)
  | hnd (h : Var)
  | pair (h : Var)
  | key (av : Var)
  | inst (h h₀ av : Var)
  | pairAt (h h₀ av : Var)
  deriving DecidableEq, Repr

/-- What an expression may read of a local: a key is data, an instance a handler, an
operation's result at a key a pair. -/
def Shape.view : Shape → Shape
  | .key _ => .data
  | .inst h _ _ => .hnd h
  | .pairAt h _ _ => .pair h
  | s => s

abbrev Shapes := List (LocalId × Shape)

def Shapes.get (sh : Shapes) (l : LocalId) : Shape := (sh.lookup l).getD .data

def Shapes.set (sh : Shapes) (l : LocalId) (s : Shape) : Shapes := (l, s) :: sh.filter (·.1 != l)

def Shapes.view (sh : Shapes) : Shapes := sh.map fun (l, s) => (l, s.view)

def Shape.isSt : Shape → Bool
  | .st _ => true
  | _ => false

/-- A function called with a state at the parameters `mask` marks. -/
abbrev FnReq := FnId × List Bool

def exprKind : Expr → ExprKind
  | .mk k _ => k

/-- The locals a pattern binds. -/
def patBinds : Pattern → List LocalId
  | .bind l => [l]
  | .ctor _ _ ps | .tuple ps | .or ps => patsBinds ps
  | _ => []
where
  patsBinds : List Pattern → List LocalId
    | [] => []
    | p :: ps => patBinds p ++ patsBinds ps

/-- `f` on every expression, the requirements concatenated. -/
def cleanAll (f : Expr → Option (List FnReq)) : List Expr → Option (List FnReq)
  | [] => some []
  | e :: es => do return (← f e) ++ (← cleanAll f es)

/-- Whether `e` is clean in the frame `sh` (with carrier field `cf`): `some reqs` with the
functions it passes a state to, or `none`. Binders inside may not rebind a local that is not
data. -/
def cleanE (cf : Nat) (sh : Shapes) : Nat → Expr → Option (List FnReq)
  | 0, _ => none
  | n + 1, .mk k _ =>
    let all := cleanAll (cleanE cf sh n)
    let dom : Domain → Option (List FnReq)
      | .type _ => some []
      | .set e | .seq e => cleanE cf sh n e
    let fresh (ls : List LocalId) : Bool := ls.all fun l => sh.get l == .data
    match k with
    | .bool _ | .int _ | .atom .. | .const _ => some []
    | .local_ l => if sh.get l == .data then some [] else none
    | .field (.mk (.local_ l) _) i => match sh.get l with
      | .data => some []
      | .st _ => if i != cf then some [] else none
      | _ => none
    | .component (.mk (.local_ l) _) i => match sh.get l with
      | .data => some []
      | .pair _ => if i == 1 then some [] else none
      | _ => none
    | .field e _ | .component e _ | .unary _ e => cleanE cf sh n e
    | .index a b | .binary _ a b => all [a, b]
    | .builtin _ es | .struct _ es | .ctor _ _ es | .tuple es | .set es | .seq es => all es
    | .call f args => do
      let mask := args.map fun
        | .mk (.local_ l) _ => (sh.get l).isSt
        | _ => false
      let rs ← all (args.filter fun
        | .mk (.local_ l) _ => !(sh.get l).isSt
        | _ => true)
      return if mask.any id then (f, mask) :: rs else rs
    | .ite a b c => all [a, b, c]
    | .match_ s arms =>
      if fresh (arms.flatMap fun (p, _) => patBinds p) then all (s :: arms.map (·.2)) else none
    | .let_ l v b => if fresh [l] then all [v, b] else none
    | .map es => all (es.flatMap fun (a, b) => [a, b])
    | .update b ups => do
      let idx := ups.flatMap fun (path, _) => path.filterMap fun
        | .index e => some e
        | _ => none
      all (b :: idx ++ ups.map (·.2))
    | .quant _ bs body | .setOf bs none body | .seqOf bs none body | .sumOf bs body =>
      if fresh (bs.map (·.1)) then do
        let ds ← bs.mapM fun (_, d) => dom d
        return ds.flatten ++ (← cleanE cf sh n body)
      else none
    | .setOf bs (some f) body | .seqOf bs (some f) body =>
      if fresh (bs.map (·.1)) then do
        let ds ← bs.mapM fun (_, d) => dom d
        return ds.flatten ++ (← all [f, body])
      else none
    | .choose l d body | .mapOf l d body =>
      if fresh [l] then do return (← dom d) ++ (← cleanE cf sh n body) else none
    | .enabled _ args => all args
    | .bitvec _ => some []

/-- `cleanE` on every expression (structural through `cleanAll`, so that the kernel runs it). -/
def cleanE.all (cf : Nat) (sh : Shapes) (n : Nat) (es : List Expr) : Option (List FnReq) :=
  cleanAll (cleanE cf sh n) es

theorem cleanE.all_nil (cf : Nat) (sh : Shapes) (n : Nat) : cleanE.all cf sh n [] = some [] := rfl

theorem cleanE.all_cons (cf : Nat) (sh : Shapes) (n : Nat) (e : Expr) (es : List Expr) :
    cleanE.all cf sh n (e :: es) = do return (← cleanE cf sh n e) ++ (← cleanE.all cf sh n es) :=
  rfl

def cleanD (cf : Nat) (sh : Shapes) (n : Nat) : Domain → Option (List FnReq)
  | .type _ => some []
  | .set e | .seq e => cleanE cf sh n e

/-- Every function call that needs it has a clean body with its states: the requirements close
(a fixed point over `(function, mask)` pairs). -/
def fnsClean (L : Layout) (n : Nat) : Nat → List FnReq → List FnReq → Except String (List FnReq)
  | 0, _, _ => throw "functions passed a state nest too deep"
  | _ + 1, [], done => pure done
  | m + 1, (f, mask) :: todo, done =>
    if done.contains (f, mask) then fnsClean L n m todo done
    else match L.prog.fns[f]? with
      | none => throw s!"no function {f}"
      | some fn =>
        let sh : Shapes := (mask.zipIdx.filter (·.1)).map fun (_, i) => (i, .st 0)
        match cleanE L.cf sh n fn.body with
        | some rs => fnsClean L n m (rs ++ todo) ((f, mask) :: done)
        | none => throw s!"{fn.name} reads the handler of a state it is passed"

/-! ## The translation -/

abbrev TM := StateT Nat (Except String)

def fresh : TM Var := modifyGet fun n => (n, n + 1)

def refuse {α : Type} (why : String) : TM α := throw why

/-- A frame: its datum, its shapes, the live handle. In `init`, before the interface's
constructor runs, `ctor` is the handle the constructor will give. -/
structure Fr where
  fr : Var
  sh : Shapes
  live : Var
  ctor : Option Var := none

/-- The expression fuel: past any IR nesting. -/
def efuel : Nat := 100000

/-- Check `e` clean, record its function requirements. -/
def needClean (L : Layout) (F : Fr) (e : Expr) (what : String) : StateT (List FnReq) TM Unit := do
  match cleanE L.cf F.sh.view efuel e with
  | some rs => modify (rs ++ ·)
  | none => throw s!"{what} reads a handler"

def needCleanD (L : Layout) (F : Fr) (d : Domain) (what : String) :
    StateT (List FnReq) TM Unit := do
  match cleanD L.cf F.sh.view efuel d with
  | some rs => modify (rs ++ ·)
  | none => throw s!"{what} reads a handler"

/-- The handle a yielded value carries. -/
def yieldHandle (L : Layout) (F : Fr) (e : Expr) : StateT (List FnReq) TM Var := do
  match exprKind e with
  | .local_ s => match F.sh.get s with
    | .st h => pure h
    | _ => throw "a yield of a local that is not a state"
  | .update (.mk (.local_ s) _) ups => match F.sh.get s with
    | .st h0 =>
      let mut h := h0
      let mut seen := false
      for (path, v) in ups do
        match path with
        | [.field i] =>
          if i == L.cf then
            if seen then throw "a yield that sets the carrier field twice"
            seen := true
            match exprKind v with
            | .local_ hl => match F.sh.get hl with
              | .hnd h' => h := h'
              | _ => throw "a yield that puts a non-handler in the carrier field"
            | _ => throw "a yield that puts an expression in the carrier field"
          else needClean L F v "an update"
        | .field i :: rest =>
          if i == L.cf then throw "a yield that updates inside the carrier field"
          for p in rest do
            match p with
            | .index ix => needClean L F ix "an update path"
            | _ => pure ()
          needClean L F v "an update"
        | _ => throw "a yield that updates a state other than by a field"
      pure h
    | _ => throw "a yield that updates a value that is not a state"
  | .struct t fs =>
    if t != L.prog.state then throw "a yield of a struct that is not the state"
    match fs[L.cf]? with
    | none => throw "a state without its carrier field"
    | some c => match exprKind c with
      | .local_ hl => match F.sh.get hl with
        | .hnd h =>
          for (f, i) in fs.zipIdx do
            if i != L.cf then needClean L F f "a state field"
          pure h
        | _ => throw "a state whose carrier field is not a handler"
      | _ => throw "a state whose carrier field is not a local"
  | _ => throw "a yield of an unrecognised form"

/-- `let l = v`: the shape `l` gets. -/
def letShape (L : Layout) (F : Fr) (v : Expr) : StateT (List FnReq) TM Shape := do
  match cleanE L.cf F.sh.view efuel v with
  | some rs => modify (rs ++ ·); pure .data
  | none => match exprKind v with
    | .local_ b => pure (F.sh.get b)
    | .component (.mk (.local_ b) _) 0 => match F.sh.get b with
      | .pair h => pure (.hnd h)
      | .pairAt h hb av => pure (.inst h hb av)
      | _ => throw "a let that takes a handler apart"
    | _ => throw "a let that reads a handler"

/-- A receiver that is the instance an operation at a key returned (a local of shape `inst`):
its handle, the handle it was put back into, and the arguments that hold its key. Such an
operation is one more operation at that key. -/
def instRecv (F : Fr) (e : Expr) : Option (Var × Var × Var) :=
  match exprKind e with
  | .local_ l => match F.sh.get l with
    | .inst h h₀ av => some (h, h₀, av)
    | _ => none
  | _ => none

/-- The receiver of an operation: the live handle, and on a per-key carrier the local that
holds the key (its expression in the receiver, `s.cf[k]`). -/
def receiver (L : Layout) (F : Fr) (e : Expr) :
    StateT (List FnReq) TM (Var × Option (LocalId × Expr)) :=
  let live (h : Var) (key : Option (LocalId × Expr)) :
      StateT (List FnReq) TM (Var × Option (LocalId × Expr)) :=
    if h != F.live then throw "an operation on a handler that an earlier operation consumed"
    else pure (h, key)
  match exprKind e with
  | .field (.mk (.local_ s) _) i =>
    if L.key.isSome then throw "an operation on a per-key carrier, not on its instance at a key"
    else match F.sh.get s with
      | .st h =>
        if i == L.cf then live h none else throw "an operation on a field that is not the carrier"
      | _ => throw "an operation on a field of a value that is not a state"
  | .index (.mk (.field (.mk (.local_ s) _) i) _) ke =>
    if L.key.isNone then throw "an operation on an index of a value"
    else match F.sh.get s, exprKind ke with
      | .st h, .local_ kl =>
        if i != L.cf then throw "an operation on a field that is not the carrier"
        else if (F.sh.get kl).view != .data then throw "an operation at a key that is not data"
        else live h (some (kl, ke))
      | _, _ => throw "an operation at a key that is not a local, or in a value that is not a state"
  | .local_ l => match F.sh.get l with
    | .hnd h => live h none
    | _ => throw "an operation on a local that is not a handler"
  | _ => throw "an operation on an expression that is not a handler"

/-- An expression's type. -/
def exprTy : Expr → TyId
  | .mk _ ty => ty

/-- The yields on a per-key carrier, or `none` for the other forms (`yieldHandle`):

* `{..s, …, cf[k]: h}`, the update at the key last: `h` is the instance the operation at `k`
  returned (`at h₁ h₀ av`, `k : key av`), and the updates before it, a yield of the forms of
  `yieldHandle`, carry the handle `h₀`. The term computes those updates and returns `h₁`, the
  map with the instance put back.
* `State { …, cf: { x -> h for x: D } }` with `h` a handler (the constructor's, in `init`): the
  state with `h` in the carrier field is a yield of `yieldHandle`, and the domain is clean. The
  term computes the map (`fill`'s datum: what the IR computes with the placeholder for `h`) and
  fills the handle with it. -/
def keyedYield (L : Layout) (F : Fr) (e : Expr) : StateT (List FnReq) TM (Option ITm) := do
  if L.key.isNone then return none
  match exprKind e with
  | .update b ups => match ups.getLast? with
    | some ([.field i, .index ke], v) =>
      if i != L.cf then return none
      match exprKind ke, exprKind v with
      | .local_ kl, .local_ hl => match F.sh.get hl, F.sh.get kl with
        | .inst h1 hb av, .key av' =>
          if av != av' then throw "a yield that puts an instance back at another key"
          let e' := Expr.mk (.update b ups.dropLast) (exprTy e)
          let h0 ← yieldHandle L F e'
          if h0 != hb then throw "a yield that puts an instance back into another state"
          let x ← fresh
          return some (.act x (.val e') [F.fr] (.ret x h1))
        | _, _ => throw "a yield that puts a value back at a key that is not the instance an operation at that key returned"
      | _, _ => throw "a yield that puts an expression back at a key that is not a local"
    | _ => return none
  | .struct t fs => match fs[L.cf]? with
    | some c => match exprKind c with
      | .mapOf ml d body => match exprKind body with
        | .local_ hl =>
          if ml == hl then throw "a per-key carrier filled with its own key"
          needCleanD L F d "a per-key carrier's domain"
          let h ← yieldHandle L F (.mk (.struct t (fs.set L.cf body)) (exprTy e))
          let m ← fresh
          let h' ← fresh
          let x0 ← fresh
          let x ← fresh
          return some (.act m (.val c) [F.fr]
            (.fill h' x0 h [m] (.act x (.val e) [F.fr] (.ret x h'))))
        | _ => throw "a per-key carrier filled with an expression that is not a local"
      | _ => return none
    | none => return none
  | _ => return none

/-- Branch on `c ∈ 0..n-1` to the terms `ts`. -/
def chain (c : Var) : Nat → List ITm → ITm
  | _, [] => .ret c c
  | _, [t] => t
  | i, t :: ts => .ite (.idx i) c t (chain c (i + 1) ts)

def isModelAction (L : Layout) (a : ActionId) : Bool :=
  match L.prog.actions[a]? with
  | some act => act.params > 0 &&
      (act.locals[0]?.map fun l => tyDef L.prog l.ty == some L.prog.state).getD false
  | none => false

/-- `f` on every branch, in order. -/
def trAnyWith (f : Step → StateT (List FnReq) TM ITm) :
    List Step → StateT (List FnReq) TM (List ITm)
  | [] => pure []
  | b :: bs => do return (← f b) :: (← trAnyWith f bs)

/-- `f` on every arm's step, in order, each after the step that reads the arm's environment. -/
def trArmsWith (F : Fr) (f : Step → StateT (List FnReq) TM ITm) (m : Var) :
    List (Pattern × Step) → StateT (List FnReq) TM (List ITm)
  | [] => pure []
  | (p, b) :: arms => do
    -- An alternative of an or-pattern that does not match binds nothing, so a local a pattern
    -- binds keeps the shape it has only if that shape is data (`Discipline.Faithful`).
    if !(patBinds p).all (fun l => F.sh.get l == .data) then
      throw "a pattern that binds a local that holds a handler"
    let t ← f b
    return (.act F.fr .second [m] t) :: (← trArmsWith F f m arms)

/-- Translate a step in a frame. `n` is fuel (structural, so that the kernel runs it). -/
def trStep (L : Layout) : Nat → Fr → Step → StateT (List FnReq) TM ITm
  | 0, _, _ => throw "out of translation fuel"
  | n + 1, F, s => match s with
    | .yield e => do
      match ← keyedYield L F e with
      | some t => pure t
      | none =>
        let h ← yieldHandle L F e
        let x ← fresh
        return .act x (.val e) [F.fr] (.ret x h)
    | .stop => do
      let x ← fresh
      return .act x (.choice 0) [] (.ret x F.live)
    | .let_ l v k => do
      let shp ← letShape L F v
      let k' ← trStep L n { F with sh := F.sh.set l shp } k
      return .act F.fr (.letE l v) [F.fr] k'
    | .oneOf l d k => do
      needCleanD L F d "a one_of domain"
      let k' ← trStep L n { F with sh := F.sh.set l .data } k
      return .act F.fr (.oneOf l d) [F.fr] k'
    | .any bs => do
      if bs.isEmpty then
        let x ← fresh
        return .act x (.choice 0) [] (.ret x F.live)
      let c ← fresh
      let ts ← trAnyWith (trStep L n F) bs
      return .act c (.choice bs.length) [] (chain c 0 ts)
    | .ite c t e => do
      needClean L F c "a condition"
      let b ← fresh
      let t' ← trStep L n F t
      let e' ← trStep L n F e
      return .act b (.cond c) [F.fr] (.ite .isTrue b t' e')
    | .match_ sc arms => do
      needClean L F sc "a match scrutinee"
      let m ← fresh
      let ts ← trArmsWith F (trStep L n F) m arms
      return .act m (.arms sc (arms.map (·.1))) [F.fr] (chain m 0 ts)
    | .bind l a args k => do
      match L.mark a with
      | some mk =>
        if mk.ctor then
          if a != L.ctor then throw "a constructor of another interface"
          match F.ctor, args with
          | some h, [] =>
            let k' ← trStep L n { F with sh := F.sh.set l (.hnd h), ctor := none } k
            return .act F.fr (.put l .hnd) [F.fr, F.fr] k'
          | some _, _ => throw "an interface constructor given arguments"
          | none, _ => throw "an interface constructor outside init, or twice on a path"
        if L.impl (mk.iface, mk.op) != some a then
          throw "an operation whose name another handler action also implements"
        let (recv, rest) ← match args with
          | r :: rest => pure (r, rest)
          | [] => throw "an operation without a receiver"
        if let some (h, h₀, av₀) := instRecv F recv then
          if h != F.live then throw "an operation on an instance that an earlier operation consumed"
          for e in rest do needClean L F e "an operation argument"
          let av ← fresh
          let h' ← fresh
          let x ← fresh
          let shp := if mk.res then Shape.pairAt h' h₀ av₀ else .inst h' h₀ av₀
          let k' ← trStep L n { F with sh := F.sh.set l shp, live := h' } k
          return .act av (.argsK rest) [F.fr, av₀]
            (.op h' x (mk.iface, mk.op) true h [av]
              (.act F.fr (.put l (if mk.res then .pair else .hnd)) [F.fr, x] k'))
        let (h, key) ← receiver L F recv
        for e in rest do needClean L F e "an operation argument"
        let av ← fresh
        let h' ← fresh
        let x ← fresh
        match key with
        | none =>
          let k' ← trStep L n
            { F with sh := F.sh.set l (if mk.res then .pair h' else .hnd h'), live := h' } k
          return .act av (.args rest) [F.fr]
            (.op h' x (mk.iface, mk.op) false h [av]
              (.act F.fr (.put l (if mk.res then .pair else .hnd)) [F.fr, x] k'))
        | some (kl, ke) =>
          let sh' := (F.sh.set kl (.key av)).set l
            (if mk.res then .pairAt h' h av else .inst h' h av)
          let k' ← trStep L n { F with sh := sh', live := h' } k
          return .act av (.args (ke :: rest)) [F.fr]
            (.op h' x (mk.iface, mk.op) true h [av]
              (.act F.fr (.put l (if mk.res then .pair else .hnd)) [F.fr, x] k'))
      | none =>
        if L.inner.contains a then throw "a bind of a handler's action that is no operation"
        if !isModelAction L a then throw "a bind of an action that does not take the state"
        let s ← match args with
          | .mk (.local_ s) _ :: _ => pure s
          | _ => throw "a bind of a model action not given a state"
        let h ← match F.sh.get s with
          | .st h => pure h
          | _ => throw "a bind of a model action given a value that is not a state"
        if h != F.live then throw "a bind given a state whose handler an operation consumed"
        for e in args.drop 1 do needClean L F e "an action argument"
        let some callee := L.prog.actions[a]? | throw s!"no action {a}"
        let av ← fresh
        let fr' ← fresh
        if F.ctor.isSome then throw "a bind of a model action before the constructor"
        let body ← trStep L n { fr := fr', sh := [(0, .st h)], live := h } callee.body
        let h' ← fresh
        let x ← fresh
        let k' ← trStep L n { F with sh := F.sh.set l (.st h'), live := h' } k
        return .act av (.args args) [F.fr]
          (.bnd h' x (.act fr' (.frame a) [av] body) (.act F.fr (.put l .data) [F.fr, x] k'))
    | .random .. => throw "a random step"

def trAny (L : Layout) (n : Nat) (F : Fr) (bs : List Step) : StateT (List FnReq) TM (List ITm) :=
  trAnyWith (trStep L n F) bs

def trArms (L : Layout) (n : Nat) (F : Fr) (m : Var) (arms : List (Pattern × Step)) :
    StateT (List FnReq) TM (List ITm) :=
  trArmsWith F (trStep L n F) m arms

/-- A translated action: the term, the data it starts from and its first handle. -/
structure Translated where
  /-- The frame datum, the only data variable at the start. -/
  fr : Var
  /-- The live handle at the start. -/
  ℓ : Var
  /-- `init`: the handle is the interface constructor's result, bound where the body binds it. -/
  init : Bool
  term : ITm
  /-- The functions the term's expressions pass a state to, with the masks, closed under the
  functions their bodies pass a state to (`fnsClean`). -/
  fns : List FnReq

def tfuel : Nat := 100000

/-- Translate the model action `a` (its first parameter the state), or `init`. -/
def translate (L : Layout) (a : ActionId) : Except String Translated := do
  let some act := L.prog.actions[a]? | throw s!"no action {a}"
  let run (x : StateT (List FnReq) TM ITm) : Except String (ITm × List FnReq) :=
    (x.run []).run' 2
  if a == L.prog.model.init then
    if act.params != 0 then throw "init takes parameters"
    let (t, rs) ← run (trStep L tfuel { fr := 0, sh := [], live := 1, ctor := some 1 } act.body)
    let fns ← fnsClean L efuel tfuel rs []
    return { fr := 0, ℓ := 1, init := true, term := t, fns }
  else
    if !isModelAction L a then throw "not an action of the state"
    let (t, rs) ← run (trStep L tfuel { fr := 0, sh := [(0, .st 1)], live := 1 } act.body)
    let fns ← fnsClean L efuel tfuel rs []
    return { fr := 0, ℓ := 1, init := false, term := t, fns }

/-- The actions the check covers: `init`, `next`, and every action whose first parameter is the
state, whatever binds it. `next` is covered even if it is not such an action, so that it is
refused rather than skipped; everything `next` binds is translated inside it. -/
def modelActions (L : Layout) : List ActionId :=
  ((List.range L.prog.actions.size).filter fun a =>
    a == L.prog.model.init || a == L.prog.model.next || isModelAction L a)

end Discipline
