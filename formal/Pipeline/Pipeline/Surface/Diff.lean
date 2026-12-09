import Std.Data.TreeSet
import SpockIR.Eval
import Pipeline.Surface.Elab

/-!
# The pointwise diff: `elabModel` against spock's own IR

`elabModel` is a definition, so it is tested, not proved. The test compares the elaborated
Typed TLA model with the IR spock's own front end lowers the same file to
(`tools/spock/ir_dump.rs`), run by the reference evaluator `SpockIR.Ctx` (which the walk diff
compares with the engine). Neither side sees the other's translation.

The IR's states are explored breadth-first. At each state `x`, and at typed states drawn at
random (reachable or not), with `back x` the same state in `elabModel`'s layout:

* **step**: `back` of the IR's successors of `x` is the set of Typed TLA successors of
  `back x`, and one side errs exactly when the other does;
* **predicates**: every `fn f(self) -> Bool` of the state's `impl` has the same value (or
  errs) on both sides, the model's invariants among them;
* **types**: the invariant made from the declared types holds exactly when the IR's value is within its declared types.

Once per model: the initial states, the assumptions, the invariants' names and the deadlock
setting. Because the successor sets agree under `back`, the two reachable sets correspond.
An IR answer of `limit` or `unsupported` is inconclusive, never agreement.
-/

namespace Pipeline.Surface

open TypedTLA (Val)

abbrev IVal := SpockIR.Val

/-- `tup`, on values. -/
def tupV : List Val → Val
  | [] => .bool true
  | [v] => v
  | v :: vs => .pair v (tupV vs)

/-- `payloadOf`, on values. -/
def payloadV : List Val → Val
  | [] => .bool false
  | vs => tupV vs

/-- `inject`, on values. -/
def injectV : Nat → Nat → Val → Val
  | 0, 1, p => p
  | 0, _, p => .inl p
  | i + 1, n + 1, p => .inr (injectV i n p)
  | _, 0, p => p

/-- An IR value in `elabModel`'s layout. -/
partial def back (p : SpockIR.Program) : IVal → Except String Val
  | .bool b => pure (.bool b)
  | .int n => pure (.int n)
  | .atom _ i => pure (.atom i)
  | .struct _ fs => tupV <$> fs.mapM (back p)
  | .tuple es => tupV <$> es.mapM (back p)
  | .ctor t i fs => do
    match p.types[t]? with
    | some { kind := .variant cs, .. } => return injectV i cs.length (payloadV (← fs.mapM (back p)))
    | _ => throw s!"constructor of a type {t} that is not a variant"
  | .set es => do return .set (TypedTLA.canonSet (← es.mapM (back p)))
  | .seq es => Seq.val <$> es.mapM (back p)
  | .map es => do
    return .map (TypedTLA.sortEntries (← es.mapM fun (k, v) => do return (← back p k, ← back p v)))

/-- Whether an IR value is within its declared type: the ranges (RFD0001). -/
partial def inTy (c : SpockIR.Ctx) (t : SpockIR.TyId) (v : IVal) : Bool :=
  let fields (fs : List SpockIR.Field) (vs : List IVal) : Bool :=
    (fs.zip vs).all fun (f, v) => inTy c f.ty v
  match c.prog.tys[t]?, v with
  | some (.range lo hi), .int n =>
    match c.consts[lo]?, c.consts[hi]? with
    | some (.int l), some (.int h) => l ≤ n && n ≤ h
    | _, _ => true
  | some .nat, .int n => 0 ≤ n
  | some (.defn d), .struct _ vs => match c.prog.types[d]? with
    | some { kind := .struct fs, .. } => fields fs vs
    | _ => true
  | some (.defn d), .ctor _ i vs => match c.prog.types[d]? with
    | some { kind := .variant cs, .. } => match cs[i]? with
      | some ctor => fields ctor.fields vs
      | none => true
    | _ => true
  | some (.set e), .set vs => vs.all (inTy c e)
  | some (.seq e), .seq vs => vs.all (inTy c e)
  | some (.map k w), .map es => es.all fun (a, b) => inTy c k a && inTy c w b
  | some (.tuple ts), .tuple vs => (ts.zip vs).all fun (t, v) => inTy c t v
  | _, _ => true

abbrev Gen := StateM Nat

/-- A number below `n` (0 for `n = 0`), from a linear congruential generator. -/
def rand (n : Nat) : Gen Nat := modifyGet fun s =>
  let s' := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((s' >>> 33) % (max n 1), s')

/-- A random value of an IR type. Maps over a small key type are usually total. -/
partial def sample (c : SpockIR.Ctx) (t : SpockIR.TyId) : ExceptT String Gen IVal := do
  let several (k : ExceptT String Gen IVal) : ExceptT String Gen (List IVal) := do
    (List.range (← rand 4)).mapM fun _ => k
  match c.prog.tys[t]? with
  | some .bool => return .bool ((← rand 2) == 1)
  | some .int => return .int ((← rand 5 : Nat) - 1 : Int)
  | some .nat => return .int (← rand 4 : Nat)
  | some (.range lo hi) =>
    match c.consts[lo]?, c.consts[hi]? with
    | some (.int l), some (.int h) => return .int (l + (← rand (h - l + 1).toNat : Nat))
    | _, _ => throw "a range without bounds"
  | some (.defn d) => match c.prog.types[d]? with
    | some { kind := .atoms names, .. } => return .atom d (← rand names.length)
    | some { kind := .struct fs, .. } => return .struct d (← fs.mapM fun f => sample c f.ty)
    | some { kind := .variant cs, .. } => do
      let i ← rand cs.length
      match cs[i]? with
      | some ctor => return .ctor d i (← ctor.fields.mapM fun f => sample c f.ty)
      | none => throw "a variant without constructors"
    | _ => throw "an abstract type"
  | some (.set e) => return SpockIR.Val.mkSet (← several (sample c e))
  | some (.seq e) => return .seq (← several (sample c e))
  | some (.tuple ts) => return .tuple (← ts.mapM (sample c))
  | some (.map k w) => do
    let all : Option (List IVal) := match SpockIR.typeVals c 8 k with
      | .ok ks => if ks.length ≤ 16 then some ks else none
      | .error _ => none
    let keys ← match all with
      | some ks => do
        if (← rand 8) == 0 then ks.filterM fun _ => do return (← rand 2) == 1 else pure ks
      | none => several (sample c k)
    let es ← keys.mapM fun key => do return (key, ← sample c w)
    return .map (es.foldl (fun acc (a, b) => SpockIR.Val.put a b acc) [])
  | _ => throw "a type the sampler does not make"

/-- Two lists hold the same values. -/
def sameSet (a b : List Val) : Bool :=
  let (a, b) := (TypedTLA.canonSet a, TypedTLA.canonSet b)
  a.length == b.length && (a.zip b).all fun (x, y) => Val.cmp x y == .eq

/-- What the diff found. `mismatches` keeps the first few. -/
structure Tally where
  states : Nat := 0
  sampled : Nat := 0
  truncated : Bool := false
  agree : Nat := 0
  inconclusive : Nat := 0
  mismatched : Nat := 0
  mismatches : Array String := #[]
  /-- Predicates compared, and the state functions `elabPred` rejects. -/
  predicates : List String := []
  skipped : List String := []

def Tally.ok (t : Tally) : Tally := { t with agree := t.agree + 1 }
def Tally.unknown (t : Tally) : Tally := { t with inconclusive := t.inconclusive + 1 }
def Tally.bad (t : Tally) (m : String) : Tally :=
  { t with mismatched := t.mismatched + 1,
           mismatches := if t.mismatches.size < 8 then t.mismatches.push m else t.mismatches }

/-- A Boolean answer of either side: a value, an error of the model, or no answer. -/
inductive Ans where
  | val (b : Bool) | err | unknown
  deriving BEq

def Ans.ofIR : SpockIR.M Bool → Ans
  | .ok b => .val b
  | .error (.undefined _) => .err
  | .error _ => .unknown

def Ans.ofTT : TypedTLA.EvalRes → Ans
  | .ok (.bool b) => .val b
  | _ => .err

def Ans.show : Ans → String
  | .val b => toString b | .err => "error" | .unknown => "no answer"

def Tally.answers (t : Tally) (what : String) (ir tt : Ans) : Tally :=
  if ir == .unknown then t.unknown
  else if ir == tt then t.ok
  else t.bad s!"{what}: spock {ir.show}, elab {tt.show}"

/-- The type id of the state struct: the `defn` of `prog.state`. -/
def stateTyOf (p : SpockIR.Program) : Option SpockIR.TyId :=
  (List.range p.tys.size).find? fun i => match p.tys[i]? with
    | some (.defn d) => d == p.state
    | _ => false

/-- Field `i` of an `n`-tuple, on values (`fld`). -/
def fldV : Nat → Nat → Val → Option Val
  | 0, 1, v => some v
  | 0, _, .pair a _ => some a
  | i + 1, n + 1, .pair _ b => fldV i n b
  | _, _, _ => none

/-- An `n`-tuple with field `i` replaced. -/
def setFldV : Nat → Nat → Val → Val → Option Val
  | 0, 1, _, x => some x
  | 0, _, .pair _ b, x => some (.pair x b)
  | i + 1, n + 1, .pair a b, x => (setFldV i n b x).map (.pair a)
  | _, _, _, _ => none

/-- A state in `elabModel`'s layout as a state of the effect form: the workload's state, with
`pre` in the carrier field, paired with the carrier. -/
def splitV (carrier fields : Nat) (s : Val) : Except String Val :=
  match setFldV carrier fields s pre, fldV carrier fields s with
  | some d, some h => pure (.pair d h)
  | _, _ => throw "a state without its carrier field"

/-- One reading of a model, as the diff compares it with the IR: `elabModel`'s, or the
effect form's handler-substituted model. -/
structure Reading where
  model : Model
  state : String
  sig : Sig
  /-- The model's invariants, by name. -/
  invNames : List String
  /-- The invariants made from the declared types; all hold where the IR's value is typed. -/
  types : List TExpr
  /-- A state in `elabModel`'s layout, in this reading's. -/
  place : Val → Except String Val := pure
  /-- A function of the state over `self`, on this reading's state. -/
  pred : TExpr → TExpr := id

def Reading.plain (e : Elabd) : Reading :=
  { model := e.model, state := e.state, sig := e.sig
    invNames := e.invNames.filter (· != typesName)
    types := ((e.invNames.zip e.model.invs).lookup typesName).toList }

def Reading.fx (e : FxElabd) : Reading :=
  let isTypes (n : String) : Bool := n == typesName || n == handlerTypesName
  { model := e.model.subst, state := e.state, sig := e.sig
    invNames := e.invNames.filter (!isTypes ·)
    types := (e.invNames.zip e.model.subst.invs).filterMap fun (n, φ) =>
      if isTypes n then some φ else none
    place := splitV e.carrier e.fields, pred := fxMap }

/-- The reading the diff is asked for. -/
def readingOf (fx : Bool) (file : File) (deps : List (String × File)) (name : String) :
    Except String Reading :=
  if fx then Reading.fx <$> elabFxFull file name defaultFuel deps
  else Reading.plain <$> elabFull file name defaultFuel deps

/-- Both sides of a model, and the predicates they share. -/
structure Sides where
  ctx : SpockIR.Ctx
  r : Reading
  preds : List (String × SpockIR.FnId × TExpr)
  /-- The state's type in the IR. -/
  stateTy : Option SpockIR.TyId

def Sides.model (s : Sides) : Model := s.r.model

/-- An IR state in the reading's layout. -/
def Sides.toState (d : Sides) (x : IVal) : Except String Val :=
  Pipeline.Surface.back d.ctx.prog x >>= d.r.place

/-- The conjunction of the declared-types invariants. -/
def Ans.all (as : List Ans) : Ans :=
  if as.contains .err then .err else .val (as.all (· == .val true))

/-- Compare one state: its step, the shared predicates and its types. Returns the IR's
successors, to explore. -/
def Sides.at (d : Sides) (t : Tally) (what : String) (x : IVal) : Tally × List IVal :=
  match d.toState x with
  | .error e => (t.bad s!"{what}: {e}", [])
  | .ok s =>
    let ρ := Model.env s
    let t := d.preds.foldl (fun t (name, f, φ) =>
      t.answers s!"{what} {name}" (.ofIR (d.ctx.predicate f x)) (.ofTT (TypedTLA.eval ρ φ))) t
    let t := match d.r.types, d.stateTy with
      | [], _ | _, none => t
      | φs, some st =>
        t.answers s!"{what} {typesName}" (.val (inTy d.ctx st x))
          (.all (φs.map fun φ => .ofTT (TypedTLA.eval ρ φ)))
    let (succs, err) := evA ρ d.model.next
    match d.ctx.successors x with
    | .error (.undefined m) =>
      (if err then t.ok else t.bad s!"{what} step: spock errs ({m}), elab does not", [])
    | .error _ => (t.unknown, [])
    | .ok xs =>
      if err then (t.bad s!"{what} step: elab errs, spock does not", xs) else
      match xs.mapM d.toState with
      | .error e => (t.bad s!"{what} step: {e}", xs)
      | .ok ys =>
        (if sameSet ys succs then t.ok
         else t.bad s!"{what} step: spock has {(TypedTLA.canonSet ys).length} successors, elab {(TypedTLA.canonSet succs).length}", xs)

/-- Pair the two sides, or say why they cannot be compared. -/
def Sides.make (file : File) (deps : List (String × File)) (name : String)
    (prog : SpockIR.Program) (fx : Bool := false) : Except String (Sides × Tally) := do
  let elabd ← readingOf fx file deps name
  let ctx ← match SpockIR.Ctx.load prog with
    | .ok c => pure c
    | .error e => throw s!"spock's constants: {e.msg}"
  let fns := match elabd.sig.items.findSome? fun
      | .impl t fs => if t == elabd.state then some fs else none
      | _ => none with
    | some fs => fs
    | none => []
  -- every `fn f(self) -> Bool` of the state that both sides have
  let cands := (List.range prog.fns.size).filterMap fun i => do
    let f ← prog.fns[i]?
    let short ← (f.name.dropPrefix? (elabd.state ++ "::")).map (·.toString)
    let src ← fns.find? (·.name == short)
    if f.params == 1 && src.selfParam && src.params.isEmpty && src.kind == .fn then
      match prog.tys[f.ret]? with
      | some .bool => some (short, i)
      | _ => none
    else none
  let (preds, skipped) := cands.foldl (fun (ps, sk) (short, i) =>
    match elabPred elabd.sig defaultFuel (.path [elabd.state, short]) with
    | .ok φ => (ps ++ [(short, i, elabd.pred φ)], sk)
    | .error e => (ps, sk ++ [s!"{short}: {e}"])) (([] : List (String × SpockIR.FnId × TExpr)), ([] : List String))
  let d : Sides := { ctx, r := elabd, preds, stateTy := stateTyOf prog }
  let mut t : Tally := { predicates := preds.map (·.1), skipped }
  -- settings
  let irInvs := prog.model.invariants.filterMap fun f => prog.fns[f]?.map (·.name)
  let ourInvs := elabd.invNames.map (elabd.state ++ "::" ++ ·)
  t := if irInvs == ourInvs then t.ok else t.bad s!"invariants: spock {irInvs}, elab {ourInvs}"
  t := if prog.model.deadlock == d.model.deadlock then t.ok
       else t.bad s!"deadlock: spock {prog.model.deadlock}, elab {d.model.deadlock}"
  if prog.model.assumptions.length != d.model.assumes.length then
    t := t.bad "assumptions: a different number"
  else
    for (f, φ) in prog.model.assumptions.zip d.model.assumes do
      let ir : SpockIR.M Bool := do
        let some fn := prog.fns[f]? | throw (.unsupported "no function")
        (← SpockIR.eval ctx SpockIR.maxDepth (SpockIR.Env.new fn.locals.length) fn.body).asBool
      t := t.answers "assumption" (.ofIR ir) (.ofTT (TypedTLA.eval (fun _ => none) φ))
  return (d, t)

/-- The diff of one model: at most `maxStates` reachable states, breadth-first, and
`samples` random typed states. With `maxStates = 0` the initial states are not computed
(the reference evaluator sorts them quadratically), only the samples compared. `deps` are
the files the model's file uses, by module name. -/
def diff (file : File) (deps : List (String × File)) (name : String) (prog : SpockIR.Program)
    (maxStates samples seed : Nat) (fx : Bool := false) : Except String Tally := do
  let (d, t0) ← Sides.make file deps name prog fx
  let mut t := t0
  -- initial states
  let (inits, initErr) := evA (fun _ => none) d.model.init
  let mut queue : Array IVal := #[]
  let mut seen : Std.TreeSet IVal SpockIR.Val.cmp := {}
  match (if maxStates == 0 then .ok [] else d.ctx.initStates) with
  | .error (.undefined m) =>
    t := if initErr then t.ok else t.bad s!"init: spock errs ({m}), elab does not"
  | .error _ => t := t.unknown
  | .ok xs =>
    match xs.mapM d.toState with
    | .error e => t := t.bad s!"init: {e}"
    | .ok ys =>
      t := if maxStates == 0 then t else if !initErr && sameSet ys inits then t.ok
           else t.bad s!"init: spock has {(TypedTLA.canonSet ys).length} states, elab {(TypedTLA.canonSet inits).length}{if initErr then " and errs" else ""}"
    for x in xs do
      if !seen.contains x then
        seen := seen.insert x; queue := queue.push x
  -- the reachable states
  let mut k := 0
  while k < queue.size do
    if k ≥ maxStates then
      t := { t with truncated := true }
      break
    let x := queue[k]!
    k := k + 1
    let (t', succs) := d.at t s!"state {k}" x
    t := t'
    for y in succs do
      if !seen.contains y then
        seen := seen.insert y; queue := queue.push y
  t := { t with states := k }
  -- typed states at random
  match d.stateTy with
  | none => pure ()
  | some st =>
    let mut g := seed
    for i in [0:samples] do
      let (r, g') := (sample d.ctx st).run.run g
      g := g'
      match r with
      | .error _ => break
      | .ok x =>
        t := (d.at t s!"sample {i}" x).1
        t := { t with sampled := t.sampled + 1 }
  return t

end Pipeline.Surface
