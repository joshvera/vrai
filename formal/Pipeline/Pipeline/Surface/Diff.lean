import Std.Data.TreeSet
import SpockIR.Eval
import SpockIR.Constraint
import SpockIR.Json
import Pipeline.Constrained
import Pipeline.Surface.Elab
import Pipeline.Surface.Hoist
import Pipeline.Props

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

* **constraints, step properties, terminal** (M10): each state constraint and the terminal
  predicate at `x`; at every successor `y` of `x`, whether the step is in the model
  (`Ctx.inModel` against `Model.inModel`, an error on one side exactly when on the other) and
  every step constraint and step property of the step, and every
  `fn f(self, next: State) -> Bool` of the state's `impl`, in the model's settings or not;
  and the same step predicates on pairs of consecutive sampled states, which need not be
  steps.
* **temporal properties** (S3b): each of spock's properties (`Temporal`) against the formula
  `elabTemp` gives it: the same operators in the same places, the same domain under each
  `all` and `exists` (as sets of values), and below each binder, for each of its values, every
  predicate of a state at each state and every predicate of a step at each step, as above.
  A property `elab` does not model (past, branching, probability) is listed as skipped.

Once per model: the initial states, the assumptions, the deadlock setting, and the names of the
invariants, constraints, step constraints, step properties and the terminal predicate. The
IR's states are explored as the engine does: a successor is explored when `Ctx.inModel`
answers `true`, an initial state when `Ctx.stateIn` does. Because the successor sets and
`inModel` agree under `back`, the two sets of states of the model correspond.
An IR answer of `limit` or `unsupported` is inconclusive, never agreement.
-/

namespace Pipeline.Surface

open TypedTLA (Val)

abbrev IVal := SpockIR.Val

/-- `elab`'s recursion depth is the IR evaluator's. -/
example : recDepth = SpockIR.maxDepth := rfl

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

def Ans.ofOpt : Option Bool → Ans
  | some b => .val b
  | none => .err

def Ans.show : Ans → String
  | .val b => toString b | .err => "error" | .unknown => "no answer"

def Tally.answers (t : Tally) (what : String) (ir tt : Ans) : Tally :=
  if ir == .unknown then t.unknown
  else if ir == tt then t.ok
  else t.bad s!"{what}: spock {ir.show}, elab {tt.show}"

/-! ## Temporal properties -/

/-- spock's `Temporal`, decoded as far as the diff compares it with `Temp`. -/
inductive ITemp where
  | state (f : SpockIR.FnId) (args : List SpockIR.Expr)
  | step (f : SpockIR.FnId) (args : List SpockIR.Expr)
  | not (φ : ITemp)
  | and (φs : List ITemp)
  | or (φs : List ITemp)
  | imp (φ ψ : ITemp)
  | always (φ : ITemp)
  | eventually (φ : ITemp)
  | leadsTo (φ ψ : ITemp)
  | all (l : SpockIR.LocalId) (d : SpockIR.Domain) (φ : ITemp)
  | any (l : SpockIR.LocalId) (d : SpockIR.Domain) (φ : ITemp)
  /-- Past, branching or probabilistic: not compared. -/
  | other (what : String)
  deriving Inhabited

open Lean (Json) in
partial def decodeTemp (j : Json) : SpockIR.D ITemp := do
  let (k, v) ← SpockIR.variant j
  let two : SpockIR.D (Json × Json) := do
    let xs ← SpockIR.arr v
    return (← SpockIR.at_ xs 0, ← SpockIR.at_ xs 1)
  match k with
  | "State" | "Step" =>
    let (f, a) ← two
    let f ← SpockIR.nat f
    let args ← SpockIR.decodeExprs a
    return if k == "State" then .state f args else .step f args
  | "Not" => return .not (← decodeTemp v)
  | "And" => return .and (← (← SpockIR.arr v).mapM decodeTemp)
  | "Or" => return .or (← (← SpockIR.arr v).mapM decodeTemp)
  | "Implies" => let (a, b) ← two; return .imp (← decodeTemp a) (← decodeTemp b)
  | "Always" => return .always (← decodeTemp v)
  | "Eventually" => return .eventually (← decodeTemp v)
  | "LeadsTo" => let (a, b) ← two; return .leadsTo (← decodeTemp a) (← decodeTemp b)
  | "All" | "Any" =>
    let xs ← SpockIR.arr v
    let l ← SpockIR.nat (← SpockIR.at_ xs 0)
    let d ← SpockIR.decodeDomain (← SpockIR.at_ xs 1)
    let φ ← decodeTemp (← SpockIR.at_ xs 2)
    return if k == "All" then .all l d φ else .any l d φ
  | k => return .other k

open Lean (Json) in
/-- A property of the IR: its name, its number of locals, and its formula. -/
def decodeProps (j : Json) : SpockIR.D (List (String × Nat × ITemp)) := do
  (← SpockIR.arr j).mapM fun p => do
    let name ← (← SpockIR.field p "name").getStr?
    let locals ← SpockIR.arr (← SpockIR.field p "locals")
    return (name, locals.length, ← decodeTemp (← SpockIR.field p "formula"))

/-- One predicate of a property under one valuation of its binders: spock's function `f`
with the binders' values `args` after the state (or the step), and `elab`'s expression `e`
in `ρ`. -/
structure Leaf where
  what : String
  f : SpockIR.FnId
  args : List IVal
  e : TExpr
  ρ : TypedTLA.ValEnv

def flatAnd : Temp → List Temp
  | .and a b => flatAnd a ++ flatAnd b
  | t => [t]

def flatOr : Temp → List Temp
  | .or a b => flatOr a ++ flatOr b
  | t => [t]

def flatIAnd : ITemp → List ITemp
  | .and φs => (φs.attach.map fun ⟨φ, _⟩ => flatIAnd φ).flatten
  | t => [t]

def flatIOr : ITemp → List ITemp
  | .or φs => (φs.attach.map fun ⟨φ, _⟩ => flatIOr φ).flatten
  | t => [t]

/-- Pair spock's formula with `elab`'s: the state predicates and the step predicates, each
under every valuation of the binders above it, or why the two differ. -/
partial def pairTemp (c : SpockIR.Ctx) (M : Model) (back : IVal → Except String Val)
    (what : String) (env : SpockIR.Env) (ρ : TypedTLA.ValEnv) :
    ITemp → Temp → Except String (List Leaf × List Leaf)
  | .state f args, .state e => do
    let vs ← match args.mapM (SpockIR.eval c SpockIR.maxDepth env ·) with
      | .ok vs => pure vs
      | .error err => throw s!"{what}: spock's arguments: {err.msg}"
    return ([{ what, f, args := vs, e, ρ }], [])
  | .step f args, .step e => do
    let vs ← match args.mapM (SpockIR.eval c SpockIR.maxDepth env ·) with
      | .ok vs => pure vs
      | .error err => throw s!"{what}: spock's arguments: {err.msg}"
    return ([], [{ what, f, args := vs, e, ρ }])
  | .not a, .not b => pairTemp c M back s!"{what}.not" env ρ a b
  | .always a, .always b => pairTemp c M back s!"{what}.always" env ρ a b
  | .eventually a, .eventually b => pairTemp c M back s!"{what}.eventually" env ρ a b
  | .imp a1 a2, .imp b1 b2 => do
    let (s1, t1) ← pairTemp c M back s!"{what}.lhs" env ρ a1 b1
    let (s2, t2) ← pairTemp c M back s!"{what}.rhs" env ρ a2 b2
    return (s1 ++ s2, t1 ++ t2)
  | .leadsTo a1 a2, .leadsTo b1 b2 => do
    let (s1, t1) ← pairTemp c M back s!"{what}.from" env ρ a1 b1
    let (s2, t2) ← pairTemp c M back s!"{what}.to" env ρ a2 b2
    return (s1 ++ s2, t1 ++ t2)
  | a@(.and _), b@(.and _ _) => pairAll s!"{what}.and" (flatIAnd a) (flatAnd b)
  | a@(.or _), b@(.or _ _) => pairAll s!"{what}.or" (flatIOr a) (flatOr b)
  | .all l d a, .all x dom b => binder true l d a x dom b
  | .any l d a, .any x dom b => binder false l d a x dom b
  | _, _ => throw s!"{what}: spock's formula has another shape"
where
  pairAll (what : String) (as : List ITemp) (bs : List Temp) :
      Except String (List Leaf × List Leaf) := do
    if as.length != bs.length then throw s!"{what}: {as.length} parts in spock, {bs.length} in elab"
    let ps ← (as.zip bs).zipIdx.mapM fun ((a, b), i) => pairTemp c M back s!"{what}#{i}" env ρ a b
    return (ps.flatMap (·.1), ps.flatMap (·.2))
  binder (isAll : Bool) (l : SpockIR.LocalId) (d : SpockIR.Domain) (a : ITemp) (x : TypedTLA.Var)
      (dom : TExpr) (b : Temp) : Except String (List Leaf × List Leaf) := do
    let q := if isAll then "all" else "exists"
    let xs ← match SpockIR.domain c SpockIR.maxDepth env d with
      | .ok xs => pure xs
      | .error err => throw s!"{what}.{q}: spock's domain: {err.msg}"
    let some vs := domOf M ρ dom | throw s!"{what}.{q}: elab's domain is not a set"
    let ys ← xs.mapM back
    if !sameSet ys vs then
      throw s!"{what}.{q}: spock's domain has {(TypedTLA.canonSet ys).length} values, elab's {(TypedTLA.canonSet vs).length}"
    let ps ← (xs.zip ys).mapM fun (xi, y) =>
      pairTemp c M back s!"{what}.{q}" (env.put l xi) (ρ.extend x y) a b
    return (ps.flatMap (·.1), ps.flatMap (·.2))

/-- spock's value of a property's predicate: its function with the state (or the step) first,
then the binders' values. -/
def Leaf.ir (c : SpockIR.Ctx) (l : Leaf) (states : List IVal) : SpockIR.M Bool := do
  let some fn := c.prog.fns[l.f]? | SpockIR.unsup s!"no function {l.f}"
  let env := ((states ++ l.args).zipIdx).foldl (fun env (v, i) => env.put i v)
    (SpockIR.Env.new fn.locals.length)
  (← SpockIR.eval c SpockIR.maxDepth env fn.body).asBool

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

/-- The functions of the state's `impl` in `elab`'s signature. -/
def stateFns (sig : Sig) (state : String) : List FnItem :=
  (sig.items.findSome? fun
    | .impl t fs => if t == state then some fs else none
    | _ => none).getD []

/-- `elab`'s predicates of the state: every `fn f(self) -> Bool` shape of its `impl`. -/
def elabPreds (sig : Sig) (state : String) : List (String × Except String TExpr) :=
  (stateFns sig state).filterMap fun f =>
    if f.selfParam && f.params.isEmpty && f.kind == .fn then
      some (f.name, elabPred sig defaultFuel (.path [state, f.name]))
    else none

/-- `elab`'s predicates of a step: every `fn f(self, next: State) -> Bool` shape. -/
def elabStepPreds (sig : Sig) (state : String) : List (String × Except String TExpr) :=
  let isState : TypeExpr → Bool
    | .path [n] [] => n == state || n == "Self"
    | _ => false
  (stateFns sig state).filterMap fun f =>
    let two := match f.params with
      | [.mk _ ty] => isState ty
      | _ => false
    if f.selfParam && two && f.kind == .fn then
      some (f.name, elabStepPred sig defaultFuel (.path [state, f.name]))
    else none

def Reading.plain (e : Elabd) : Reading :=
  { model := e.model, state := e.state
    invNames := e.invNames.filter (· != typesName)
    types := ((e.invNames.zip e.model.invs).lookup typesName).toList
    preds := elabPreds e.sig e.state, stepPreds := elabStepPreds e.sig e.state
    constraintNames := e.constraintNames, stepConstraintNames := e.stepConstraintNames
    stepPropNames := e.stepPropNames, terminalName := e.terminalName
    props := some (e.props, e.propErrs) }

/-- The effect form's reading. Its state has another layout, so no predicate of a step. -/
def Reading.fx (e : FxElabd) : Reading :=
  let isTypes (n : String) : Bool := n == typesName || n == handlerTypesName
  { model := e.model.subst, state := e.state
    invNames := e.invNames.filter (!isTypes ·)
    types := (e.invNames.zip e.model.subst.invs).filterMap fun (n, φ) =>
      if isTypes n then some φ else none
    preds := (elabPreds e.sig e.state).map fun (n, φ) => (n, fxMap <$> φ)
    place := splitV e.carrier e.fields }

/-- The reading the diff is asked for. -/
def readingOf (fx : Bool) (file : File) (deps : List (String × File)) (name : String) :
    Except String Reading :=
  if fx then Reading.fx <$> elabFxFull file name defaultFuel deps
  else Reading.plain <$> elabFull file name defaultFuel deps

/-- **Refinement `k` of model `name` with the model's declared symmetry**: `elabRefine` with
each permuted type in a block of its own, and the literals that hold their atoms as
constants. -/
def elabRefineSym (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0)
    (fuel : Nat := defaultFuel) : E IR.SymRefine := do
  let r ← elabRefine file deps name k fuel blockSize
  let m := hoistModel blockSize r.model []
  let a := hoistModel blockSize r.spec m.2
  let f := hoistE blockSize r.map a.2
  return { model := m.1, spec := a.1, map := f.1, consts := f.2.map (·.2), sym := r.sym }

/-- **The safety part of model `name` with its declared symmetry**: `elabModel` with each
permuted type in a block of its own, and the literals that hold their atoms as constants. -/
def elabModelSym (file : File) (name : String) (fuel : Nat := defaultFuel) : E SymModel := do
  let entries ← entriesOf file.items fuel name
  let (bases, sym) ← symBlocks entries blockSize
  let c ← elabEntries file.items entries [] fuel bases
  let m := hoistModel blockSize c.model []
  return ⟨m.1, m.2.map (·.2), sym⟩

/-- `elab` as a front end, over a file's tree and the trees of the files it uses. -/
def Frontend.elab (file : File) (deps : List (String × File)) : Frontend where
  models := modelNames file
  binds m := match entriesOf file.items defaultFuel m with
    | .ok es => es.any fun
      | .handler .. => true
      | _ => false
    | .error _ => false
  meaning m := (·.toMeaning) <$> elabFull file m defaultFuel deps
  fxMeaning m := (·.toFxMeaning) <$> elabFxFull file m defaultFuel deps
  refined m k := elabRefine file deps m k
  fxRefined m k := elabRefineFx file deps m k
  reading fx m := readingOf fx file deps m
  symModel m := elabModelSym file m
  symRefined m k := elabRefineSym file deps m k

/-- Both sides of a model, and the predicates they share. -/
structure Sides where
  ctx : SpockIR.Ctx
  r : Reading
  preds : List (String × SpockIR.FnId × TExpr)
  /-- The predicates of a step they share: every `fn f(self, next: State) -> Bool`. -/
  stepPreds : List (String × SpockIR.FnId × TExpr) := []
  /-- The state's type in the IR. -/
  stateTy : Option SpockIR.TyId
  /-- The predicates of the temporal properties, of a state and of a step. -/
  stateLeaves : List Leaf := []
  stepLeaves : List Leaf := []

def Sides.model (s : Sides) : Model := s.r.model

/-- An IR state in the reading's layout. -/
def Sides.toState (d : Sides) (x : IVal) : Except String Val :=
  Pipeline.Surface.back d.ctx.prog x >>= d.r.place

/-- The conjunction of the declared-types invariants. -/
def Ans.all (as : List Ans) : Ans :=
  if as.contains .err then .err else .val (as.all (· == .val true))

/-- Whether steps are compared one by one: the model has constraints or step properties, or
the state has a predicate of a step. -/
def Sides.steps (s : Sides) : Bool :=
  !s.model.plain || !s.stepPreds.isEmpty || !s.stepLeaves.isEmpty

/-- The IR's functions `fs`, by position against the model's predicates `φs`, in `ρ`. -/
def Sides.each (d : Sides) (t : Tally) (what : String) (fs : List SpockIR.FnId)
    (φs : List TExpr) (ir : SpockIR.FnId → SpockIR.M Bool) (ρ : TypedTLA.ValEnv) : Tally :=
  (fs.zip φs).zipIdx.foldl (fun t ((f, φ), i) =>
    t.answers s!"{what} #{i}" (.ofIR (ir f)) (.ofTT (d.model.ev ρ φ))) t

/-- Compare the predicates of a step from `x` to `y` (`s` and `s'` in `elab`'s layout), which
need not be a step of the model: each step constraint, each step property, and every
predicate of a step the state has. -/
def Sides.pair (d : Sides) (t : Tally) (what : String) (x y : IVal) (s s' : Val) : Tally :=
  let m := d.ctx.prog.model
  let ρ := Model.env2 s s'
  let t := d.each t s!"{what} step constraint" m.stepConstraints d.model.stepConstraints
    (d.ctx.stepPredicate · x y) ρ
  let t := d.each t s!"{what} step property" d.ctx.prog.ownStepProps d.model.stepProps
    (d.ctx.stepPredicate · x y) ρ
  let t := d.stepPreds.foldl (fun t (name, f, φ) =>
    t.answers s!"{what} {name}" (.ofIR (d.ctx.stepPredicate f x y)) (.ofTT (d.model.ev ρ φ))) t
  d.stepLeaves.foldl (fun t l =>
    t.answers s!"{what} {l.what}" (.ofIR (l.ir d.ctx [x, y]))
      (.ofTT (d.model.ev (spEnv l.ρ s s') l.e))) t

/-- Compare one successor `y` of `x`: whether the step is in the model, and its predicates.
Returns whether the IR lets it in. -/
def Sides.succ (d : Sides) (t : Tally) (what : String) (x y : IVal) (s : Val) : Tally × Bool :=
  if !d.steps then (t, true) else
  let inIR := d.ctx.inModel x y
  let keep := inIR matches .ok true
  match d.toState y with
  | .error e => (t.bad s!"{what}: {e}", keep)
  | .ok s' =>
    let t := t.answers s!"{what} in the model" (.ofIR inIR) (.ofOpt (d.model.inModel s s'))
    (d.pair t what x y s s', keep)

/-- Compare one state: its step, the shared predicates, its types, its constraints and the
terminal predicate, and each of its successors as a step. Returns the IR's successors that
the constraints let in, to explore. -/
def Sides.at (d : Sides) (t : Tally) (what : String) (x : IVal) : Tally × List IVal :=
  match d.toState x with
  | .error e => (t.bad s!"{what}: {e}", [])
  | .ok s =>
    let ρ := Model.env s
    let m := d.ctx.prog.model
    let t := d.each t s!"{what} constraint" m.constraints d.model.constraints
      (d.ctx.predicate · x) ρ
    let t := match m.terminal, d.model.terminal with
      | some f, some φ =>
        t.answers s!"{what} terminal" (.ofIR (d.ctx.predicate f x)) (.ofTT (d.model.ev ρ φ))
      | _, _ => t
    -- Each successor as a step; the ones the constraints let in.
    let steps (t : Tally) (xs : List IVal) : Tally × List IVal :=
      xs.zipIdx.foldl (fun (t, keep) (y, i) =>
        let (t, k) := d.succ t s!"{what} successor {i}" x y s
        (t, if k then keep ++ [y] else keep)) (t, [])
    let t := d.preds.foldl (fun t (name, f, φ) =>
      t.answers s!"{what} {name}" (.ofIR (d.ctx.predicate f x)) (.ofTT (d.model.ev ρ φ))) t
    let t := d.stateLeaves.foldl (fun t l =>
      t.answers s!"{what} {l.what}" (.ofIR (l.ir d.ctx [x])) (.ofTT (d.model.ev (stEnv l.ρ s) l.e))) t
    let t := match d.r.types, d.stateTy with
      | [], _ | _, none => t
      | φs, some st =>
        t.answers s!"{what} {typesName}" (.val (inTy d.ctx st x))
          (.all (φs.map fun φ => .ofTT (d.model.ev ρ φ)))
    let (succs, err) := d.model.evA ρ d.model.next
    match d.ctx.successors x with
    | .error (.undefined m) =>
      (if err then t.ok else t.bad s!"{what} step: spock errs ({m}), elab does not", [])
    | .error _ => (t.unknown, [])
    | .ok xs =>
      let (t, kept) := steps t xs
      if err then (t.bad s!"{what} step: elab errs, spock does not", kept) else
      match xs.mapM d.toState with
      | .error e => (t.bad s!"{what} step: {e}", kept)
      | .ok ys =>
        (if sameSet ys succs then t.ok
         else t.bad s!"{what} step: spock has {(TypedTLA.canonSet ys).length} successors, elab {(TypedTLA.canonSet succs).length}", kept)

/-- Pair a reading with the IR, or say why they cannot be compared. -/
def Sides.ofReading (elabd : Reading) (prog : SpockIR.Program) : Except String (Sides × Tally) := do
  let ctx ← match SpockIR.Ctx.load prog with
    | .ok c => pure c
    | .error e => throw s!"spock's constants: {e.msg}"
  -- The reading's predicates that the IR has as functions of `arity` parameters to `Bool`.
  let shared (arity : Nat) (ours : List (String × Except String TExpr))
      (skipped : List String) : List (String × SpockIR.FnId × TExpr) × List String :=
    let cands := (List.range prog.fns.size).filterMap fun i => do
      let f ← prog.fns[i]?
      let short ← (f.name.dropPrefix? (elabd.state ++ "::")).map (·.toString)
      let φ ← ours.lookup short
      if f.params == arity then
        match prog.tys[f.ret]? with
        | some .bool => some (short, i, φ)
        | _ => none
      else none
    cands.foldl (fun (ps, sk) (short, i, φ) =>
      match φ with
      | .ok φ => (ps ++ [(short, i, φ)], sk)
      | .error e => (ps, sk ++ [s!"{short}: {e}"])) ([], skipped)
  -- every `fn f(self) -> Bool` of the state that both sides have
  let (preds, skipped) := shared 1 elabd.preds []
  -- every `fn f(self, next: State) -> Bool` of the state that both sides have
  let (stepPreds, skipped) := shared 2 elabd.stepPreds skipped
  let d : Sides := { ctx, r := elabd, preds, stepPreds, stateTy := stateTyOf prog }
  let mut t : Tally := { predicates := preds.map (·.1) ++ stepPreds.map (·.1), skipped }
  -- settings
  let irInvs := prog.model.invariants.filterMap fun f => prog.fns[f]?.map (·.name)
  let ourInvs := elabd.invNames.map (elabd.state ++ "::" ++ ·)
  t := if irInvs == ourInvs then t.ok else t.bad s!"invariants: spock {irInvs}, elab {ourInvs}"
  t := if prog.model.deadlock == d.model.deadlock then t.ok
       else t.bad s!"deadlock: spock {prog.model.deadlock}, elab {d.model.deadlock}"
  let named (fs : List SpockIR.FnId) : List String := fs.filterMap fun f => prog.fns[f]?.map (·.name)
  let ours (ns : List String) : List String := ns.map (elabd.state ++ "::" ++ ·)
  for (what, ir, el) in [
      ("constraints", named prog.model.constraints, ours elabd.constraintNames),
      ("step_constraints", named prog.model.stepConstraints, ours elabd.stepConstraintNames),
      ("step_properties", named (prog.ownStepProps), ours elabd.stepPropNames),
      ("terminal", named prog.model.terminal.toList, ours elabd.terminalName.toList)] do
    t := if ir == el then t.ok else t.bad s!"{what}: spock {ir}, elab {el}"
  if prog.model.assumptions.length != d.model.assumes.length then
    t := t.bad "assumptions: a different number"
  else
    for (f, φ) in prog.model.assumptions.zip d.model.assumes do
      let ir : SpockIR.M Bool := do
        let some fn := prog.fns[f]? | throw (.unsupported "no function")
        (← SpockIR.eval ctx SpockIR.maxDepth (SpockIR.Env.new fn.locals.length) fn.body).asBool
      t := t.answers "assumption" (.ofIR ir) (.ofTT (d.model.ev (fun _ => none) φ))
  -- temporal properties, by name
  let mut d := d
  if let some (props, propErrs) := elabd.props then
    match decodeProps prog.model.properties with
    | .error e => t := t.bad s!"properties: {e}"
    | .ok ps =>
      -- spock lowers each `refines` to properties of its own, which `elab` reports under
      -- `refines` and `Surface/RefineDiff.lean` compares
      for (name, n, φ) in ps.filter (!·.1.startsWith "refines ") do
        let short := ((name.dropPrefix? (elabd.state ++ "::")).map (·.toString)).getD name
        match props.lookup short with
        | some ψ =>
          match pairTemp ctx d.model d.toState s!"property {short}" (SpockIR.Env.new n)
              (fun _ => none) φ ψ with
          | .ok (a, b) =>
            d := { d with stateLeaves := d.stateLeaves ++ a, stepLeaves := d.stepLeaves ++ b }
            t := t.ok
          | .error e => t := t.bad e
        | none => match propErrs.lookup short with
          | some e => t := { t with skipped := t.skipped ++ [s!"property {short}: {e}"] }
          | none => t := t.bad s!"property {short}: spock has it, elab does not"
      for (short, _) in props do
        unless ps.any (fun (name, _, _) => name == elabd.state ++ "::" ++ short || name == short) do
          t := t.bad s!"property {short}: elab has it, spock does not"
  return (d, t)

/-- The diff of one model: at most `maxStates` reachable states, breadth-first, and
`samples` random typed states. With `maxStates = 0` the initial states are not computed
(the reference evaluator sorts them quadratically), only the samples compared. `deps` are
the files the model's file uses, by module name. -/
def diffReading (r : Reading) (prog : SpockIR.Program) (maxStates samples seed : Nat) :
    Except String Tally := do
  let (d, t0) ← Sides.ofReading r prog
  let mut t := t0
  -- initial states
  let (inits, initErr) := d.model.evA (fun _ => none) d.model.init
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
      -- An initial state is explored when the state constraints let it in; both sides'
      -- answers are compared.
      let inIR := d.ctx.stateIn x
      if !d.model.plain then
        match d.toState x with
        | .ok s => t := t.answers "init in the model" (.ofIR inIR) (.ofOpt (d.model.stateIn s))
        | .error e => t := t.bad s!"init: {e}"
      if (inIR matches .ok true) && !seen.contains x then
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
    let mut last : Option IVal := none
    for i in [0:samples] do
      let (r, g') := (sample d.ctx st).run.run g
      g := g'
      match r with
      | .error _ => break
      | .ok x =>
        t := (d.at t s!"sample {i}" x).1
        -- The step predicates on a pair of typed states that need not be a step.
        if let some w := last then
          if d.steps then
            match d.toState w, d.toState x with
            | .ok s, .ok s' => t := d.pair t s!"samples {i - 1}, {i}" w x s s'
            | _, _ => pure ()
        last := some x
        t := { t with sampled := t.sampled + 1 }
  return t

/-- The diff of a front end's reading of a model (the effect form's with `fx`). -/
def diff (fe : Frontend) (name : String) (prog : SpockIR.Program)
    (maxStates samples seed : Nat) (fx : Bool := false) : Except String Tally := do
  diffReading (← fe.reading fx name) prog maxStates samples seed

end Pipeline.Surface
