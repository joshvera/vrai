import Pipeline.Surface.Tr.Accept
import Pipeline.Lowering.Check
import Pipeline.Witness
import SpockIR.ValueJson
import CertifiedRun.Cover

namespace CertifiedRun
open Pipeline Pipeline.Surface
open _root_.Surface.Check (St)

/-- The model instance includes the binding declarations in the frozen graph.
The caller and the observer compute these fields independently. -/
structure Identity where
  entry : String
  model : String
  bindings : String
  graph : String
  sources : String
  settings : String
  tools : String
  run : String
  deriving DecidableEq, Lean.FromJson

structure Request where
  invocation : Identity
  graph : _root_.Surface.Graph
  receipt : String
  invariants : List String
  steps : List String

def Request.model (q : Request) := q.invocation.model

inductive Actual where
  | pass
  | invariant (origin : Identity) (key : String) (rows : List SpockIR.Val)
  | other (reason : String)

structure Site where
  file : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Lean.FromJson

/-- Keep declaration sites before the generic IR decoder erases them. -/
structure Sites where
  actions : Array Site
  fns : Array Site

structure Observation where
  sites : Sites
  invocation : Identity
  receipt : String
  program : SpockIR.Program
  cached : Bool
  unchecked : List String
  exit : Nat
  actual : Actual
  cover : List SpockIR.Val
  distinct : Nat
  publicKind : String
  publicName : String
  publicRows : List SpockIR.Val

def Public (e : Observation) : Prop :=
  match e.actual with
  | .pass => e.exit = 0 ∧ e.publicKind = "ok" ∧ e.publicName = "" ∧ e.publicRows = [] ∧
    e.cover.length = e.distinct ∧ e.cover ≠ [] ∧ e.cover.Nodup
  | .invariant _ key rows => e.exit = 12 ∧ e.publicKind = "invariant" ∧
    e.publicName = key ∧ e.publicRows = rows ∧ e.cover = []
  | .other _ => False

instance (e : Observation) : Decidable (Public e) := by
  unfold Public
  split <;> infer_instance

def Bound (q : Request) (e : Observation) : Prop :=
  e.invocation = q.invocation ∧ e.receipt = q.receipt ∧ e.cached = false ∧
  e.unchecked = [] ∧ e.program.model.name = q.model ∧
  q.graph.entry = q.invocation.entry ∧ q.model ∈ q.graph.models ∧ Public e

instance (q : Request) (e : Observation) : Decidable (Bound q e) := by
  unfold Bound; infer_instance

def bindRun (q : Request) (e : Observation) : Except String Unit :=
  if let .other reason := e.actual then .error reason
  else if e.cached then .error "stale cache"
  else if !e.unchecked.isEmpty then .error "unchecked obligation"
  else if ¬ Bound q e then .error "invocation, receipt or report mismatch"
  else .ok ()

/-- A slot is located by a fully resolved reference, never by the displayed
short name or by an index supplied by the witness. -/
structure Claim where
  key : String
  unit : Nat
  lo : Nat
  hi : Nat
  slot : Nat
  pred : TypedTLA.Expr

def refs (st : St) (key : String) : List Tr.SExpr :=
  ((Tr.setting st key).map Tr.listOf).getD []

def resolve (st : St) (ref : Tr.SExpr) : Except String Tr.ResolvedFn := do
  let path ← Tr.refPath ref
  let some (.fn key) := st.resAt.get? (0,path.span.lo,path.span.hi)
    | throw "missing request resolution"
  let some (f,u) := st.fnDefs.get? key | throw s!"missing declaration {key}"
  return (f,u,key)

def generated (st : St) : Except String (List TypedTLA.Expr) := do
  let (c,S) ← Tr.stateOf st
  let b ← Tr.behaviorOf st
  return (← Tr.typeOkOf st c S b.init.2.1).toList.map (·.e)

def claims (st : St) (t : Tr.TFull) : Except String (List Claim) := do
  let offset := (← generated st).length
  (refs st "invariants").zipIdx.mapM fun (ref,i) => do
    let (_,unit,key) ← resolve st ref
    let span := (← Tr.refPath ref).span
    let pred := (← Tr.statePred st t.model.S ref).e
    return ⟨key,unit,span.lo,span.hi,offset+i,pred⟩

def selected (q : Request) (st : St) (t : Tr.TFull) (key : String) :
    Except String (Nat × TypedTLA.Expr) := do
  unless q.invariants.contains key do throw s!"unrequested invariant {key}"
  let [a] := (← claims st t).filter (·.key == key) | throw s!"ambiguous invariant {key}"
  return (a.slot,a.pred)

def RequestedAt (q : Request) (st : St) (t : Tr.TFull) (key : String)
    (i : Nat) (φ : TypedTLA.Expr) : Prop :=
  selected q st t key = .ok (i,φ)

def names (p : SpockIR.Program) (ids : List Nat) : Except String (List String) :=
  ids.mapM fun i => do
    let some f := p.fns[i]? | throw s!"missing IR function {i}"
    return f.name

def site (r : Tr.ResolvedFn) : Site := ⟨r.2.1,r.1.span.lo,r.1.span.hi⟩

def align (st : St) (p : SpockIR.Program) (sites : Sites) (kind : String) (ids : List Nat) :
    Except String Unit := do
  let decls ← (refs st kind).mapM (resolve st)
  let expected := decls.map (·.2.2)
  let actual ← names p ids
  unless expected == actual do throw s!"request mismatch {kind}: {expected} vs {actual}"
  unless expected.eraseDups == expected do throw s!"ambiguous {kind}"
  for d in decls, id in ids do
    unless sites.fns[id]? == some (site d) &&
        (p.fns.toList.filter (·.name == d.2.2)).length == 1 do
      throw s!"declaration mismatch {d.2.2}"

/-- Check effective requests independently of the structural lowering comparison.
In particular, two different declarations can have the same translated body. -/
def inventory (q : Request) (st : St) (t : Tr.TFull) (p : SpockIR.Program)
    (sites : Sites) : Except String Unit := do
  let m := p.model
  unless t.ignored.isEmpty && t.propErrs.isEmpty do throw s!"ignored request {t.ignored}"
  unless !t.assumptionsOnly && st.effects.isEmpty do throw "unsupported model"
  for entry in (← Tr.entriesIn st).1 do
    match entry with
    | .set k _ _ =>
      unless ["init","next","assumptions","invariants","constraints","step_constraints",
              "step_properties","terminal","deadlock"].contains k.text do
        throw s!"unsupported request {k.text}"
    | .const .. | .atoms .. => pure ()
    | _ => throw "unsupported model entry"
  unless t.props.isEmpty && t.model.M.fairness.isEmpty && m.refinements.isEmpty &&
      m.symmetry.isEmpty && m.view.isNone && m.inductive_.isEmpty && m.hidden.isEmpty &&
      m.log.isNone && m.fairness == .arr #[] && m.properties == .arr #[] &&
      m.stepProperties == p.ownStepProps do throw "unsupported IR request"
  let b ← Tr.behaviorOf st
  unless (p.actions[m.init]?.map (·.name)) == some b.init.2.2 &&
         (p.actions[m.next]?.map (·.name)) == some b.next.2.2 &&
         sites.actions[m.init]? == some (site b.init) &&
         sites.actions[m.next]? == some (site b.next) &&
         (← Tr.deadlockOf st) == m.deadlock && t.model.M.deadlock == m.deadlock do
    throw "behavior mismatch"
  align st p sites "invariants" m.invariants
  align st p sites "assumptions" m.assumptions
  align st p sites "constraints" m.constraints
  align st p sites "step_constraints" m.stepConstraints
  align st p sites "step_properties" m.stepProperties
  align st p sites "terminal" m.terminal.toList
  let cs ← claims st t
  unless cs.map (·.key) == q.invariants && (← names p m.stepProperties) == q.steps do
    throw "request inventory mismatch"
  let S := t.model.S
  let M := t.model.M
  unless ((← (refs st "assumptions").mapM (Tr.assumption st)).map (·.e)) == M.assumes &&
      ((← (refs st "constraints").mapM (Tr.statePred st S)).map (·.e)) == M.constraints &&
      ((← (refs st "step_constraints").mapM (Tr.stepPred st S)).map (·.e)) == M.stepConstraints &&
      ((← (refs st "step_properties").mapM (Tr.stepPred st S)).map (·.e)) == M.stepProps &&
      ((← (Tr.setting st "terminal").mapM (Tr.statePred st S)).map (·.e)) == M.terminal do
    throw "translated request mismatch"
  unless ((← generated st) ++ cs.map (·.pred)) == t.model.M.invs do
    throw "translated invariant mismatch"

def Retained (q : Request) (st : St) (t : Tr.TFull) (p : SpockIR.Program) (sites : Sites) : Prop :=
  inventory q st t p sites = .ok ()

end CertifiedRun
