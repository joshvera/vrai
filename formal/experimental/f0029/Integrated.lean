import IntegratedInput
import SurfaceQuote
import ModelVerdicts

/-! Three exports of the same generic program. Only the initial count
changes. No production verdict, type table or core input enters a proof. -/
namespace F0029.Integrated
open Machine TypedTLA Pipeline

elab "integrated_input%" : term => quoteGraph IntegratedInput.text
elab "inconsistent_input%" : term => quoteGraph IntegratedInput.bad
elab "negative_input%" : term => quoteGraph IntegratedInput.fault

def graph : _root_.Surface.Graph := integrated_input%
def inconsistent : _root_.Surface.Graph := inconsistent_input%
def negative : _root_.Surface.Graph := negative_input%

set_option maxHeartbeats 3000000

def good : Checked graph "checked" := (produce graph "checked").get (by decide +kernel)
def bad : Checked inconsistent "checked" := (produce inconsistent "checked").get (by decide +kernel)
def fault : Checked negative "checked" := (produce negative "checked").get (by decide +kernel)

structure Selected (c : Checked g "checked") : Prop where
  input : produce g "checked" = some c
  typed : c.model.Typed c.source.plan.state.core
  init : c.source.frame.header.init.key = ("State","init")
  next : c.source.frame.header.next.key = ("State","next")
  requested : c.source.frame.header.invs.map Frame.Ref.key = [("State","consistent")]
  index : c.source.index 0 = 0
  retained : c.model.invs.length = 1
  policy : c.model.deadlock = true

def state (count signed : Int) (done : Bool) : Val :=
  .pair (.int count) (.pair (.int signed) (.bool done))

def path := [state 7 7 true, state 2 (-1) true, state 2 0 false]
def witness := [state 3 (-1) true, state 3 0 false]
def stuck := [state (-1) 0 false]

theorem passing :
    Selected good ∧ Safe good.model ∧ good.source.safe ∧
    (∀ v, Reachable good.source.starts good.source.follows v ↔ v ∈ path) := by
  have ok : verifyK good.model 32 = true := by decide +kernel
  have trace : isTraceB good.model path = true := by decide +kernel
  have cover : (SearchK.search good.model 32).all (fun v => decide (v ∈ path)) = true := by
    decide +kernel
  refine ⟨⟨produce_complete good, good.typed, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (good.verified ok).1, (good.verified ok).2, good.exact_reach ok trace cover⟩ <;> decide +kernel

theorem failing :
    Selected bad ∧ findBad bad.model 32 = witness ∧ bad.Violation witness 0 ∧
    replayErr bad.model witness = false ∧
    bad.source.observations (state 3 (-1) true) = [.ok (.bool false)] := by
  refine ⟨⟨produce_complete bad, bad.typed, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    bad.violation (i := 0) ?_ ?_, ?_, ?_⟩ <;> decide +kernel

theorem conversion_fault :
    Selected fault ∧ findBad fault.model 32 = stuck ∧
    replayErr fault.model stuck = true ∧ replayInv fault.model stuck 0 = false ∧
    fault.source.trace stuck ∧ fault.source.successors (state (-1) 0 false) = ([], true) ∧
    fault.source.observations (state (-1) 0 false) = [.ok (.bool true)] ∧
    ¬ Safe fault.model ∧ ¬ fault.source.safe := by
  have err : replayErr fault.model stuck = true := by decide +kernel
  have unsafeCore : ¬ Safe fault.model := replay_refutes (tr := stuck) (.inr (.inl err))
  refine ⟨⟨produce_complete fault, fault.typed, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, err, ?_,
    (fault.trace_iff _).mp (isTraceB_sound ?_), ?_, ?_, unsafeCore,
    fun h => unsafeCore (fault.safe_iff.mpr h)⟩ <;> decide +kernel

/- Inspect the actual next-action derivation. The two sites share the
body and both row spans. Only the Nat specialization may narrow x. -/
structure Decision where
  file : String
  unit : Nat
  item : Nat
  owner : String
  member : Nat
  name : String
  argument : Option Raw.Scalar
  result : Raw.Scalar
  locals : List (Option Raw.Scalar)
  rows : List (Nat × Raw.Ty × Raw.Ty)
  casts : List (Nat × Nat)
  deriving DecidableEq, Repr

def decision {s : Site} : Piece Γ s t → List Decision
  | .raw _ _ c =>
    match s with
    | .inline _ | .emptyInts _ | .argument _ => []
    | .instanceBody d =>
      let a := Raw.Account.account c
      let k := d.key
      [⟨k.file, k.unit, k.item, k.owner, k.member, k.name, Raw.Provider.scalar k.argument,
        d.context.dst, ["p","q","x","self","#arg.x"].map d.context.env,
        (Raw.Account.stamps a).map (fun (r,u,v) => (r.lo,u,v)),
        a.conversions.map fun p => (p.lo,p.hi)⟩]
  | .ref .. => []

-- This projection follows just the assignment spine in this fixture.
def sites : Machine.Value Γ e t → List Decision
  | .join a b => sites a ++ sites b
  | .bind _ _ b => sites b
  | .widen a => sites a
  | .piece p => decision p
  | _ => []

def decisions : Body Γ a t → List Decision
  | .give v => sites v
  | _ => []

def expected (k : Raw.Scalar) (casts : List (Nat × Nat)) : Decision :=
  ⟨"Integrated.spock", 0, 2, "Pick", 0, "select_value", some k, k,
    [some .bool,some .bool,some .int,none,none],
    [(120,.scalar k,.scalar k),(136,.scalar k,.scalar k)], casts⟩

theorem specialized :
    decisions good.proof.next = [expected .nat [(143,144)], expected .int []] := by
  decide +kernel

#print axioms specialized
#print axioms passing
#print axioms failing
#print axioms conversion_fault
end F0029.Integrated
