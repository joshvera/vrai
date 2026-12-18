import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Expr
import Pipeline.Surface.Tr.Whole.Records.BodyValues

/-! F0019, #440. Exercise the observation equations from outside the evaluator. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.ObservationTest
open _root_.Surface TypedTLA BodyLimits

section
variable (n : Nat) (c : Cx) (locals : BodyLimits.Env) (recv : Option Fact) (s : Span)

theorem intStep (i : Int) :
    observe (n+1) c locals recv (.mk (.int i) s) = (checked i >>= Observation.finish c s) := by
  rw [observe_mk, Observation.step]

theorem emptyBlock (tail : SExpr) :
    observe (n+1) c locals recv (.mk (.block (.mk [] tail s)) s) =
      (observe n c locals recv tail >>= Observation.finish c s) := by
  rw [observe_block, Observation.block_nil]

theorem letBlock (x : Ident) (v tail : SExpr) :
    observe (n+1) c locals recv
      (.mk (.block (.mk [.let_ (.mk (.path ⟨[x],s⟩) s) none v s] tail s)) s) = (do
        let a ← observe n c locals recv v
        let r ← observe n c ((x.text,a) :: locals) recv tail
        Observation.finish c s r) := by
  rw [observe_block, Observation.block_let]
  simp only [Observation.block_nil, bind_assoc]

theorem firstArgument (p : _root_.Surface.Path) (arg : SExpr) (rest : List Arg)
    (err : BodyLimits.Failure) (h : observe n c locals recv arg = .error err) :
    observe (n+1) c locals recv (.mk (.call (.mk (.path p) s) (.mk none arg :: rest)) s) =
      .error err := by
  rw [observe_call]
  simp only [Observation.invoke, List.mapM_cons, h]
  rfl

theorem firstReceiver (x : SExpr) (m : Ident) (args : List Arg)
    (h : observe n c locals recv x = .error .unknown) :
    observe (n+1) c locals recv (.mk (.method x m args) s) = .error .unknown := by
  rw [observe_method, Observation.member, h]
  rfl

theorem firstEndpoint (lo hi : SExpr) (incl : Bool) (err : BodyLimits.Failure)
    (h : observe n c locals recv lo = .error err) :
    observe (n+1) c locals recv (.mk (.range lo hi incl) s) = .error err := by
  rw [observe_mk, Observation.step]
  simp only [h]
  rfl

theorem secondEndpoint (lo hi : SExpr) (incl : Bool) (err : BodyLimits.Failure) (i : Int)
    (h : observe n c locals recv lo = .ok (.int i)) (g : observe n c locals recv hi = .error err) :
    observe (n+1) c locals recv (.mk (.range lo hi incl) s) = .error err := by
  rw [observe_mk, Observation.step]
  simp only [h, g]
  rfl

theorem closedRange (e : SExpr) (h : observe 1000 c [] none e = .ok (.count n)) :
    enumeration c e = .ok (.closed n) := by
  rw [enumeration_eq, h]

end

private def ctx : Cx := Cx.forCall
  { units := #[default], model := default, record := true, within := some "test" } 0 "test" "test"
private def endpoint (i : Int) : SExpr := .mk (.int i) ⟨65,66⟩
private def keys (hi : Int) : SExpr :=
  .mk (.range (.mk (.int 0) ⟨61,62⟩) (endpoint hi) true) ⟨61,66⟩
private def emptyΓ : TyEnv := fun _ => none
private def noFns : FnTyEnv := fun _ => none

#eval show IO Unit from do
  let .error left := enumeration ctx (endpoint 0) | throw <| IO.userError "scalar 0 enumerated"
  let .error right := enumeration ctx (endpoint 9) | throw <| IO.userError "scalar 9 enumerated"
  unless left == right do throw <| IO.userError "scalar projection distinguished endpoints"
  for (hi,n) in [(0,1),(9,10)] do
    let .ok (.int i) := observe 1 ctx [] none (endpoint hi)
      | throw <| IO.userError "missing endpoint"
    let .error .unknown := observe 1 ctx [] none (keys hi)
      | throw <| IO.userError "range bypassed depth limit"
    let .ok (.count depthTwo) := observe 2 ctx [] none (keys hi)
      | throw <| IO.userError "range needs more than two levels"
    let .ok (.closed count) := enumeration ctx (keys hi)
      | throw <| IO.userError "missing range count"
    let .ok ⟨.set .int,t⟩ := tr 12 noFns emptyΓ ctx (keys hi)
      | throw <| IO.userError "range translation failed"
    let .ok ks := closedElems (Φ := noFns) (Γ := emptyΓ) "maps" .int t.e
      | throw <| IO.userError "range did not close"
    unless i == hi && depthTwo == n && count == n && ks.length == n do
      throw <| IO.userError s!"wrong endpoint or key count at {hi}"
  -- Both range forms must propagate a known upper failure.
  let read := _root_.Surface.Expr.mk (.index (.mk (.seq []) ⟨61,63⟩) (endpoint 1)) ⟨61,66⟩
  let atEnd (incl : Bool) := _root_.Surface.Expr.mk (.range (endpoint 0) read incl) ⟨59,66⟩
  let .error (.failed "sequence index out of bounds") := observe 5 ctx [] none (atEnd false)
    | throw <| IO.userError "exclusive endpoint lost its failure"
  let .error (.failed "sequence index out of bounds") := observe 5 ctx [] none (atEnd true)
    | throw <| IO.userError "inclusive endpoint lost its failure"
  let top := endpoint 9223372036854775808
  let high := _root_.Surface.Expr.mk (.block (.mk [] top ⟨60,68⟩)) ⟨60,68⟩
  let one := _root_.Surface.Expr.mk (.range (endpoint 9223372036854775807) high false) ⟨59,69⟩
  let .error .unknown := observe 2 ctx [] none one
    | throw <| IO.userError "overflow bypassed block depth"
  let .error (.failed "integer outside checked range") := observe 3 ctx [] none one
    | throw <| IO.userError "exclusive range recovered an overflowing key"
  IO.println "Checked contextual endpoints and one-key and ten-key ranges"

#eval show Lean.CoreM Unit from do
  let names := [``checked, ``observe, ``boundValue, ``observe_zero, ``observe_succ, ``observe_mk,
    ``observe_block, ``Observation.block_nil, ``Observation.block_let, ``letBlock,
    ``observe_call, ``observe_genericCall, ``observe_method,
    ``observe_field, ``enumeration_eq, ``intStep, ``emptyBlock, ``firstArgument,
    ``firstReceiver, ``firstEndpoint,
    ``Observation.variableAt, ``Observation.inlined, ``Observation.head, ``secondEndpoint,
    ``Observation.member, ``closedRange]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} contextual observation axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.ObservationTest
