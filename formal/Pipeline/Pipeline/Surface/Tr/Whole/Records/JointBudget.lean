import Pipeline.Surface.Tr.Whole.Records.JointSites
import Pipeline.Surface.Tr.Props

/-! F0019 / #449. Measure a constant at its actual trPath call. Redirect
one recorded resolution in a persistent copy of the checker state to a
missing key outside the identifier alphabet. The original entry point
runs up to that lookup, so special forms, coercions, and inline calls cost
exactly what the translator charges. Never demand successful translation
of the request or retain a target term. Reach does not import this module. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
open _root_.Surface

theorem trPath_missing {cx : Cx} {sp : Span} {key : String}
    (hit : cx.resAtRec cx.unit sp = some (.const key))
    (absent : cx.st.consts.get? key = none) (n : Nat) (Φ : TypedTLA.FnTyEnv)
    (Γ : TypedTLA.TyEnv) :
    trPath (n+1) Φ Γ cx sp = .error (missingConstant key (n+2)) := by
  rw [trPath.eq_def]
  simp only [Cx.res,hit,absent,Bind.bind,Except.bind,pure,Except.pure]
  <;> rfl

namespace Budget

def marker := "$joint.read"

private def redirect (st : Check.St) : Key → Check.St
  | (none,u,l,h) =>
    { st with resAt := st.resAt.insert (u,l,h) (.const marker) }
  | (some k,u,l,h) =>
    { st with monoRes := st.monoRes.insert (k,u,l,h) (.const marker) }

/-- Restrict each replay to its own indexed request, even in a model
with another malformed request. A closed binding starts at Source 1000. -/
private def run (st : Check.St) (p : Position) : E Unit := do
  if p.group.startsWith "bound:" then
    let key := (p.group.drop 6).toString
    discard (trBound 1000 .empty (fun _ => none) { st, unit := 0, fn := "type_ok" } key)
    return
  if p.group == "field" then
    let (c,S) ← stateOf st
    discard (typeOkOf st c S 0)
    return
  let some entry := st.model.entries[p.entry]? | throw "missing entry"
  if let .const n v _ := entry then
    let cx : Cx := { st, unit := 0, fn := "", consts := [n.text] }
    discard (tr 1000 .empty (fun _ => none) cx v)
    return
  let .set k v _ := entry | throw "missing request"
  let some ref := (listOf v)[p.item]? | throw "missing item"
  if k.text == "assumptions" then
    discard (assumption st ref)
    return
  let (_,S) ← stateOf st
  match k.text with
  | "init" => discard (stepActOf st S (← refFn st ref) (fun _ => none) false)
  | "next" => discard (stepActOf st S (← refFn st ref) (Model.selfTy S) true)
  | "constraints" | "invariants" | "terminal" => discard (statePred st S ref)
  | "step_constraints" | "step_properties" => discard (stepPred st S ref)
  | "properties" => discard (trProp st S ref)
  | "fairness" =>
    let cx : Cx := { st, unit := 0, fn := "fair", self := some "self" }
    discard (trFair S 999 (Model.selfTy S) cx ref)
  | _ => throw "unexpected read root"

def replay (st : Check.St) (p : Position) (q : Key) : E Unit :=
  if st.consts.contains marker then .error "reserved observation key"
  else run (redirect st q) p

/-- Do not accept a diagnostic just because it ends in a number. -/
def measure (st : Check.St) (p : Position) (q : Key) : Option Nat :=
  match replay st p q with
  | .ok _ => none
  | .error msg =>
    let n := (msg.splitOn " ").getLast?.bind String.toNat?
    n.filter fun k => msg == missingConstant marker k

theorem measured {st p q n} (hit : measure st p q = some n) :
    replay st p q = .error (missingConstant marker n) := by
  unfold measure at hit
  cases h : replay st p q with
  | ok => simp [h] at hit
  | error msg =>
    rw [h] at hit
    change ((msg.splitOn " ").getLast?.bind String.toNat?).filter
      (fun k => msg == missingConstant marker k) = some n at hit
    have exactMsg : msg = missingConstant marker n :=
      eq_of_beq (Option.filter_eq_some_iff.mp hit).2
    rw [exactMsg]

end Budget
end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
