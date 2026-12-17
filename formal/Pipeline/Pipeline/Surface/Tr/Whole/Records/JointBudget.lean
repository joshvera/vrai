import Pipeline.Surface.Tr.Whole.Records.JointSites
import Pipeline.Surface.Tr.Props

/-! F0019 / #449. Measure a constant by replaying its request against a
persistent copy of the recording. Vary only the cost of the selected
lookup. Two adjacent probes must straddle the transition from a fixed
refusal to fuel exhaustion. The translator (including its refusal
stability theorem) is unchanged. Neither probe can translate the request
successfully. Reach does not import this module. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
open _root_.Surface

namespace Budget

private def marker := "$joint.read"
def stop := "translator: self outside a method"

/-- A constant has no self. Each preceding Boolean costs exactly one
step of trList. Use a fresh unit so there are no source coercions. -/
def padding (n : Nat) : List SExpr :=
  List.replicate n (.mk (.bool true) default) ++ [.mk .selfValue default]

theorem padding_cut (cx : Cx) (Φ : TypedTLA.FnTyEnv) (Γ : TypedTLA.TyEnv)
    (closed : cx.self = none) (plain : cx.wantAtRec cx.unit default = none)
    (n : Nat) :
    trList (n+2) Φ Γ cx (padding n) = .error stop ∧
    trList (n+1) Φ Γ cx (padding n) = fuelErr := by
  have head (k : Nat) : tr (k+1) Φ Γ cx (.mk (.bool true) default) =
      .ok ⟨.bool,Tm.boolLit true⟩ := by
    rw [tr.eq_def]; simp only [plain] <;> rfl
  induction n with
  | zero =>
    have last : tr 1 Φ Γ cx (.mk .selfValue default) = .error stop := by
      rw [tr.eq_def]; simp only [plain,closed] <;> rfl
    constructor
    · rw [show padding 0 = [.mk .selfValue default] from rfl,trList.eq_def]
      simp only [last,Bind.bind,Except.bind] <;> rfl
    · rw [show padding 0 = [.mk .selfValue default] from rfl,trList.eq_def]
      simp only [tr.eq_1,Bind.bind,Except.bind] <;> rfl
  | succ n ih =>
    have more : padding (n+1) = .mk (.bool true) default :: padding n := by
      simp only [padding,List.replicate_succ,List.cons_append]
    constructor
    · rw [more,trList.eq_def]
      simp only [head,ih.1,Bind.bind,Except.bind] <;> rfl
    · rw [more,trList.eq_def]
      simp only [head,ih.2,Bind.bind,Except.bind] <;> rfl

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

/-- Only the selected resolution reads the probe. Keep the caller's
real declared type and layout. The tuple never returns a value. -/
private def withProbe (st : Check.St) (q : Key) (n : Nat) (f : Check.St → E Unit) : E Unit := do
  if st.consts.contains marker then throw "reserved observation key"
  let some (.const k) := recorded st q | throw "missing constant resolution"
  let some d := st.consts.get? k | throw "missing constant declaration"
  let probe := { d with
    valueUnit := st.units.size
    value := some (.mk (.tuple (padding n)) default) }
  f { (redirect st q) with consts := st.consts.insert marker probe }

def replay (st : Check.St) (p : Position) (q : Key) (n : Nat) : E Unit :=
  withProbe st q n (fun changed => run changed p)

/-- Re-run just the path with the same recording and instance. Ordinary
resolution can still have instance-specific type or coercion information. -/
def isolated (st : Check.St) (caller : String) (q : Key) (k n : Nat) : E Unit :=
  withProbe st q n fun changed => do
    let (_,u,lo,hi) := q
    let sp : Span := ⟨lo,hi⟩
    let cx : Cx := { st := changed, unit := u, key := caller, fn := "" }
    discard (tr k .empty (fun _ => none) cx (.mk (.path ⟨[],sp⟩) sp))

private def findCut (before : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0,lo,_ => lo
  | n+1,lo,hi =>
    if hi ≤ lo+1 then lo else
    let mid := (lo+hi)/2
    if before mid then findCut before n mid hi else findCut before n lo mid

private def reply : E Unit → Option String
  | .ok _ => none
  | .error msg => some msg

private theorem replied {x : E Unit} {s : String} (h : reply x = some s) :
    x = .error s := by
  cases x <;> simp_all [reply]

/-- First vary the size of the value inside the request, then vary the
fuel of tr on the isolated path to reproduce that boundary. No fixed
wrapper cost enters the result. Both searches only propose candidates.
All five translator outcomes must agree before emitting a budget. -/
def measure (st : Check.St) (p : Position) (caller : String) (q : Key) : Option Nat :=
  let attempt := replay st p q
  let path := isolated st caller q
  let n := findCut (fun i => reply (attempt i) == some stop) 10 0 1000
  let k := findCut (fun j => reply (path j n) == some exhausted) 10 0 1000 + 1
  if reply (attempt n) = some stop ∧ reply (attempt (n+1)) = some exhausted ∧
      reply (path k n) = some stop ∧ reply (path k (n+1)) = some exhausted ∧
      reply (path (k-1) n) = some exhausted then some k
  else none

def Witness (st : Check.St) (p : Position) (caller : String) (q : Key) (k : Nat) : Prop :=
  ∃ n, replay st p q n = .error stop ∧ replay st p q (n+1) = .error exhausted ∧
    isolated st caller q k n = .error stop ∧ isolated st caller q k (n+1) = .error exhausted ∧
    isolated st caller q (k-1) n = .error exhausted

theorem measured {st p caller q k} (hit : measure st p caller q = some k) :
    Witness st p caller q k := by
  simp only [measure] at hit
  split at hit
  · rename_i ok
    rw [← Option.some.inj hit]
    exact ⟨_,replied ok.1,replied ok.2.1,replied ok.2.2.1,
      replied ok.2.2.2.1,replied ok.2.2.2.2⟩
  · contradiction

end Budget
end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
