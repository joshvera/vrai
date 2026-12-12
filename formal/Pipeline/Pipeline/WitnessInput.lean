import Pipeline.Constrained
import Pipeline.Surface.Diff
import Pipeline.Surface.Tr.Accept
import Pipeline.Surface.GenG.LostUpdate
import Surface.Json

/-! The M0 fixture adapter, shared with the base experiment. The harness checks
the source/export and v1 envelope, then supplies chronological rows in a,b order. -/
namespace Pipeline.Witness

open TypedTLA
open Pipeline.Surface

structure Row where
  x : Int
  pa : Nat
  pb : Nat
  ra : Int
  rb : Int
  deriving Lean.FromJson

structure Report where
  name : String
  states : List Row
  deriving Lean.FromJson

structure Binding where
  model : Tr.TModel
  firstAtom : Nat
  key : String
  pred : TypedTLA.Expr

/-- Specialize to exactly this checked layout, including constructor and atom order.
The only invariant must be the translated source declaration. In particular we
refuse any extra generated type predicate instead of guessing an offset. -/
def load : Except String Binding := do
  let g ← Lean.Json.parse GenG.lostUpdate >>= _root_.Surface.decodeGraph
  let t := (← Tr.accept g "two_procs").model
  let st ← Front.run g "two_procs"
  let (.def_ sid, S) ← Tr.stateOf st | throw "state"
  let some { kind := .struct [x, pc, reg], .. } := st.types[sid]? | throw "fields"
  let .map (.def_ p) (.def_ c) := pc.ty | throw "pc"
  let .map (.def_ q) .int := reg.ty | throw "reg"
  let .int := x.ty | throw "x"
  let some { kind := .atoms ["a", "b"], .. } := st.types[p]? | throw "Proc"
  let some { kind := .variant cs, .. } := st.types[c]? | throw "Pc"
  unless p == q && [x.name, pc.name, reg.name] == ["x", "pc", "reg"] &&
      cs.map (·.name) == ["Read", "Write", "Done"] && cs.all (·.fields.isEmpty) &&
      S == t.S && S == .pair .int (.pair (.map .atom (.sum .bool (.sum .bool .bool)))
        (.map .atom .int)) do throw "layout"
  let some refs := Tr.setting st "invariants" | throw "invariants"
  let [r] := Tr.listOf refs | throw "expected one invariant"
  let (_, u, key) ← Tr.refFn st r
  let pred := (← Tr.statePred st S r).e
  unless u == 0 && t.M.invs == [pred] do throw "invariant alignment"
  let cx : Tr.Cx := { st, unit := u, fn := "witness" }
  return ⟨t, cx.atomBase p, key, pred⟩

def decode (base : Nat) (r : Row) : Val :=
  let table (a b : Val) := Val.map (sortEntries [(.atom base, a), (.atom (base + 1), b)])
  let pc (i : Nat) := injectV i 3 (payloadV [])
  tupV [.int r.x, table (pc r.pa) (pc r.pb), table (.int r.ra) (.int r.rb)]

def traceOf (b : Binding) (r : Report) : List Val :=
  (r.states.map (decode b.firstAtom)).reverse

end Pipeline.Witness
