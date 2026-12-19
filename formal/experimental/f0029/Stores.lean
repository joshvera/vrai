import ModelVerdicts
import SurfaceQuote
import AtomInputs

namespace F0029.Stores
open Machine TypedTLA Pipeline

elab "kv_input%" : term => quoteGraph AtomInputs.kvstore
elab "snapshot_input%" : term => quoteGraph AtomInputs.keyValueStore

def kv : _root_.Surface.Graph := kv_input%
def snapshot : _root_.Surface.Graph := snapshot_input%

def bindings (h : Frame.Header) : List (String × List String) :=
  (h.carrier.text,h.labels.map (·.text)) :: h.more.map fun d => (d.name.text,d.labels.map (·.text))

#guard (Frame.produce kv "three_keys").toOption.any fun c =>
  bindings c.header == [("Key",["A","B","C"]),("Val",["X","Y","Z"])] &&
  c.header.invs.isEmpty && c.header.deadlock

#guard (Frame.produce snapshot "small").toOption.any fun c =>
  bindings c.header == [("Key",["k1","k2"]),("Val",["v1","v2"]),("TxId",["t1","t2","t3"])] &&
  c.header.invs.map Frame.Ref.key == [("State","tx_lifecycle")] && c.header.deadlock

#guard (produce kv "three_keys").isSome
#guard (produce snapshot "small").isSome

set_option maxHeartbeats 2000000

def requests : Checked kv "three_keys" :=
  (produce kv "three_keys").get (by decide +kernel)

def transactions : Checked snapshot "small" :=
  (produce snapshot "small").get (by decide +kernel)

/-- A real start with local safety at every initial state. No conclusion
about local safety beyond this frontier. -/
def startsWell (m : Model) :=
  let t := SearchK.search m 1
  checkGlobal m t && (m.evA (fun _ => none) m.init).1.all (checkAt m t)

theorem startsWell_sound {m : Model} (h : startsWell m = true) :
    m.Global ∧ ∀ v, m.Init v → m.Local v := by
  simp only [startsWell, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨(checkGlobal_sound h.1).1, fun v hv => (checkAt_sound (h.2 v hv)).1⟩

structure Translated (c : Checked g name) (domains : List (String × List String))
    (invariants : List (String × String)) : Prop where
  input : produce g name = some c
  typed : c.model.Typed c.source.plan.state.core
  labels : bindings c.source.frame.header = domains
  requested : c.source.frame.header.invs.map Frame.Ref.key = invariants
  retained : c.model.invs.length = invariants.length
  policy : c.model.deadlock = true
  start : c.model.Global ∧ ∀ v, c.model.Init v → c.model.Local v
  initial : c.model.evA (fun _ => none) c.model.init = c.source.initial
  next : ∀ v, c.model.evA (Model.env v) c.model.next = c.source.successors v
  observed : ∀ v, c.model.invs.map (c.model.ev (Model.env v)) = c.source.observations v
  reaches : ∀ v, Reachable c.model.Init c.model.Next v ↔ Reachable c.source.starts c.source.follows v
  safety : Safe c.model ↔ c.source.safe

theorem three_keys :
    Translated requests [("Key",["A","B","C"]),("Val",["X","Y","Z"])] [] :=
  ⟨produce_complete _,requests.typed,by decide +kernel,by decide +kernel,
   by decide +kernel,by decide +kernel,startsWell_sound (by decide +kernel),
   requests.initial,requests.successors,
   requests.observations,requests.reachable,requests.safe_iff⟩

theorem small : Translated transactions
    [("Key",["k1","k2"]),("Val",["v1","v2"]),("TxId",["t1","t2","t3"])]
    [("State","tx_lifecycle")] :=
  ⟨produce_complete _,transactions.typed,by decide +kernel,by decide +kernel,
   by decide +kernel,by decide +kernel,startsWell_sound (by decide +kernel),
   transactions.initial,transactions.successors,
   transactions.observations,transactions.reachable,transactions.safe_iff⟩

#print axioms three_keys
#print axioms small
end F0029.Stores
