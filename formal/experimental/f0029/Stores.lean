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

end F0029.Stores
