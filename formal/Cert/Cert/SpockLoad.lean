import Cert.Spock
import Cert.Cli

/-! Loading the graph of a certificate file that `spock check --certificate` wrote (F0014,
JSON, version 3): the `World` built from its program, and the file's states, initial states
and edges aligned with that World's enumeration order. For `spockworld` (F0016's Spock/TLC
differential). The file's ranking (`q`, `levels`) is not read here: `tlc/transport.py`
carries it to TLC's World, where `tlccert` checks it. -/

open Lean (Json)
open SpockIR SpockCert

structure Loaded where
  w : World
  /-- The file's states. -/
  st : Array Val
  /-- Per initial state of the World (`World.initsL`), its node; `st.size` if it is none. -/
  ini : Array Nat
  /-- Per node, per step of the World from it (`World.succL`), the node of the target among
      the file's edges of that node; `st.size` if it is none. -/
  tgt : Array (Array Nat)
  /-- The file's edges, as written. -/
  edges : Array (Array Nat)

def load (path : String) : IO Loaded := do
  let doc ← readJson path
  let pj ← liftD "program" (field doc "program")
  let cj ← liftD "certificate" (field doc "certificate")
  let nodes ← liftD "nodes" (do arr (← field cj "nodes"))
  let st ← nodes.toArray.mapM fun n => liftD "state" (decodeVal n)
  let ejs ← liftD "edges" (do arr (← field cj "edges"))
  let edges ← ejs.toArray.mapM fun e => liftD "edges" (do (← nats e).toArray |> pure)
  let version ← liftD "version" (do nat (← field cj "version"))
  unless version == 3 do throw (IO.userError s!"certificate version {version}; this loader reads version 3")
  let k ← liftD "refinement" (do nat (← field cj "refinement"))
  let w ← liftD "world" (World.ofProgram pj k)
  let size := st.size
  let initN ← liftD "init" (do nats (← field cj "init"))
  let ini := w.initsL.toArray.map fun s =>
    ((initN.find? fun n => st.getD n default == s)).getD size
  -- Edges: for each node, the World's successors in its order, matched by target state.
  let mut tgt := #[]
  for n in [0:size] do
    let row := edges.getD n #[]
    let succs := w.succL (st.getD n default)
    tgt := tgt.push (succs.toArray.map fun s' =>
      (row.find? fun to => st.getD to default == s').getD size)
  return { w, st, ini, tgt, edges }
