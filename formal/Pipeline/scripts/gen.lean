import Pipeline
open Pipeline

/-- Write `Pipeline/Proofs/<file>.lean` holding the state tree `<name>` of model `M`. -/
def gen (file name : String) (M : Model) : IO Unit := do
  match emitTree name M with
  | .ok s => IO.FS.writeFile s!"Pipeline/Proofs/{file}.lean" ("import Pipeline.Tree\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n" ++ s)
  | .error e => throw (IO.userError e)

#eval gen "TokenRingTree44" "Pipeline.TokenRing.tree44" (TokenRing.model 4 4)
#eval gen "PaxosTreeOne" "Pipeline.Paxos.treeOne" (Paxos.model Paxos.oneAcceptor)
