import ModelLower
import ModelEvidenceControls
namespace F0029.Machine
open TypedTLA

def evaluate (n : Nat) (b : Step) : Option Outcomes := do
  let v ← check closed .int b
  return evalActionM machineCfg empty (v.emit n)

#guard evaluate 2 invoked == some ([.int 2, .int 2], false)
#guard evaluate 2 (.either invoked (.give maxPlus)) == some ([.int 2, .int 2], true)
#guard evaluate 2 (.give (.len table)) == some ([.int 2],false)
#guard evaluate 0 (.over "p" .primary (.give maxPlus)) == some ([],false)
#guard evaluate 2 (.give (.len (.update table (.int 1) (.int 2)))) == none

#print axioms Context.core_extend
#print axioms Context.core_receiver
#print axioms Value.typed
#print axioms Body.typed
#print axioms Value.preserves
#print axioms Body.preserves
#print axioms canon_idem
end F0029.Machine
