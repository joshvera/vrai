import ModelEvidence
import ModelSourceControls

namespace F0029.Machine
open TypedTLA

def closed : Context := fun _ => none
def inScope := Context.extend closed "q" .atom
#guard (expect .int (infer inScope missing)).isSome
#guard (infer closed missing).isNone
#guard (infer closed (.eq (.inl (.sum .bool .bool) (.flag false)) (.int 0))).isNone
#guard (infer closed (.implies (.flag false) maxPlus)).isNone
#guard (infer inScope (.update table (.name "q") (.inl (.sum .bool .bool) (.flag false)))).isNone
#guard (expect .bool (infer closed (.all "q" .primary (.eq missing (.int 2))))).isSome
#guard (expect .int (infer closed maxPlus)).isSome

def invoked : Step := .over "p" .primary (.call "read" "q" .atom (.name "p") (.give missing))
#guard (check closed .int invoked).isSome
#guard (check closed .int (.require (.flag false) (.give missing))).isNone
#guard (check closed .int (.either invoked (.give (.flag true)))).isNone
#guard (check closed .int (.call "read" "q" .atom (.int 0) (.give missing))).isNone

#print axioms Value.complete
#print axioms Body.complete
end F0029.Machine
