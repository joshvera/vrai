import ModelSource
namespace F0029.Machine
open TypedTLA

def empty : ValEnv := fun _ => none
def table := Term.tabulate "p" .primary (.int 2)
def missing := Term.index table (.name "q")
def maxPlus := Term.add (.int 9223372036854775807) (.int 1)
#guard maxPlus.eval 1 empty == .err
#guard (Term.implies (.flag false) maxPlus).eval 1 empty == .ok (.bool true)
#guard (Term.len table).eval 2 empty == .ok (.int 2)
#guard missing.eval 2 (empty.extend "q" (.atom 2)) == .err
#guard (Step.require (.flag false) (.give maxPlus)).run 2 empty == ([], false)
#guard (Step.over "p" .primary (.either (.give (.name "p")) (.give maxPlus))).run 2 empty ==
  ([.atom 0, .atom 1], true)

end F0029.Machine
