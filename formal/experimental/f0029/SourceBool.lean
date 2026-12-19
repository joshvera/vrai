import ModelSource

/- Match Term.eval's Boolean cases in the same order so symbolic evaluation
reduces by definitional equality even with a blocked right-hand side. -/
namespace F0029.Machine
open TypedTLA

def andR (a b : EvalRes) : EvalRes :=
  match a with
  | .ok (.bool false) => .ok (.bool false)
  | .ok (.bool true) => match b with | .ok (.bool v) => .ok (.bool v) | _ => .err
  | _ => .err

def orR (a b : EvalRes) : EvalRes :=
  match a with
  | .ok (.bool true) => .ok (.bool true)
  | .ok (.bool false) => match b with | .ok (.bool v) => .ok (.bool v) | _ => .err
  | _ => .err

def impR (a b : EvalRes) : EvalRes :=
  match a with
  | .ok (.bool false) => .ok (.bool true)
  | .ok (.bool true) => match b with | .ok (.bool v) => .ok (.bool v) | _ => .err
  | _ => .err

end F0029.Machine
