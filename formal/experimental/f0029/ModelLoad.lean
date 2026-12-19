import ModelVerdicts

namespace F0029.Machine
open TypedTLA Pipeline
variable {g : Surface.Graph} {name : String}

/-- Loading stops at the first fault or false assumption. Positions are
zero based, including repeated requests. It precedes the transition system. -/
inductive Load where
  | constantFault (key : String)
  | fault (index : Nat)
  | rejected (index : Nat)
  | ready
  deriving BEq, Repr, DecidableEq

def inspectAssumptions (i : Nat) : List EvalRes → Load
  | [] => .ready
  | .ok (.bool true) :: xs => inspectAssumptions (i+1) xs
  | .ok (.bool false) :: _ => .rejected i
  | _ => .fault i

def loadResult (cs : List (String × EvalRes)) (as : List EvalRes) : Load :=
  match cs.find? (fun (_,r) => match r with | .err => true | .ok _ => false) with
  | some (k,_) => .constantFault k
  | none => inspectAssumptions 0 as

def Source.constants (s : Source g name) :=
  s.plan.constants.map fun f => (f.key, f.body.eval s.size (fun _ => none))

def Source.load (s : Source g name) := loadResult s.constants s.assumptions

def emitConstants (n : Nat) : Evidence Global fs → List (String × Expr)
  | .nil => []
  | .cons (x := f) d ds => (f.key,d.emit n) :: emitConstants n ds

theorem constantValues (ds : Evidence Global fs) :
    (emitConstants n ds).map (fun (k,e) => (k,evalM machineCfg .empty ρ e)) =
    fs.map (fun f => (f.key,f.body.eval n ρ)) := by
  induction ds <;> simp_all [emitConstants,Value.preserves]

def Checked.constants (c : Checked g name) :=
  (emitConstants c.source.size c.proof.constants).map fun (k,e) => (k,c.model.ev (fun _ => none) e)

def Checked.load (c : Checked g name) :=
  loadResult c.constants (c.model.assumes.map (c.model.ev (fun _ => none)))

theorem Checked.load_eq (c : Checked g name) : c.load = c.source.load := by
  have h : c.constants = c.source.constants := constantValues c.proof.constants
  rw [load,Source.load,h,c.assumptions]

end F0029.Machine
