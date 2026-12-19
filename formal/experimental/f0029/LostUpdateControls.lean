import LostUpdate
import ModelMeaningControls

namespace F0029.LostUpdate.Controls
open Machine Machine.Controls Surface

-- Entry reordering and value swapping are distinct mutations.
def swapEntries (g : Graph) := editItems g (·.map fun
  | .model m => match m.entries with
    | [a,i,n,p,d] => .model {m with entries := [a,n,i,p,d]}
    | _ => .model m
  | x => x)

def swapRefs (g : Graph) := transform g fun
  | .set k e sp =>
    let e' := match k.text with
      | "init" => replaceKey e "State" "next"
      | "next" => replaceKey e "State" "init"
      | _ => e
    .set k e' sp
  | e => e

#guard ["one_proc","two_procs"].all fun n =>
  (Machine.Controls.result (swapEntries graph) n).isNone && (Machine.Controls.result (swapRefs graph) n).isNone

def twice (g : Graph) := invariants g fun e => [e,e]

def bothRequested (m : Pipeline.Model) : Bool :=
  m.invs.length == 2 && Pipeline.replayInv m bothReadZero 0 && Pipeline.replayInv m bothReadZero 1

-- A checker that drops the second occurrence still refutes safety.
-- The retention control has to distinguish it from the intact output.
#guard (Machine.Controls.result (twice graph)).any fun m =>
  let dropped := {m with invs := m.invs.take 1}
  bothRequested m && Pipeline.replayInv dropped bothReadZero 0 && !bothRequested dropped

#guard !Pipeline.replayInv two.model (bothReadZero.eraseIdx 2) 0
#guard !Pipeline.replayInv two.model bothReadZero 1
#guard !Pipeline.replayInv one.model bothReadZero 0
#guard !Pipeline.verifyK one.model 0 && !Pipeline.verifyK two.model 32
#guard !Pipeline.replayInv two.model (pairState 2 .third .third :: bothReadZero.tail) 0

def constantPredicate (g : Graph) (b : Bool) := change g "no_lost_update" fun f =>
  {f with body := .mk [] (.mk (.bool b) f.span) f.span}

#guard (Machine.Controls.result (constantPredicate graph true)).any fun m =>
  Pipeline.verifyK m 32 && Pipeline.isTraceB m bothReadZero && !Pipeline.replayInv m bothReadZero 0
#guard (produce (constantPredicate graph false) "two_procs").any fun c =>
  Pipeline.replayInv c.model bothReadZero 0 && !c.clean bothReadZero

def changeRecord (g : Graph) (method field : String) (edit : Expr → Expr) :=
  change g method fun f =>
    match f.body with
    | .mk stmts (.mk (.struct path tys fields base) sp) s =>
      let fs := fields.map fun (id,e) => (id, if id.text == field then e.map edit else e)
      {f with body := .mk stmts (.mk (.struct path tys fs base) sp) s}
    | _ => f

def counter (g : Graph) (start delta : Int) :=
  let g := changeRecord g "init" "x" fun | .mk _ s => .mk (.int start) s
  changeRecord g "write" "x" fun
    | .mk (.binary .add x (.mk _ s)) sp => .mk (.binary .add x (.mk (.int delta) s)) sp
    | e => e

#guard (Machine.Controls.result (counter graph 0 2) "one_proc").any fun m =>
  !Pipeline.verifyK m 32 && Pipeline.replayInv m (Pipeline.findBad m 32) 0

-- Overflow is a failure but cannot stand in for a named false result.
#guard (Machine.Controls.result (counter graph 9223372036854775807 1) "one_proc").any fun m =>
  let bad := Pipeline.findBad m 32
  !Pipeline.verifyK m 32 && Pipeline.replayErr m bad && !Pipeline.replayInv m bad 0

-- A different declaration order still implements the same algorithm.
#guard (Machine.Controls.result (reversed graph) "one_proc").any (Pipeline.verifyK · 32) &&
  (Machine.Controls.result (reversed graph)).any fun m =>
    Pipeline.replayInv m (Pipeline.findBad m 32) 0 && !Pipeline.isTraceB m bothReadZero

end F0029.LostUpdate.Controls
