import QueensReplay
import ModelResolveControls

namespace F0029.Cohort.Queens
open Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

-- Change the actual in the final comprehension to queens.push(true).
def wrongColumn := Machine.Controls.change queens "place_queen" fun f =>
  match f.body with
  | .mk ss (.mk (.any bs (.block (.mk defs tail s))) t) u =>
    let defs := defs.map fun
      | .let_ p ty (.mk (.setOf (.mk (.method r m [.mk none (.mk _ x)]) a) ds g) b) sp =>
        let v := _root_.Surface.Expr.mk (.method r m [.mk none (.mk (.bool true) x)]) a
        .let_ p ty (.mk (.setOf v ds g) b) sp
      | d => d
    {f with body := .mk ss (.mk (.any bs (.block (.mk defs tail s))) t) u}
  | _ => f

theorem push_type :
    (readSource wrongColumn "four").isSome = true ∧
    (produce wrongColumn "four").isNone = true ∧
    (infer (fun _ => none) (.append (.seqOne (.int 1)) (.seqOne (.flag true)))).isNone = true :=
  by decide +kernel

def indexAt (i : Int) : Option EvalRes := do
  let e := Term.atIndex (.append (.seqOne (.int 2)) (.seqOne (.int 4))) (.int i)
  let v ← Machine.expect .int (infer (fun _ => none) e)
  return evalM machineCfg .empty (fun _ => none) (v.emit 0)

theorem index_bounds :
    indexAt (-1) = some .err ∧ indexAt 0 = some (.ok (.int 2)) ∧
    indexAt 1 = some (.ok (.int 4)) ∧ indexAt 2 = some .err := by decide +kernel

def generated (v : Val) := game.model.invs.head?.map (game.model.ev (Model.env v))

-- Check both fields and both endpoints. These are probes, not reachable states.
def low := make [[1,0,4]] []
def high := make [] [[2,4,5,3]]
def forged := make [[1],[3],[4]] [[2,4,1,1]] :: trace.tail

theorem controls :
    generated low = some (.ok (.bool false)) ∧ generated high = some (.ok (.bool false)) ∧
    generated (make [[1,4,1]] []) = some (.ok (.bool true)) ∧
    isTraceB game.model forged = false ∧ replayInv game.model trace 2 = false := by
  decide +kernel

#print axioms push_type
#print axioms index_bounds
#print axioms controls
#print axioms ValueIn.complete
#print axioms ValueIn.typed
#print axioms ValueIn.preserves
end F0029.Cohort.Queens
