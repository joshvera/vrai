import FifoSafety
import ModelMeaningControls

namespace F0029.Cohort.Fifo
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

open _root_.Surface in
def badAck := Machine.Controls.change fifo "buf_rcv" fun f =>
  match f.body with
  | .mk ss (.mk (.struct id ts [(input,some orig),q] base) sp) body =>
    let point := fun n => (⟨100000+n,100001+n⟩ : Span)
    let field := fun k n => _root_.Surface.Expr.mk
      (.field (.mk .selfValue (point n)) ⟨k,point (n+1)⟩) (point (n+2))
    let len := _root_.Surface.Expr.mk (.method (field "q" 0) ⟨"len",point 3⟩ []) (point 4)
    let full := _root_.Surface.Expr.mk (.binary .eq len (.mk (.int 3) (point 5))) (point 6)
    let bad := _root_.Surface.Expr.mk (.struct ⟨[⟨"Chan",point 7⟩],point 8⟩ []
      [(⟨"ack",point 9⟩,some (.mk (.int 2) (point 10)))] (some (field "input" 11))) (point 14)
    let changed := _root_.Surface.Expr.mk (.if_ full (.mk [] bad (point 15)) (some orig)) (point 16)
    {f with body := .mk ss (.mk (.struct id ts [(input,some changed),q] base) sp) body}
  | _ => f

def bad : Constrained badAck "three_messages" :=
  (produceConstrained badAck "three_messages").get (by decide +kernel)

def phase (r a : Bool) (len : Nat) :=
  state (chan (.atom 0) r a) (chan (.atom 0) false false) (List.replicate len (.atom 0))

def full := phase false true 3
def trace := [full,phase true true 3,phase true false 2,phase false false 2,
  phase false true 1,phase true true 1,phase true false 0,phase false false 0]

def excluded := state (.pair (.atom 0) (.pair (.int 0) (.int 2)))
  (chan (.atom 0) false false) (List.replicate 4 (.atom 0))

def clean (m : Model) (v : Val) :=
  let steps := m.evA (Model.env v) m.next
  !steps.2 && !steps.1.isEmpty && m.stateIn v == some true &&
    m.invs.all (fun e => isTrue (m.ev (Model.env v) e)) &&
    steps.1.all (fun w => (m.stateIn w).isSome &&
      m.invs.all (fun e => match m.ev (Model.env w) e with
        | .ok (.bool _) => true
        | _ => false))

theorem excluded_failure :
    replayC bad.model trace = true ∧ trace.all (clean bad.model) = true ∧
    trace.tail.all (localCB bad.model) = true ∧
    bad.source.base.initial.2 = false ∧ bad.source.base.assumptions = [] ∧
    bad.source.base.follows full excluded ∧ bad.source.test excluded = some false ∧
    bad.source.base.observations excluded = [.ok (.bool false)] ∧
    isTraceCB bad.model (excluded :: trace) = false ∧
    isTraceCB queue.model trace = true ∧ replayC queue.model trace = false := by
  unfold Source.follows
  decide +kernel

theorem mutant_refuted : ¬ SafeC bad.model ∧ ¬ bad.source.safe :=
  let h := replayC_refutes excluded_failure.1
  ⟨h,fun ok => h (bad.safe_iff.mpr ok)⟩

def missing := Machine.Controls.change fifo "q_constraint" fun f =>
  {f with name := {f.name with text := "another_predicate"}}

def twice := Machine.Controls.transform fifo fun
  | .set k (.mk (.seq xs) sp) d => .set k (.mk (.seq (xs ++ xs)) sp) d
  | e => e

theorem controls :
    ((produceConstrained twice "three_messages").map
      (fun c => c.model.constraints.length)) = some 2 ∧
    (produceConstrained missing "three_messages").isNone = true ∧
    (produceConstrained queue.source.input.base "three_messages").isNone = true ∧
    ordered [.ok (.bool false),.err] = some false ∧ ordered [.err,.ok (.bool false)] = none ∧
    (Term.head (.emptySeq .atom)).eval 3 (fun _ => none) = .err ∧
    (Term.tail (.emptySeq .atom)).eval 3 (fun _ => none) = .err ∧
    (infer (fun _ => none) (.tail (.int 1))).isNone = true := by decide +kernel

#print axioms excluded_failure
#print axioms mutant_refuted
#print axioms controls
end F0029.Cohort.Fifo
