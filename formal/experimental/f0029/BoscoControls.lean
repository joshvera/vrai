import BoscoSafety
import ModelResolveControls

namespace F0029.Cohort.Bosco
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
open Machine.Controls

-- Weaken only the one-step decision for 0, leaving the declared
-- constants, the three assumptions and the other actions intact.
def weak := change bosco "upon_one_step0" fun f =>
  match f.body with
  | .mk [.require (.mk (.binary .and enough (.mk (.binary .ge votes (.mk _ z)) g)) a) r] e t =>
    let test := Surface.Expr.mk (.binary .ge votes (.mk (.int 2) z)) g
    {f with body := .mk [.require (.mk (.binary .and enough test) a) r] e t}
  | _ => f

def broken : Checked weak "four" := (produce weak "four").get (by decide +kernel)

def p1 := Val.int 1
def p2 := Val.int 2
def p3 := Val.int 3
def p4 := Val.int 4

-- Deliver pending echoes during the sends to keep the number of
-- undelivered subsets small during kernel replay.
def first (b : Votes) := send (received (start b) p1 faulty) p1 b.1
def second (b : Votes) := send (received (first b) p2
  [msg p1 b.1,msg p4 true]) p2 b.2.1
def broadcast (b : Votes) := send (received (second b) p3
  ((second b).sent ++ faulty)) p3 b.2.2

def broadcastTrace (b : Votes) : List Val :=
  [enc (broadcast b),enc (second b),enc (first b),enc (start b)]

-- Process 1 hears two zeros among three senders. Process 2 hears
-- two ones among three and proposes 1 to the underlying consensus.
def conflict : List Val :=
  let b := (false,true,true)
  let d := go (received (broadcast b) p1 [msg p1 false,msg p2 true]) p1 (tag 4)
  let u := go (received d p2 [msg p2 true]) p2 (tag 7)
  enc u :: enc d :: broadcastTrace b

-- A faulty process can send both echoes in the same delivery.
def decideZero : List Val :=
  let b := (false,false,false)
  let d := go (received (broadcast b) p1 (broadcast b).sent) p1 (tag 4)
  enc d :: broadcastTrace b

#guard replayInv broken.model conflict 3 && !replayErr broken.model conflict &&
  broken.clean conflict && !isTraceB byzantine.model conflict
#guard isTraceB byzantine.model decideZero && byzantine.clean decideZero

theorem conflict_replays :
    Prepared broken
      ["N","T","F","CORR","BYZ_MSGS","MORE_N_PLUS_3T_DIV_2","MORE_N_MINUS_T_DIV_2"]
      ["constants_are_natural","resilience","thresholds"]
      ["lemma3_0","lemma3_1","lemma4_0","lemma4_1"] 1 true ∧
    conflict.length = 6 ∧ broken.Violation conflict 2 := by
  exact ⟨prepare _ (by decide +kernel),by decide +kernel,
    broken.violation (by decide +kernel) (by decide +kernel)⟩

theorem equivocating_sender :
    byzantine.source.trace decideZero ∧ byzantine.Clean decideZero := by
  exact ⟨(byzantine.trace_iff _).mp (isTraceB_sound (by decide +kernel)),
    byzantine.clean_sound (by decide +kernel)⟩

#print axioms conflict_replays
#print axioms equivocating_sender
end F0029.Cohort.Bosco
