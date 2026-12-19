import BoscoStep
import Pipeline.IR.Values

/- Fix the initial votes as witnesses throughout reachability. Allow both
echoes from the faulty process. Each correct sender is restricted to the
echo of its own vote. -/
namespace F0029.Cohort.Bosco
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

abbrev Votes := Bool × Bool × Bool
def vote (b : Votes) (p : Val) :=
  if p = .int 1 then b.1 else if p = .int 2 then b.2.1 else b.2.2

def messages (b : Votes) := canonSet ((procs.map fun p => msg p (vote b p)) ++ faulty)
def possible (b : Votes) (ms : Msgs) := ∀ m ∈ ms, m ∈ messages b
def uniform (b : Votes) (v : Bool) := decide (b = (v,v,v))

def phases := (List.range 8).map tag
-- A one-step decision requires unanimity of the correct votes.
-- Under unanimity no process may propose the opposite value.
def permits (b : Votes) (q : Val) :=
  (decide (q ≠ tag 4) || uniform b false) &&
  (decide (q ≠ tag 5) || uniform b true) &&
  (decide (q ≠ tag 6) || !uniform b true) &&
  (decide (q ≠ tag 7) || !uniform b false)

def atProc (b : Votes) (p q : Val) :=
  decide (q ∈ phases) && permits b q &&
    (decide (q ≠ tag 0) || !vote b p) && (decide (q ≠ tag 1) || vote b p)

structure Inv (b : Votes) (s : World) : Prop where
  phases : ∀ p ∈ procs, atProc b p (s.pc p) = true
  sent : possible b s.sent
  seen : ∀ p ∈ procs, possible b (s.inbox p)

def fires (r : EvalRes) (ok : Bool) : Bool :=
  match r with
  | .ok (.bool false) => true
  | .ok (.bool true) => ok
  | _ => false

def allows (b : Votes) (q : Val) (ms : Msgs) : Bool :=
  let t := test q ms
  fires (t 0 0) (decide (q = tag 0)) &&
  fires (t 1 0) (decide (q = tag 1)) &&
  fires (t 2 0) (permits b (tag 4)) &&
  fires (t 3 0) (permits b (tag 5)) &&
  fires (t 4 0) (fires (t 4 1) (permits b (tag 6))) &&
  fires (t 5 0) (fires (t 5 1) (permits b (tag 7))) &&
  fires (t 6 0) (fires (t 6 1) (permits b (if q = tag 2 then tag 6 else tag 7)))

-- Enumerate only a single process's view. Unlike a test on a few
-- reachable states, 'permitted' covers every admissible inbox.
def checkVote (b : Votes) :=
  (sublistsBySize (messages b)).all fun ms => phases.all fun q => allows b q ms

theorem check_votes (b : Votes) : checkVote b = true := by
  obtain ⟨x,y,z⟩ := b
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem permitted {b : Votes} {ms : Msgs} {q : Val} (h : possible b ms)
    (hq : q ∈ phases) : allows b q (canonSet ms) = true := by
  have sub : (canonSet ms).Sublist (messages b) := by
    have eq : canonSet ms = (messages b).filter fun z => decide (z ∈ ms) :=
      IR.canonSet_eq_of (List.Pairwise.filter _ (IR.inc_canonSet _)) (by
        intro z
        simp only [List.mem_filter,decide_eq_true_eq]
        exact ⟨And.right,fun m => ⟨h z m,m⟩⟩)
    rw [eq]
    exact List.filter_sublist
  exact List.all_eq_true.mp (List.all_eq_true.mp (check_votes b) _
    (mem_sublistsBySize.mpr sub)) q hq

#print axioms permitted
end F0029.Cohort.Bosco
