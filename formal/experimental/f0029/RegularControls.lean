import RegularSafety
import ModelResolveControls

namespace F0029.Cohort.Regular
open Machine Machine.Controls Pipeline TypedTLA Phase
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

-- Replace the read domain x[left(p)] with {0}, preserving update and
-- control flow. Use the index span for the element of the new set.
def zeroReads := change simple_regular "b" fun f =>
  match f.body with
  | .mk ss (.mk (.any [.mk pat (.in_ (.mk (.index _ (.mk _ i)) d)) p] b) e) t =>
    let set := Surface.Expr.mk (.set [.mk (.int 0) i]) d
    {f with body := .mk ss (.mk (.any [.mk pat (.in_ set) p] b) e) t}
  | _ => f

def broken : Checked zeroReads "eight" :=
  (produce zeroReads "eight").get (by decide +kernel)

-- Run processes in order. Each writes twice and reads once.
def serial (t i : Nat) : Phase :=
  match t - 3*i with
  | 0 => a1
  | 1 => a2
  | 2 => read
  | _ => done0

def trace := (List.range 25).reverse.map (fun t => enc (serial t))

#guard replayInv broken.model trace 1 && replayInv broken.model trace 3 &&
  !replayInv broken.model trace 0 && !replayInv broken.model trace 2 &&
  !replayErr broken.model trace && broken.clean trace && !isTraceB regular.model trace

theorem zero_fails :
    Prepared broken ["N"] ["n_assump"] ["p_correct","type_ok","inv"] 1 true ∧
    trace.length = 25 ∧ broken.Violation trace 0 ∧ broken.Violation trace 2 := by
  have clean : broken.clean trace = true := by decide +kernel
  exact ⟨prepare _ (by decide +kernel), by decide +kernel,
    broken.violation (by decide +kernel) clean, broken.violation (by decide +kernel) clean⟩

-- In the original, an overlapping write at 7 permits both answers at 0.
-- After the last read the terminating branch prevents a deadlock.
def overlap (i : Nat) := if i = 0 then read else if i = 7 then a2 else a1

theorem both_answers :
    regular.source.follows (enc overlap) (enc (put overlap 0 done0)) ∧
    regular.source.follows (enc overlap) (enc (put overlap 0 done1)) := by
  simp only [Source.follows,next_eq]
  decide +kernel

theorem terminating :
    regular.source.successors (enc (fun _ => done1)) = ([enc (fun _ => done1)],false) := by
  rw [next_eq]
  decide +kernel

#print axioms zero_fails
#print axioms both_answers
#print axioms terminating
end F0029.Cohort.Regular
