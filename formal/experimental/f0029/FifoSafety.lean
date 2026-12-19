import Pipeline.SymEval
import FifoInput

namespace F0029.Cohort.Fifo
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def bit (z : Int) := decide (z = 0 ∨ z = 1)

def bits : Val → Bool
  | .pair _ (.pair (.int r) (.int a)) => bit r && bit a
  | _ => false

def legal : Val → Bool
  | .pair a (.pair b (.seq _)) => bits a && bits b
  | _ => false

theorem split_chan {v : Val} (h : bits v = true) : ∃ x r a, v = chan x r a := by
  unfold bits at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true,bit,decide_eq_true_eq] at h
  rcases h with ⟨rfl|rfl,rfl|rfl⟩
  · exact ⟨_,false,false,rfl⟩
  · exact ⟨_,false,true,rfl⟩
  · exact ⟨_,true,false,rfl⟩
  · exact ⟨_,true,true,rfl⟩

theorem shape {v : Val} (h : legal v = true) :
    ∃ x r a y s b q, v = state (chan x r a) (chan y s b) q := by
  unfold legal at h
  split at h <;> try contradiction
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨x,r,a,rfl⟩ := split_chan p
  obtain ⟨y,s,b,rfl⟩ := split_chan q
  exact ⟨x,r,a,y,s,b,_,rfl⟩

theorem bounds {v : Val} (h : legal v = true) :
    queue.source.test v ≠ none ∧ queue.source.holds v := by
  obtain ⟨x,r,a,y,s,b,q,rfl⟩ := shape h
  constructor
  · have ordered_one (b : Bool) : ordered [.ok (.bool b)] = some b := by cases b <;> rfl
    have test : queue.source.test (state (chan x r a) (chan y s b) q) =
        some (!decide ((3 : Int) < q.length)) := by rw [← ordered_one]; kernel_rfl
    rw [test]; simp
  · have obs : queue.source.base.observations (state (chan x r a) (chan y s b) q) =
        [.ok (.bool true)] := by cases r <;> cases a <;> cases s <;> cases b <;> kernel_rfl
    simp [FilteredSource.holds,obs]

def closed (r : Outcomes) := !r.2 && !r.1.isEmpty && r.1.all legal

theorem local_ok {v : Val} (h : legal v = true) :
    closed (queue.source.base.successors v) = true := by
  obtain ⟨x,r,a,y,s,b,q,rfl⟩ := shape h
  cases q <;> cases r <;> cases a <;> cases s <;> cases b <;> kernel_rfl

theorem init_ok : queue.source.base.initial.2 = false ∧
    queue.source.base.initial.1.length = 36 ∧
    queue.source.base.initial.1.all legal = true ∧
    queue.source.starts (state (chan (.atom 0) false false) (chan (.atom 0) false false) []) := by
  unfold FilteredSource.starts Source.starts
  decide +kernel

theorem invariant (v : Val) (h : Reachable queue.source.starts queue.source.follows v) :
    legal v = true := by
  induction h with
  | init hv => exact List.all_eq_true.mp init_ok.2.2.1 _ hv.1
  | step _ edge ih =>
    rcases edge with ⟨move,_⟩|rfl
    · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (local_ok ih)).2 _ move
    · exact ih

theorem safety : SafeC queue.model ∧ queue.source.safe := by
  suffices h : queue.source.safe from ⟨queue.safe_iff.mpr h,h⟩
  have valid {v} (h : legal v = true) : queue.source.valid v :=
    ⟨(bounds h).1,fun _ => (bounds h).2⟩
  refine ⟨⟨?_,init_ok.1,_,init_ok.2.2.2.1⟩,⟨_,init_ok.2.2.2⟩,
    fun v hv => valid (List.all_eq_true.mp init_ok.2.2.1 _ hv),?_⟩
  · have no : queue.source.base.assumptions = [] := by kernel_rfl
    simp [no]
  · intro v hv
    have inv := invariant v hv
    have h := local_ok inv
    simp only [closed,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
      List.all_eq_true] at h
    exact ⟨h.1.1,(bounds inv).2,fun _ => h.1.2,fun w hw => valid (h.2 w hw)⟩

#print axioms init_ok
#print axioms local_ok
#print axioms safety
end F0029.Cohort.Fifo
