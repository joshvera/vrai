import BoscoClosure

namespace F0029.Cohort.Bosco
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000


def start (b : Votes) : World :=
  ⟨fun p => if vote b p then tag 1 else tag 0,fun _ => [],[]⟩
def allVotes : List Votes := [false,true].flatMap fun u =>
  [false,true].flatMap fun v => [false,true].map fun w => (u,v,w)

theorem initial :
    byzantine.source.initial = (allVotes.map (fun b => enc (start b)),false) := by decide +kernel

def truth := EvalRes.ok (.bool true)

def sender (v : Val) : EvalRes :=
  memR (fstR (.ok v)) (.ok (.set [.int 1,.int 2,.int 3,.int 4]))

def bounds (s : World) :=
  andR truth (andR (every (fun p => andR truth (every sender (sortVals (s.inbox p)))) procs)
    (every sender (sortVals s.sent)))

def absent (s : World) (k : Nat) :=
  every (fun p => notR (.ok (.bool (decide (s.pc p = tag k))))) procs

def excludes (s : World) (i j : Nat) := impR (notR (absent s i)) (absent s j)

-- Generated bounds followed by the two directions of each agreement
-- claim in raw request order.
theorem checks (s : World) :
    byzantine.source.observations (enc s) =
      [bounds s,excludes s 4 5,excludes s 5 4,excludes s 4 7,excludes s 5 6] := by kernel_rfl

theorem inv_start (b : Votes) : Inv b (start b) := by
  refine ⟨fun p _ => ?_,by simp [possible,start],fun p _ => by simp [possible,start]⟩
  simp only [start,atProc]
  by_cases hv : vote b p = true
  · simp [hv,permits,tag,rights]; decide
  · simp [Bool.eq_false_iff.mpr hv,permits,tag,rights]; decide

theorem every_ok {f : Val → EvalRes} {xs : List Val}
    (h : ∀ i ∈ xs, f i = truth) : every f xs = truth := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [every,h x List.mem_cons_self]
    exact ih fun v hv => h v (List.mem_cons_of_mem _ hv)

variable {b : Votes} {s : World}

theorem sender_ok {ms : Msgs} (h : possible b ms) : every sender (sortVals ms) = truth := by
  have ok : ∀ m ∈ messages b, sender m = truth := by
    obtain ⟨x,y,z⟩ := b
    cases x <;> cases y <;> cases z <;> decide +kernel
  exact every_ok fun m hm => ok m (h m (mem_sortVals.mp hm))

theorem bounds_ok (h : Inv b s) : bounds s = truth := by
  unfold bounds
  rw [sender_ok h.sent]
  have ok : every (fun p => andR truth (every sender (sortVals (s.inbox p)))) procs = truth := by
    apply every_ok
    intro p hp
    rw [sender_ok (h.seen p hp)]
    rfl
  rw [ok]
  rfl

theorem absent_bool (s : World) (k : Nat) : ∃ z, absent s k = .ok (.bool z) := by
  unfold absent
  induction procs with
  | nil => exact ⟨true,rfl⟩
  | cons p ps ih =>
    rw [every,notR]
    cases decide (s.pc p = tag k)
    · exact ih
    · exact ⟨false,rfl⟩

theorem absent_ok (h : Inv b s) {k} (no : permits b (tag k) = false) : absent s k = truth := by
  apply every_ok
  intro p hp
  have ok := h.phases p hp
  simp only [atProc,Bool.and_eq_true] at ok
  have ne : s.pc p ≠ tag k := by
    intro eq
    rw [eq,no] at ok
    exact Bool.false_ne_true ok.1.1.2
  rw [decide_eq_false ne]
  rfl

theorem excludes_ok (h : Inv b s) {i j}
    (no : permits b (tag i) = false ∨ permits b (tag j) = false) :
    excludes s i j = truth := by
  unfold excludes
  rcases no with hi | hj
  · rw [absent_ok h hi]
    rfl
  · obtain ⟨v,hv⟩ := absent_bool s i
    rw [absent_ok h hj,hv]
    cases v <;> rfl

theorem observed (h : Inv b s) :
    byzantine.source.observations (enc s) = [truth,truth,truth,truth,truth] := by
  rw [checks,bounds_ok h]
  simp only [List.cons.injEq,true_and,and_true]
  refine ⟨excludes_ok h ?_,excludes_ok h ?_,excludes_ok h ?_,excludes_ok h ?_⟩
  all_goals
    obtain ⟨x,y,z⟩ := b
    cases x <;> cases y <;> cases z <;> decide +kernel

theorem reachable {v : Val} (h : Reachable byzantine.source.starts byzantine.source.follows v) :
    ∃ b s, Inv b s ∧ v = enc s := by
  induction h with
  | init hi =>
    rw [Source.starts,initial] at hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    exact ⟨b,_,inv_start b,rfl⟩
  | step _ move ih =>
    rcases move with move | rfl
    · obtain ⟨b,s,inv,rfl⟩ := ih
      exact ⟨b,(closure inv).2 _ move⟩
    · exact ih

theorem source_safe : byzantine.source.safe := by
  have ha : byzantine.source.assumptions = [truth,truth,truth] := by decide +kernel
  refine ⟨by simp [ha,truth],by rw [initial],⟨enc (start (false,false,false)),?_⟩,?_⟩
  · rw [Source.starts,initial]
    exact List.mem_map.mpr ⟨(false,false,false),by decide,rfl⟩
  · intro v reach
    obtain ⟨b,s,h,rfl⟩ := reachable reach
    exact ⟨(closure h).1,by simp [observed h,truth],fun _ => progress s⟩

theorem bosco_safe :
    Prepared byzantine
      ["N","T","F","CORR","BYZ_MSGS","MORE_N_PLUS_3T_DIV_2","MORE_N_MINUS_T_DIV_2"]
      ["constants_are_natural","resilience","thresholds"]
      ["lemma3_0","lemma3_1","lemma4_0","lemma4_1"] 1 true ∧
    Safe byzantine.model ∧ byzantine.source.safe :=
  ⟨byzantine_prepared,byzantine.safe_iff.mpr source_safe,source_safe⟩

#print axioms checks
#print axioms observed
#print axioms reachable
#print axioms bosco_safe
end F0029.Cohort.Bosco
