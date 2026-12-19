import CohortLarge
import MapWitness
import SourceBool
import Pipeline.SymEval

/- In every reachable state the register and answer of a process are
determined by its phase. Only Done has two possible answers. The symbolic
equations below use the real resolved source at all eight positions. -/
namespace F0029.Cohort.Regular
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

inductive Phase where
  | a1 | a2 | read | done0 | done1
  deriving DecidableEq, Repr

open Phase
abbrev Config := Nat → Phase
def ps := List.range 8
def key (i : Nat) := Val.int i
def idx : Val → Nat
  | .int i => i.toNat
  | _ => 0
def keys := ps.map key
def reg : Phase → List Val
  | .a1 => [.int 0]
  | .a2 => [.int 0,.int 1]
  | _ => [.int 1]
def answer : Phase → Val
  | .done1 => .int 1
  | _ => .int 0
def pc : Phase → Val
  | .a1 => .inl (.bool false)
  | .a2 => .inr (.inl (.bool false))
  | .read => .inr (.inr (.inl (.bool false)))
  | _ => .inr (.inr (.inr (.bool false)))

def field (f : Nat → Val) : Val := .map (ps.map fun i => (key i,f i))
def x (s : Config) (i : Nat) := Val.set (reg (s i))
def y (s : Config) (i : Nat) := answer (s i)
def pos (s : Config) (i : Nat) := pc (s i)
def state (xs ys pcs : Nat → Val) :=
  Val.pair (field xs) (.pair (field ys) (field pcs))
def enc (s : Config) := state (x s) (y s) (pos s)

-- At least one process has not finished with zero.
def Good (s : Config) := ∃ i ∈ ps, s i ≠ done0

theorem initial :
    regular.source.initial = ([enc (fun _ => a1)],false) := by kernel_rfl

def held (b : Bool) := EvalRes.ok (.bool b)
def check (s : Config) (test : Phase → EvalRes) : EvalRes :=
  every (fun k => test (s (idx k))) keys
def done (q : Phase) := decide (pc q = pc done0)
def one (q : Phase) := decide (answer q = .int 1)

def generated (q : Phase) :=
  andR (held true)
    (every (fun v => held (decide (v ∈ [Val.int 0,.int 1]))) (sortVals (reg q)))
def validY (q : Phase) := andR (held true)
  (held (decide (answer q ∈ [Val.int 0,.int 1])))
def nonempty (q : Phase) := notR (held (decide
  (Val.int ((canonSet (reg q)).length : Int) = .int 0)))

def written (q : Phase) :=
  impR (held (decide (pc q ∈ [pc read,pc done0])))
    (held (decide (Val.set (reg q) = .set [.int 1])))

def allDone (s : Config) := check s (fun q => held (done q))
def answered (s : Config) := notR (check s (fun q => notR (held (one q))))
def outstanding (s : Config) := notR (check s (fun q => notR (notR (held (done q)))))

def checks (s : Config) :=
  [andR (check s generated) (andR (check s validY) (held true)),
   impR (allDone s) (answered s),
   check s nonempty,
   andR (andR (check s nonempty) (check s written)) (orR (outstanding s) (answered s))]

-- Generated bounds, p_correct, type_ok and inv in the selected order.
theorem checks_eq (s : Config) : regular.source.observations (enc s) = checks s := by kernel_rfl

def put {α : Type} (f : Nat → α) (i : Nat) (a : α) (j : Nat) :=
  if i = j then a else f j

def left (i : Nat) := (i+7) % 8

def writeStep (s : Config) (i : Nat) (q : Phase) :=
  state (put (x s) i (.set (reg q))) (y s) (put (pos s) i (pc q))

def readStep (s : Config) (i : Nat) (v : Val) :=
  state (x s) (put (y s) i v) (put (pos s) i (pc done0))

def action (s : Config) (i : Nat) : Outcomes :=
  together (reqR (held (decide (pos s i = pc a1))) ([writeStep s i a2],false))
    (together (reqR (held (decide (pos s i = pc a2))) ([writeStep s i read],false))
      (reqR (held (decide (pos s i = pc read)))
        (collect (fun v => ([readStep s i v],false)) (sortVals (reg (s (left i)))))))

def next (s : Config) : Outcomes :=
  together (collect (fun k => action s (idx k)) keys) (reqR (allDone s) ([enc s],false))

-- Exact ordered outcomes, including both alternatives for a concurrent
-- read and the terminating self-loop.
theorem next_eq (s : Config) :
    regular.source.successors (enc s) = next s := by kernel_rfl

theorem every_eq (f : Val → Bool) (ks : List Val) :
    every (fun v => held (f v)) ks = held (ks.all f) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.all_cons,every,held] at *
    cases f k
    · rfl
    · exact ih

theorem check_eq (s : Config) (f : Phase → Bool) (a : Phase → EvalRes)
    (h : ∀ q, a q = held (f q)) : check s a = held (ps.all fun i => f (s i)) := by
  have eq : a = fun q => held (f q) := funext h
  rw [eq,check,every_eq,keys,List.all_map]
  rfl

def finished (s : Config) := ps.all (fun i => done (s i))
def wins (s : Config) := !(ps.all (fun i => !(one (s i))))

theorem allDone_eq (s : Config) : allDone s = held (finished s) :=
  check_eq s done _ (fun _ => rfl)

theorem outstanding_eq (s : Config) : outstanding s = held (!finished s) := by
  unfold outstanding
  rw [check_eq s done _ (by intro q; cases q <;> rfl)]
  rfl

theorem answered_eq (s : Config) : answered s = held (wins s) := by
  unfold answered
  rw [check_eq s (fun q => !one q) _ (by intro q; cases q <;> rfl)]
  rfl

theorem winner {s : Config} (h : Good s) (hf : finished s = true) : wins s = true := by
  obtain ⟨i,hi,hn⟩ := h
  have hd := List.all_eq_true.mp hf i hi
  rw [wins,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro bad
  have lose := List.all_eq_true.mp bad i hi
  cases hs : s i <;> rw [hs] at hd lose hn <;> contradiction

theorem observed {s : Config} (h : Good s) :
    regular.source.observations (enc s) = [held true,held true,held true,held true] := by
  have all (test : Phase → EvalRes) (ht : ∀ q, test q = held true) :
      check s test = held true := check_eq s (fun _ => true) test ht
  rw [checks_eq,checks,all generated (by intro q; cases q <;> rfl),
    all validY (by intro q; cases q <;> rfl),all nonempty (by intro q; cases q <;> rfl),
    all written (by intro q; cases q <;> rfl),allDone_eq,outstanding_eq,answered_eq]
  cases hf : finished s
  · rfl
  · rw [winner h hf]; rfl

theorem write_eq (s : Config) (i : Nat) (q : Phase)
    (h : answer q = answer (s i)) :
    writeStep s i q = enc (put s i q) := by
  unfold writeStep enc
  congr 1 <;> funext j <;> by_cases e : i = j
  all_goals
    first
    | subst j; simp [x,y,pos,put,h]
    | simp [x,y,pos,put,e]

def stop (b : Bool) := if b then done1 else done0

theorem read_eq (s : Config) (i : Nat) (b : Bool) (hi : s i = read) :
    readStep s i (.int (if b then 1 else 0)) = enc (put s i (stop b)) := by
  unfold readStep enc
  congr 1 <;> funext j <;> by_cases e : i = j
  all_goals
    first
    | subst j; simp only [x,y,pos,put,ite_true,hi]; cases b <;> rfl
    | simp [x,y,pos,put,e]

def Valid (v : Val) := ∃ s, Good s ∧ v = enc s

theorem written_good {s : Config} {i : Nat} (hi : i ∈ ps) (q : Phase)
    (hne : q ≠ done0) (hy : answer q = answer (s i)) : Valid (writeStep s i q) :=
  ⟨put s i q,⟨i,hi,by simpa [put] using hne⟩,write_eq _ _ _ hy⟩

theorem read_one {s : Config} {i : Nat} (hi : i ∈ ps) (hr : s i = read) :
    Valid (readStep s i (.int 1)) :=
  ⟨put s i done1,⟨i,hi,by simp [put]⟩,read_eq _ _ true hr⟩

-- A zero can only come from an unfinished neighbor. It is a different
-- process, so completing this read leaves the neighbor as a witness.
theorem read_zero {s : Config} {i : Nat} (hi : i ∈ ps) (hr : s i = read)
    (hz : s (left i) ≠ done0) : Valid (readStep s i (.int 0)) := by
  have geometry : ∀ j ∈ ps, left j ∈ ps ∧ j ≠ left j := by decide +kernel
  obtain ⟨mem,ne⟩ := geometry i hi
  exact ⟨put s i done0,⟨left i,mem,by simpa [put,ne] using hz⟩,read_eq _ _ false hr⟩

def Closed (r : Outcomes) : Prop := r.2 = false ∧ ∀ v ∈ r.1, Valid v

theorem local_action (s : Config) {i : Nat} (hi : i ∈ ps) :
    Closed (action s i) ∧ ((action s i).1 = [] ↔ done (s i) = true) := by
  cases h : s i with
  | a1 =>
    have ha : action s i = ([writeStep s i a2],false) := by
      unfold action pos
      rw [h]
      rfl
    rw [ha]
    exact ⟨⟨rfl,fun v hv => (List.mem_singleton.mp hv).symm ▸
      written_good hi a2 (by decide) (by rw [h]; rfl)⟩,by simp [done,pc]⟩
  | a2 =>
    have ha : action s i = ([writeStep s i read],false) := by
      unfold action pos
      rw [h]
      rfl
    rw [ha]
    exact ⟨⟨rfl,fun v hv => (List.mem_singleton.mp hv).symm ▸
      written_good hi read (by decide) (by rw [h]; rfl)⟩,by simp [done,pc]⟩
  | done0 | done1 =>
    have ha : action s i = ([],false) := by unfold action pos; rw [h]; rfl
    rw [ha]
    exact ⟨⟨rfl,by simp⟩,by decide⟩
  | read =>
    have ho := read_one hi h
    have ha : action s i = ((reg (s (left i))).map (readStep s i),false) := by
      unfold action pos
      rw [h]
      cases s (left i) <;> rfl
    rw [ha]
    refine ⟨⟨rfl,?_⟩,?_⟩
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      have allowed : w = .int 1 ∨ (w = .int 0 ∧ s (left i) ≠ done0) := by
        cases hl : s (left i) <;> rw [hl] at hw <;> simp [reg] at hw ⊢
        · exact .inr hw
        · exact hw.symm
        · exact .inl hw
        · exact hw
        · exact .inl hw
      rcases allowed with rfl | ⟨rfl,hz⟩
      · exact ho
      · exact read_zero hi h hz
    · cases s (left i) <;> simp [reg,done,pc]

theorem closed_together {a b : Outcomes} (ha : Closed a) (hb : Closed b) :
    Closed (together a b) := by
  refine ⟨by simp [together,ha.1,hb.1], fun v hv => ?_⟩
  exact (List.mem_append.mp hv).elim (ha.2 v) (hb.2 v)

theorem closed_collect {f : Val → Outcomes} (ks : List Val)
    (h : ∀ k ∈ ks, Closed (f k)) : Closed (collect f ks) := by
  induction ks with
  | nil => exact ⟨rfl,by simp [collect]⟩
  | cons k ks ih =>
    exact closed_together (h k List.mem_cons_self)
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem local_step {s : Config} (h : Good s) :
    Closed (next s) ∧ (next s).1 ≠ [] := by
  have actions : Closed (collect (fun k => action s (idx k)) keys) := by
    refine closed_collect _ (fun k hk => ?_)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact (local_action s hi).1
  rw [next,allDone_eq]
  cases hf : finished s
  · refine ⟨closed_together actions ⟨rfl,by simp [held,reqR]⟩,?_⟩
    intro no
    have empty := (List.append_eq_nil_iff.mp no).1
    have hd : finished s = true := by
      apply List.all_eq_true.mpr
      intro i hi
      apply (local_action s hi).2.mp
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      have mem := collect_member (f := fun k => action s (idx k))
        (show key i ∈ keys from List.mem_map.mpr ⟨i,hi,rfl⟩) (y := v) hv
      rw [empty] at mem
      contradiction
    rw [hf] at hd
    contradiction
  · refine ⟨closed_together actions ⟨rfl,?_⟩,by simp [together,held,reqR]⟩
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨s,h,rfl⟩

theorem start_valid : Valid (enc (fun _ => a1)) :=
  ⟨_,⟨0,by decide,by decide⟩,rfl⟩

theorem reachable {v : Val} (h : Reachable regular.source.starts regular.source.follows v) :
    Valid v := by
  induction h with
  | init hi =>
    rw [Source.starts,initial,List.mem_singleton] at hi
    exact hi.symm ▸ start_valid
  | step _ move ih =>
    rcases move with move | rfl
    · obtain ⟨s,hg,rfl⟩ := ih
      rw [Source.follows,next_eq] at move
      exact (local_step hg).1.2 _ move
    · exact ih

theorem source_safe : regular.source.safe := by
  have ha : regular.source.assumptions = [held true] := by decide +kernel
  refine ⟨by simp [ha,held],by rw [initial],⟨enc (fun _ => a1),by simp [Source.starts,initial]⟩,?_⟩
  intro v reach
  obtain ⟨s,hg,rfl⟩ := reachable reach
  obtain ⟨closed,progress⟩ := local_step hg
  rw [next_eq,observed hg]
  exact ⟨closed.1,by simp [held],fun _ => progress⟩

theorem regular_safe :
    Prepared regular ["N"] ["n_assump"] ["p_correct","type_ok","inv"] 1 true ∧
    Safe regular.model ∧ regular.source.safe :=
  ⟨regular_prepared,regular.safe_iff.mpr source_safe,source_safe⟩

#print axioms checks_eq
#print axioms next_eq
#print axioms reachable
#print axioms regular_safe
end F0029.Cohort.Regular
