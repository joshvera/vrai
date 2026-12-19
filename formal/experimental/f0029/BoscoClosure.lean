import BoscoPolicy

namespace F0029.Cohort.Bosco
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

variable {b : Votes} {s : World} {p : Val}

theorem possible_union {xs ys} (hx : possible b xs) (hy : possible b ys) :
    possible b (xs ++ ys) := by
  intro m h
  exact (List.mem_append.mp h).elim (hx _) (hy _)

theorem possible_canon {ms} (h : possible b ms) : possible b (canonSet ms) :=
  fun m hm => h m (mem_canonSet.mp hm)

theorem possible_new (h : Inv b s) {ms} (hm : Val.set ms ∈ deliveries s p) :
    possible b ms := by
  obtain ⟨vs,e,sub⟩ := mem_powersetVals.mp (mem_sortVals.mp hm)
  cases e
  intro m mem
  have hh := (List.mem_filter.mp (mem_canonSet.mp (mem_canonSet.mp (sub.subset mem)))).1
  rcases List.mem_append.mp (mem_canonSet.mp hh) with hsent | hf
  · exact h.sent m hsent
  · exact mem_canonSet.mpr (List.mem_append_right _ hf)

theorem Inv.receive (h : Inv b s) (hp : p ∈ procs) {ms}
    (hm : Val.set ms ∈ deliveries s p) : Inv b (received s p ms) := by
  refine ⟨h.phases,h.sent,?_⟩
  intro v hv
  by_cases e : p = v
  · subst v
    simp only [received,put,ite_true]
    exact possible_canon (possible_union (h.seen p hp) (possible_new h hm))
  · simpa [received,put,e] using h.seen v hv

theorem Inv.move (h : Inv b s) {p : Val} {q}
    (hq : atProc b p q = true) : Inv b (go s p q) := by
  refine ⟨?_,h.sent,h.seen⟩
  intro v hv
  by_cases e : p = v
  · subst v; simpa [go,put] using hq
  · simpa [go,put,e] using h.phases v hv

theorem Inv.send (h : Inv b s) (hp : p ∈ procs) (v : Bool)
    (hv : v = vote b p) : Inv b (send s p v) := by
  have moved := h.move (p := p) (q := if v then tag 3 else tag 2) (by
    cases v <;> simp [atProc,permits,tag,rights] <;> decide)
  refine ⟨moved.phases,possible_canon (possible_union h.sent ?_),h.seen⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  rw [hv]
  exact mem_canonSet.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩))

def Closed (b : Votes) (r : Outcomes) :=
  r.2 = false ∧ ∀ v ∈ r.1, ∃ s, Inv b s ∧ v = enc s

theorem ret_ok (h : Inv b s) : Closed b ([enc s],false) :=
  ⟨rfl,fun _ hv => ⟨s,h,List.mem_singleton.mp hv⟩⟩

theorem pair_ok {a c} (ha : Closed b a) (hc : Closed b c) : Closed b (together a c) :=
  ⟨by simp [together,ha.1,hc.1],fun v hv => (List.mem_append.mp hv).elim (ha.2 v) (hc.2 v)⟩

theorem guard_ok {ok : Bool} {e : EvalRes} {r : Outcomes} (g : fires e ok = true)
    (h : ok = true → Closed b r) : Closed b (reqR e r) := by
  unfold fires at g
  split at g
  · exact ⟨rfl,by simp [reqR]⟩
  · exact h g
  · contradiction

theorem move_ok (h : Inv b s) (p : Val) {q : Val} (hphase : q ∈ phases ∧ q ≠ tag 0 ∧ q ≠ tag 1)
    (good : permits b q = true) : Closed b ([enc (go s p q)],false) := by
  obtain ⟨mem,h0,h1⟩ := hphase
  exact ret_ok (h.move (by simp [atProc,mem,h0,h1,good]))

theorem dispatch_ok (h : Inv b s) (hp : p ∈ procs)
    (ok : allows b (s.pc p) (s.inbox p) = true) : Closed b (dispatch s p) := by
  have phase := h.phases p hp
  simp only [atProc,Bool.and_eq_true] at phase
  simp only [allows,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨a,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩ := ok
  refine pair_ok (guard_ok a fun eq => ret_ok (h.send hp false ?_)) <|
    pair_ok (guard_ok c fun eq => ret_ok (h.send hp true ?_)) <|
    pair_ok (guard_ok d (move_ok h p (by decide))) <|
    pair_ok (guard_ok e (move_ok h p (by decide))) <|
    pair_ok (guard_ok f fun f' => guard_ok f' (move_ok h p (by decide))) <|
    pair_ok (guard_ok g fun g' => guard_ok g' (move_ok h p (by decide))) <|
    pair_ok (guard_ok i fun i' => guard_ok i' ?_) (ret_ok h)
  · symm; simpa [of_decide_eq_true eq] using phase.1.2
  · symm; simpa [of_decide_eq_true eq] using phase.2
  · intro good
    simp only [fallback,fallback_eq s hp,decide_eq_true_eq]
    exact move_ok h p (by split <;> decide) good

theorem delivered (h : Inv b s) (hp : p ∈ procs) {v} (hv : v ∈ deliveries s p) :
    Closed b (deliver s p v) := by
  obtain ⟨ms,rfl,_⟩ := mem_powersetVals.mp (mem_sortVals.mp hv)
  rw [deliver_eq s hp]
  have hq : s.pc p ∈ phases := by
    have h' := h.phases p hp
    simp only [atProc, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1.1.1
  apply dispatch_ok (h.receive hp hv) hp
  simp only [received,put,ite_true]
  exact permitted (possible_union (h.seen p hp) (possible_new h hv)) hq

theorem all_ok {f : Val → Outcomes} {xs}
    (h : ∀ i ∈ xs, Closed b (f i)) : Closed b (collect f xs) := by
  induction xs with
  | nil => exact ⟨rfl,by simp [collect]⟩
  | cons i xs ih =>
    exact pair_ok (h i List.mem_cons_self) (ih fun v hv => h v (List.mem_cons_of_mem i hv))

theorem closure (h : Inv b s) : Closed b (byzantine.source.successors (enc s)) := by
  rw [next_eq]
  exact all_ok fun _ hp => all_ok fun _ hv => delivered h hp hv

-- Empty delivery and the final unchanged-state alternative always
-- supply a successor, even when no guarded branch can fire.
theorem progress (s : World) : (byzantine.source.successors (enc s)).1 ≠ [] := by
  let p := Val.int 1
  have hp : p ∈ procs := by decide
  have hem : Val.set [] ∈ deliveries s p :=
    mem_sortVals.mpr (mem_powersetVals.mpr ⟨[],rfl,List.nil_sublist _⟩)
  have mem : enc (received s p []) ∈ (byzantine.source.successors (enc s)).1 := by
    rw [next_eq]
    apply collect_member hp
    apply collect_member hem
    rw [deliver_eq s hp]
    simp [dispatch,together]
  intro empty
  rw [empty] at mem
  contradiction

#print axioms closure
#print axioms progress
end F0029.Cohort.Bosco
