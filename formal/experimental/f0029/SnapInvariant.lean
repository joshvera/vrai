import SnapStep
import AllResults

namespace F0029.Stores.Snapshot
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

structure Inv (s : World) : Prop where
  domain : ∀ t ∈ s.tx, t ∈ ids
  tracked : ∀ t ∈ s.tx, ∀ k ∈ keys, s.store k ≠ s.snap t k → k ∉ s.written t → k ∈ s.missed t
  clean : ∀ t ∈ ids, t ∉ s.tx → s.snap t = empty ∧ s.written t = [] ∧ s.missed t = []

theorem inv_start : Inv start := by
  constructor <;> simp [start]

variable {s : World} {t : Val}

theorem mem_remaining {u : Val} : u ∈ remaining s t ↔ u ∈ s.tx ∧ u ≠ t := by
  simp [remaining,mem_canonSet]

theorem Inv.beginTx (h : Inv s) (ht : t ∈ ids) : Inv (beginTx s t) := by
  constructor
  · intro u hu
    simp only [Snapshot.beginTx,mem_canonSet,List.mem_append,List.mem_singleton] at hu
    exact hu.elim (h.domain u) (fun e => e.symm ▸ ht)
  · intro u hu k hk ne nw
    simp only [Snapshot.beginTx,mem_canonSet,List.mem_append,List.mem_singleton] at hu
    by_cases e : t = u
    · simp [Snapshot.beginTx,put,e] at ne
    · exact h.tracked u (hu.resolve_right (Ne.symm e)) k hk
        (by simpa [Snapshot.beginTx,put,e] using ne) nw
  · intro u hu off
    simp [Snapshot.beginTx,mem_canonSet] at off
    simpa [Snapshot.beginTx,put,Ne.symm off.2] using h.clean u hu off.1

theorem Inv.write (h : Inv s) (ht : t ∈ s.tx) (k v : Val) : Inv (write s t k v) := by
  refine ⟨h.domain,?_,?_⟩
  · intro u hu j hj ne nw
    by_cases e : t = u
    · subst u
      simp [Snapshot.write,put,mem_canonSet] at nw
      apply h.tracked t hu j hj _ nw.1
      simpa [Snapshot.write,put,Ne.symm nw.2] using ne
    · simp only [Snapshot.write,put,ite_eq_right e] at ne nw
      exact h.tracked u hu j hj ne nw
  · intro u hu off
    have e : t ≠ u := by rintro rfl; exact off ht
    simpa [Snapshot.write,put,e] using h.clean u hu off

theorem Inv.rollback (h : Inv s) (t : Val) : Inv (rollback s t) := by
  refine ⟨fun u hu => h.domain u (mem_remaining.mp hu).1,?_,?_⟩
  · intro u hu
    obtain ⟨on,ne⟩ := mem_remaining.mp hu
    simpa [Snapshot.rollback,put,Ne.symm ne] using h.tracked u on
  · intro u hu off
    by_cases e : t = u
    · simp [Snapshot.rollback,put,e]
    · have gone : u ∉ s.tx := fun on => off (mem_remaining.mpr ⟨on,Ne.symm e⟩)
      simpa [Snapshot.rollback,put,e] using h.clean u hu gone

-- Even an unconditional merge preserves lifecycle. The actual guard
-- can only suppress this outcome, and is proved total separately.
theorem Inv.commit (h : Inv s) (t : Val) : Inv (commit s t) := by
  have prev := h.rollback t
  refine ⟨prev.domain,?_,?_⟩
  · intro u hu k hk ne nw
    change u ∈ remaining s t at hu
    change k ∈ notify s t u
    rw [notify,ite_eq_left hu,mem_canonSet,List.mem_append]
    by_cases wk : k ∈ s.written t
    · exact Or.inr wk
    · left
      have old := prev.tracked u hu k hk (by simpa [Snapshot.commit,Snapshot.rollback,merge,wk] using ne) nw
      simpa [Snapshot.rollback,put,Ne.symm (mem_remaining.mp hu).2] using old
  · intro u hu off
    obtain ⟨a,b,_⟩ := prev.clean u hu off
    exact ⟨a,b,ite_eq_right off⟩

theorem tab_ok {ks : List Val} {f : Val → EvalRes} {g : Table}
    (h : ∀ k, f k = .ok (g k)) :
    rows f ks = some (ks.map fun k => (k,g k)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [rows,h,ih]; rfl

theorem applyCommit_eq (s : World) (t : Val) : applyCommit s t = ([enc (commit s t)],false) := by
  have hm : merged s t = .ok (tab keys (merge s t)) := by
    unfold merged tabR
    rw [tab_ok (g := merge s t)]
    · kernel_rfl
    · intro k
      by_cases e : k ∈ s.written t <;> simp [iteR,e,merge]
  have hn : notified s t = .ok (tab ids fun u => .set (notify s t u)) := by
    unfold notified tabR
    rw [tab_ok (g := fun u => .set (notify s t u))]
    · kernel_rfl
    · intro u
      by_cases e : u ∈ remaining s t <;> simp [iteR,e,notify]
  rw [applyCommit,hm,hn]
  rfl

def Valid (v : Val) := ∃ s, Inv s ∧ v = enc s
theorem give_ok (h : Inv s) : AllResults Valid ([enc s],false) :=
  AllResults.give ⟨s,h,rfl⟩

theorem actions_ok (h : Inv s) (ht : t ∈ s.tx) : AllResults Valid (actions s t) := by
  unfold actions
  refine .both (.over fun k _ => .over fun v _ => .guard fun _ => give_ok (h.write ht k (.inr v)))
    (.both (.over fun k _ => .over fun v _ => ?_)
    (.both (.over fun k _ => .guard fun _ => give_ok (h.write ht k missing))
    (.both (give_ok (h.rollback t)) ?_)))
  · simp only [same,notR,andR]
    cases decide (s.snap t k = missing) <;> exact .guard (fun _ => give_ok (h.write ht k (.inr v)))
  · rw [applyCommit_eq]
    exact .guard fun _ => give_ok (h.commit t)

theorem closure (h : Inv s) : AllResults Valid (transactions.source.successors (enc s)) := by
  rw [next_eq]
  refine .both (.over fun u hu => .guard fun _ => give_ok (h.beginTx hu)) (.over ?_)
  intro u hu
  have on := mem_sortVals.mp hu
  rw [active_eq s (h.domain u on)]
  exact actions_ok h on

theorem progress (h : Inv s) : (transactions.source.successors (enc s)).1 ≠ [] := by
  rw [next_eq]
  suffices ∃ v, v ∈ (collect (openOne s) ids).1 ++ (collect (active s) (sortVals s.tx)).1 by
    obtain ⟨v,hv⟩ := this
    exact List.ne_nil_of_mem hv
  by_cases e : s.tx = []
  · refine ⟨enc (beginTx s (.atom 0)),List.mem_append_left _ ?_⟩
    apply collect_member (x := .atom 0) (by decide)
    simp [openOne,e,notR,reqR]
  · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ e
    refine ⟨enc (rollback s u),List.mem_append_right _ ?_⟩
    apply collect_member (mem_sortVals.mpr hu)
    rw [active_eq s (h.domain u hu)]
    simp [actions,together]

#print axioms active_eq
#print axioms closure
#print axioms progress
end F0029.Stores.Snapshot
