import Cert.Closure
import Cert.Spock
import SpockIR.Constraint
import TypedTLA.Inductive

/-! Experimental #273. The Cert safety component for admitted SpockIR transitions.
The graph alone says nothing about raw expansion errors or invariant truth. -/

namespace Certificate273
open SpockIR

def Init (c : Ctx) (x : Val) : Prop :=
  ∃ xs, c.initStates = .ok xs ∧ x ∈ xs ∧ c.stateIn x = .ok true

def Next (c : Ctx) (x y : Val) : Prop :=
  ∃ ys, c.successors x = .ok ys ∧ y ∈ ys ∧ c.inModel x y = .ok true

/-- Leslie's safety checker enumerates only admitted IR edges. Its total lists
cannot report errors, so the raw checks run before calling safeOK. -/
def oracle (c : Ctx) : LeslieSim.LiveOracle Val Unit Unit Empty Empty where
  concrete := { init := Init c, next := Next c }
  abstract := { init := fun _ => True, next := fun _ _ => True }
  obs_c := fun _ => ()
  obs_a := id
  A := Empty.elim
  inits := (SpockCert.orElse c.initStates []).filter c.stateOk
  inits_complete := by
    rintro x ⟨xs, he, hm, hi⟩
    rw [he]
    exact List.mem_filter.mpr ⟨hm, holds_iff.mpr hi⟩
  succ := fun x => (SpockCert.orElse (c.successors x) []).filter fun y => holds (c.inModel x y)
  succ_complete := by
    rintro x y ⟨ys, he, hm, hi⟩
    rw [he]
    exact List.mem_filter.mpr ⟨hm, holds_iff.mpr hi⟩
  initB := fun _ => true
  initB_sound := fun _ _ => True.intro
  nextB := fun _ _ => true
  nextB_sound := fun _ _ _ => True.intro
  idx := []
  idx_complete := fun i => nomatch i
  AB := Empty.elim
  AB_sound := fun i => nomatch i
  enB := Empty.elim
  enB_complete := fun i => nomatch i
  H := Empty.elim
  sf := Empty.elim
  HB := Empty.elim
  HB_complete := fun i => nomatch i
  HenB := Empty.elim
  HenB_sound := fun i => nomatch i

/-- Resolve a proposed target using structural equality from Cert.Spock.
A miss returns states.length. Cert checks both the bound and the full value. -/
def locate (states : List Val) (y : Val) : Nat :=
  states.findIdx fun x => decide (x = y)

def graph (c : Ctx) (states : List Val) : LeslieSim.LCert Val Unit Empty Empty :=
  let st := fun n => states.getD n default
  { size := states.length
    st := st
    rep := fun _ => ()
    ini := fun k => locate states ((oracle c).inits.getD k default)
    tgt := fun n k => locate states (((oracle c).succ (st n)).getD k default)
    seg := fun _ _ => [(), ()]
    wit := Empty.elim
    q := Empty.elim
    strong := Empty.elim
    depth := 0
    lv := Empty.elim }

def closure (c : Ctx) (states : List Val) : Bool :=
  (oracle c).safeOK (graph c states)

variable {c : Ctx} {states : List Val} {x : Val}

theorem node_eq {n : Nat} (hn : n < states.length) :
    (graph c states).st n = states[n] := by
  change states.getD n default = states[n]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

theorem node_mem {n : Nat} (hn : n < (graph c states).size)
    (he : (graph c states).st n = x) : x ∈ states := by
  rw [← he, node_eq (c := c) (states := states) hn]
  exact List.getElem_mem _

theorem initial_mem (hc : closure c states = true) (hi : Init c x) : x ∈ states := by
  unfold closure at hc
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem ((oracle c).inits_complete x hi)
  obtain ⟨hn, hs, -⟩ := LeslieSim.LiveOracle.safe_init hc hk
  exact node_mem hn (hs.trans he)

theorem successor_mem {y : Val} (hc : closure c states = true) (hm : x ∈ states)
    (hs : Next c x y) : y ∈ states := by
  unfold closure at hc
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hm
  have hx : (graph c states).st n = x := (node_eq (c := c) (states := states) hn).trans he
  rw [← hx] at hs
  obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem ((oracle c).succ_complete _ _ hs)
  obtain ⟨-, ht, htgt⟩ := LeslieSim.LiveOracle.safe_edge hc (n := n) hn hj
  exact node_mem ht (htgt.trans hjy)

/-- Extend a finite IR prefix by stuttering at its endpoint. Stuttering
is never used to discharge the separate raw deadlock check. -/
theorem reachable_run (hr : TypedTLA.Reachable (Init c) (Next c) x) :
    ∃ (e : LeslieSim.exec Val) (t : Nat), (oracle c).concrete.toSpec.safety_stutter e ∧
      e t = x := by
  induction hr with
  | @init s hi =>
    exact ⟨fun _ => s, 0, ⟨hi, LeslieSim.always_action_iff.mpr fun _ => Or.inr rfl⟩, rfl⟩
  | @step s y _ step ih =>
    obtain ⟨e, t, ⟨hi, ht⟩, he⟩ := ih
    let p : LeslieSim.exec Val := fun k => if k ≤ t then e k else y
    have onPrefix : ∀ k, k ≤ t → p k = e k := fun k h => ite_eq_left h
    have onTail : ∀ k, t < k → p k = y := fun k h => ite_eq_right (Nat.not_le.mpr h)
    refine ⟨p, t + 1, ⟨?_, LeslieSim.always_action_iff.mpr fun k => ?_⟩,
      onTail _ (Nat.lt_succ_self t)⟩
    · change Init c (p 0)
      rw [onPrefix 0 (Nat.zero_le t)]
      exact hi
    · rcases Nat.lt_trichotomy k t with h | rfl | h
      · rw [onPrefix k (Nat.le_of_lt h), onPrefix (k + 1) h]
        exact LeslieSim.always_action_iff.mp ht k
      · rw [onPrefix _ (Nat.le_refl _), he, onTail _ (Nat.lt_succ_self _)]
        exact step.imp_right Eq.symm
      · right
        rw [onTail k h, onTail (k + 1) (Nat.lt_succ_of_lt h)]

theorem closure_covers (hc : closure c states = true)
    (hr : TypedTLA.Reachable (Init c) (Next c) x) :
    x ∈ states := by
  obtain ⟨e, t, run, he⟩ := reachable_run hr
  unfold closure at hc
  obtain ⟨n, hn, hs⟩ := LeslieSim.LiveOracle.run_node hc run t
  exact node_mem hn (hs.trans he)

end Certificate273
