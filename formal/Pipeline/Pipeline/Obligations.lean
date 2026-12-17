import Pipeline.Constrained
import Pipeline.Props

/-! Experimental temporal obligations. Keep the graph on full states. Only
fairness labels see the projection. A rule may be enabled outside Next. -/

namespace Pipeline.Obligations

open TypedTLA
open LeslieSim (LGraph)

structure Rule where
  action : Action
  strong : Bool
  view : Option Expr

inductive Reading where
  | constrained
  | engine
  deriving DecidableEq, Repr

variable (M : Model) (r : Reading)

def observe (v : Option Expr) (s : Val) : Option Val :=
  match v with
  | none => some s
  | some e => match M.ev (Model.env s) e with
    | .ok w => some w
    | _ => none

/-- Check the full enumeration separately. Even one failing alternative
prevents using the remaining successes to decide fairness. -/
def defined (a : Rule) (s : Val) : Bool :=
  let out := M.evA (Model.env s) a.action
  !out.2 && (observe M a.view s).isSome && out.1.all fun t =>
    (observe M a.view t).isSome && (M.inModel s t).isSome

def changes (a : Rule) (s t : Val) : Bool :=
  match observe M a.view s, observe M a.view t with
  | some u, some v => !eqBy Val.cmp u v
  | _, _ => false

def counts (a : Rule) (s : Val) : List Val :=
  (succs M a.action s).filter fun t =>
    changes M a s t && (r == .engine || M.inModel s t == some true)

def ruleOn (a : Rule) : FairOn Val :=
  ⟨a.strong, fun s t => M.Act a.action s t ∧
    (a.view = none ∨ ∃ u v, observe M a.view s = some u ∧ observe M a.view t = some v ∧ u ≠ v) ∧
    (r = .engine ∨ M.inModel s t = some true)⟩

theorem counts_iff (a : Rule) (s t : Val) :
    t ∈ counts M r a s ↔ NonStutterStep (ruleOn M r a).act s t := by
  have change : changes M a s t = true ↔
      ∃ u v, observe M a.view s = some u ∧ observe M a.view t = some v ∧ u ≠ v := by
    unfold changes
    cases observe M a.view s <;> cases observe M a.view t <;>
      simp [Bool.eq_false_iff, eqBy_iff Val.cmp_exact]
  simp only [counts, List.mem_filter, mem_succs, Bool.and_eq_true, change, Bool.or_eq_true,
    beq_iff_eq, NonStutterStep, ruleOn, and_assoc]
  refine ⟨fun ⟨ha, hv, hc⟩ => ⟨ha, Or.inr hv, hc, by
    rintro rfl
    obtain ⟨_, _, h, h', ne⟩ := hv
    exact ne (Option.some.inj (h.symm.trans h'))⟩, ?_⟩
  rintro ⟨ha, hv | hv, hc, ne⟩
  · exact ⟨ha, ⟨s, t, by rw [hv]; rfl, by rw [hv]; rfl, Ne.symm ne⟩, hc⟩
  · exact ⟨ha, hv, hc⟩

theorem enabled_iff (a : Rule) (s : Val) :
    (counts M r a s).isEmpty = false ↔ Enabled (ruleOn M r a).act s := by
  rw [List.isEmpty_eq_false_iff]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨t, (counts_iff M r a s t).mp ht⟩
  · rintro ⟨t, ht⟩
    exact List.ne_nil_of_mem ((counts_iff M r a s t).mpr ht)

/-- Cache each state's expansion once. Out-of-bounds reads keep the
function's original meaning, so caching needs no indexing assumption. -/
def tab {α : Type} (n : Nat) (f : Nat → α) : Nat → α :=
  let rows := (List.range n).map f |>.toArray
  fun i => if h : i < rows.size then rows[i] else f i

@[simp] theorem tab_eq {α : Type} (n : Nat) (f : Nat → α) (i : Nat) :
    tab n f i = f i := by
  unfold tab
  split <;> simp

structure Space where
  states : List Val
  ix : Val → Nat

variable (D : Space) (rules : List Rule)

def Space.val (d : Space) (n : Nat) := d.states.getD n default
def Space.edges (d : Space) (m : Model) (n : Nat) := succsC m (d.val n)

/-- Validate edges even when supplied with an external index. -/
def soundIndex : Bool :=
  (initsC M).all (fun s => memB s D.states) &&
  D.states.all fun s => (succsC M s).all fun t =>
    D.ix t < D.states.length && eqBy Val.cmp (D.val (D.ix t)) t

def graph : LGraph (Fin rules.length) :=
  let ns := D.states.length
  let edges := tab ns (D.edges M)
  let cs := tab ns fun i => (rules.map fun a => counts M r a (D.val i)).toArray
  { size := ns
    deg := fun n => (edges n).length
    tgt := fun n j => D.ix ((edges n).getD j default)
    q := fun _ => false
    flag := fun _ _ => false
    en := fun k n => !((cs n).getD k.val []).isEmpty
    hb := fun k n j => memB ((edges n).getD j default) ((cs n).getD k.val [])
    hs := fun _ _ => false }

def strength (k : Fin rules.length) := rules[k.val].strong

def good {κ : Type} (G : LGraph κ) (sf : κ → Bool) (ks : List κ) : Array Bool :=
  G.back (G.size + 1) (G.core sf ks (G.size + 1) (G.marks fun _ => true))

theorem good_iff {κ : Type} {G : LGraph κ} (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (hks : ∀ k, k ∈ ks) (i : Nat) :
    (good G sf ks).getD i false = true ↔ G.FairFrom sf i := by
  rw [good, LGraph.getD_back hG (LGraph.core_size _ _ (G.marks_size _)),
    LGraph.fairFrom_iff hG hks]
  constructor
  · exact fun h => ⟨_, LGraph.core_fairCore hG _ _, h⟩
  · rintro ⟨S, hS, m, hr, hm⟩
    exact ⟨m, hr, LGraph.core_greatest hG hS _ _ (G.marks_size _)
      (Nat.lt_succ_of_le (G.count_le _)) (fun n hn => by
        rw [LGraph.getD_marks]
        simp [(hS n hn).1]) m hm⟩


variable {M D}

theorem indexed (h : soundIndex M D = true) {s t : Val}
    (hs : s ∈ D.states) (ht : t ∈ succsC M s) :
    D.ix t < D.states.length ∧ D.val (D.ix t) = t := by
  simp only [soundIndex, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    eqBy_iff Val.cmp_exact] at h
  exact h.2 s hs t ht

theorem Space.mem {d : Space} {i : Nat} (hi : i < d.states.length) : d.val i ∈ d.states := by
  rw [Space.val, getD_getElem hi]
  exact List.getElem_mem hi

theorem cover (h : soundIndex M D = true) {s : Val} (hs : Reachable M.InitC M.NextC s) :
    s ∈ D.states := by
  induction hs with
  | init hi =>
    have hi' : _ ∈ initsC M := List.mem_filter.mpr ⟨hi.1, beq_iff_eq.mpr hi.2⟩
    simp only [soundIndex, Bool.and_eq_true, List.all_eq_true, memB_iff] at h
    exact h.1 _ hi'
  | step _ hn ih =>
    rcases hn with hn | rfl
    · obtain ⟨hlt, he⟩ := indexed h ih (List.mem_filter.mpr ⟨hn.1, beq_iff_eq.mpr hn.2⟩)
      rw [← he]
      exact Space.mem hlt
    · exact ih

theorem edge {i j : Nat} (hj : j < (D.edges M i).length) :
    (D.edges M i).getD j default ∈ succsC M (D.val i) := by
  rw [getD_getElem hj]
  exact List.getElem_mem hj

theorem closed (h : soundIndex M D = true) : (graph M r D rules).Closed := by
  intro i hi j hj
  simp only [graph, tab_eq] at hi hj ⊢
  exact (indexed h (Space.mem hi) (edge hj)).1

theorem en (i : Nat) (k : Fin rules.length) :
    (graph M r D rules).en k i = true ↔ Enabled (ruleOn M r rules[k.val]).act (D.val i) := by
  simp only [graph, tab_eq, getD_map_toArray k.isLt, Bool.not_eq_true', enabled_iff]

theorem step (h : soundIndex M D = true) {i l : Nat} {o : Option Nat}
    (hi : i < D.states.length) (ho : (graph M r D rules).Step i o l) :
    (M.NextC (D.val i) (D.val l) ∨ D.val l = D.val i) ∧
    ∀ k : Fin rules.length, (graph M r D rules).isH k i o = true →
      NonStutterStep (ruleOn M r rules[k.val]).act (D.val i) (D.val l) := by
  cases o with
  | none =>
    change l = i at ho
    subst l
    exact ⟨Or.inr rfl, fun _ hfalse => nomatch hfalse⟩
  | some j =>
    simp only [LGraph.Step, graph, tab_eq] at ho
    obtain ⟨hj, rfl⟩ := ho
    have ht := edge hj
    rw [(indexed h (Space.mem hi) ht).2]
    refine ⟨Or.inl (mem_succsC ht), fun k hk => ?_⟩
    simp only [LGraph.isH, graph, tab_eq, getD_map_toArray k.isLt, memB_iff, counts_iff] at hk
    exact hk

def Run (m : Model) (mode : Reading) (as : List Rule) :=
  Pipeline.FairBehavior m.InitC m.NextC (as.map (ruleOn m mode))

def Extends (m : Model) (mode : Reading) (as : List Rule) : Prop :=
  ∀ σ₀ : Behavior Val, m.InitC (σ₀ 0) → NextOrStutter m.NextC σ₀ → ∀ n,
    ∃ σ, (∀ k, k ≤ n → σ k = σ₀ k) ∧ Run m mode as σ

/-- Splice a fair tail onto the actual legal prefix. -/
theorem splice (h : soundIndex M D = true)
    {σ₀ : Behavior Val} (h0 : M.InitC (σ₀ 0)) (hn : NextOrStutter M.NextC σ₀)
    (n : Nat) {i : Nat} (hi : D.val i = σ₀ n)
    (hp : (graph M r D rules).FairFrom (strength rules) i) :
    ∃ σ, (∀ k, k ≤ n → σ k = σ₀ k) ∧ Run M r rules σ := by
  obtain ⟨P, hi', hPf⟩ := hp
  let σ : Behavior Val := fun k => if k ≤ n then σ₀ k else D.val (P.ν (k - n))
  have pre : ∀ k, k ≤ n → σ k = σ₀ k := fun k hk => by simp [σ, hk]
  have tail : ∀ t, σ (n + t) = D.val (P.ν t) := fun t => by
    by_cases ht : t = 0
    · subst ht
      rw [Nat.add_zero, pre _ (Nat.le_refl n), hi', hi]
    · simp [σ, show ¬ n + t ≤ n by omega]
  have hs := fun t => step r rules h (P.lt (closed r rules h) t) (P.step t)
  refine ⟨σ, pre, by rw [pre 0 (Nat.zero_le n)]; exact h0, fun k => ?_, fun a ha => ?_⟩
  · by_cases hk : k < n
    · rw [pre k (by omega), pre (k+1) (by omega)]
      exact hn k
    · obtain ⟨t, rfl⟩ : ∃ t, k = n + t := ⟨k - n, by omega⟩
      rw [Nat.add_assoc, tail, tail]
      exact (hs t).1
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    let k : Fin rules.length := ⟨j, hj⟩
    refine holds_of_fairT (n := n)
      (ena := fun t => (graph M r D rules).en k (P.ν t) = true)
      (took := fun t => (graph M r D rules).isH k (P.ν t) (P.ε t) = true)
      (fun t he => ?_) (fun t ht => ?_) (hPf k)
    · rw [tail] at he
      exact (en r rules (P.ν t) k).mpr he
    · rw [Nat.add_assoc, tail, tail]
      exact (hs t).2 k ht

theorem closure_sound (h : soundIndex M D = true)
    (hc : (graph M r D rules).mcB (strength rules) (List.finRange _) = true) :
    Extends M r rules := by
  intro σ₀ h0 hn n
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem (cover h (reachable_of_behavior h0 hn n))
  exact splice r rules h h0 hn n ((getD_getElem hi).trans e)
    (LGraph.mcB_sound (closed r rules h) (fun k => List.mem_finRange k) hc i hi)


/-- Completeness needs an exact index. No path can take a projected
edge merely because something else changed the view. -/
theorem fair_suffix (h : soundIndex M D = true) (ix : IndexOf D.states D.ix)
    {σ : Behavior Val} (hr : Run M r rules σ) (n : Nat) :
    (graph M r D rules).FairFrom (strength rules) (D.ix (σ n)) := by
  have atσ (k : Nat) : D.ix (σ k) < D.states.length ∧ D.val (D.ix (σ k)) = σ k := by
    obtain ⟨lt, e⟩ := ix.at (cover h (reachable_of_behavior hr.1 hr.2.1 k))
    exact ⟨lt, (getD_getElem lt).trans e⟩
  have move (t : Nat) : ∃ o, (graph M r D rules).Step (D.ix (σ (n+t))) o (D.ix (σ (n+t+1))) ∧
      ∀ k : Fin rules.length,
        NonStutterStep (ruleOn M r rules[k.val]).act (σ (n+t)) (σ (n+t+1)) →
        (graph M r D rules).isH k (D.ix (σ (n+t))) o = true := by
    rcases hr.2.1 (n+t) with hn | hs
    · have hm : σ (n+t+1) ∈ D.edges M (D.ix (σ (n+t))) := by
        rw [Space.edges, (atσ _).2]
        exact List.mem_filter.mpr ⟨hn.1, beq_iff_eq.mpr hn.2⟩
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hm
      refine ⟨some j, ?_, fun k hk => ?_⟩
      · simp only [LGraph.Step, graph, tab_eq, getD_getElem hj, ej, hj, and_self]
      · simp only [LGraph.isH, graph, tab_eq, getD_map_toArray k.isLt,
          getD_getElem hj, ej, memB_iff, counts_iff, (atσ _).2]
        exact hk
    · exact ⟨none, by rw [hs]; rfl, fun _ hk => absurd hs hk.2⟩
  let ε := fun t => Classical.choose (move t)
  have hε : ∀ t, _ := fun t => Classical.choose_spec (move t)
  refine ⟨{ ν := fun t => D.ix (σ (n+t)), ε, start := (atσ n).1,
            step := fun t => (hε t).1 }, rfl, fun k => ?_⟩
  refine fairT_of_holds (a := ruleOn M r rules[k.val]) (σ := σ) (n := n)
    (fun t he => ?_) (fun t ht => (hε t).2 k ht)
    (hr.2.2 _ (List.mem_map_of_mem (List.getElem_mem k.isLt)))
  have he' := (en r rules _ k).mp he
  rwa [(atσ _).2] at he'

/-- The endpoint of a replayed prefix, with implicit stutters allowed. -/
theorem endpoint {s : Val} (hs : Reachable M.InitC M.NextC s) :
    ∃ σ : Behavior Val, ∃ n, M.InitC (σ 0) ∧ NextOrStutter M.NextC σ ∧ σ n = s := by
  induction hs with
  | init h => exact ⟨fun _ => _, 0, h, fun _ => Or.inr rfl, rfl⟩
  | @step s s' _ hstep ih =>
    obtain ⟨σ, n, h0, hN, rfl⟩ := ih
    refine ⟨fun k => if k ≤ n then σ k else s', n+1, by simpa using h0, fun k => ?_,
      by simp [show ¬ n+1 ≤ n by omega]⟩
    by_cases hk : k < n
    · simpa only [show k ≤ n by omega, show k+1 ≤ n by omega, ↓reduceIte] using hN k
    · by_cases he : k = n
      · subst k
        simpa [show ¬ n+1 ≤ n by omega] using hstep
      · simp [show ¬ k ≤ n by omega, show ¬ k+1 ≤ n by omega]

def marks (m : Model) (mode : Reading) (d : Space) (as : List Rule) :=
  good (graph m mode d as) (strength as) (List.finRange _)

/-- Reachability without a fair suffix is insufficient, even if some
other initial branch is fair. This works also at a root implication. -/
theorem hit_iff (h : soundIndex M D = true) (ix : IndexOf D.states D.ix)
    (exactStates : ∀ s ∈ D.states, Reachable M.InitC M.NextC s)
    (initial : Bool) (p : Val → Prop) :
    (∃ s ∈ D.states, (initial = true → M.InitC s) ∧
       (marks M r D rules).getD (D.ix s) false = true ∧ p s) ↔
    ∃ σ n, Run M r rules σ ∧ (initial = true → n = 0) ∧ p (σ n) := by
  have hg := good_iff (closed r rules h) (sf := strength rules) (fun k => List.mem_finRange k)
  constructor
  · rintro ⟨s, hs, hi, hm, hp⟩
    have hpref : ∃ σ : Behavior Val, ∃ n, M.InitC (σ 0) ∧ NextOrStutter M.NextC σ ∧
        σ n = s ∧ (initial = true → n = 0) := by
      cases initial with
      | true => exact ⟨fun _ => s, 0, hi rfl, fun _ => Or.inr rfl, rfl, fun _ => rfl⟩
      | false =>
        obtain ⟨σ, n, h0, hn, he⟩ := endpoint (exactStates _ hs)
        exact ⟨σ, n, h0, hn, he, by simp⟩
    obtain ⟨σ, n, h0, hn, rfl, hpos⟩ := hpref
    obtain ⟨lt, e⟩ := ix.at hs
    obtain ⟨τ, agree, hr⟩ := splice r rules h h0 hn n ((getD_getElem lt).trans e) ((hg _).mp hm)
    exact ⟨τ, n, hr, hpos, by rwa [agree n (Nat.le_refl n)]⟩
  · rintro ⟨σ, n, hr, hi, hp⟩
    exact ⟨σ n, cover h (reachable_of_behavior hr.1 hr.2.1 n),
      fun ho => by rw [hi ho]; exact hr.1, (hg _).mpr (fair_suffix r rules h ix hr n), hp⟩

/-- Search supplies hints only. Replay each state's prefix, newest first,
and check that the supplied index names that exact occurrence. -/
def validates (m : Model) (d : Space) (paths : Array (List Val)) : Bool :=
  soundIndex m d && d.states.zipIdx.all fun (s, i) =>
    d.ix s == i && isTraceCB m (s :: paths.getD i [])

theorem validates_sound {paths : Array (List Val)} (h : validates M D paths = true) :
    soundIndex M D = true ∧ IndexOf D.states D.ix ∧
    ∀ s ∈ D.states, Reachable M.InitC M.NextC s := by
  simp only [validates, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have row (i : Nat) (hi : i < D.states.length) := h.2 (D.states[i], i) (by
    have hm := List.getElem_mem (show i < D.states.zipIdx.length by simpa using hi)
    simpa using hm)
  refine ⟨h.1, fun i hi => (row i hi).1, fun s hs => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  exact isTraceC_reachable (isTraceCB_sound (row i hi).2) _ rfl

theorem closure_iff {paths : Array (List Val)} (h : validates M D paths = true) :
    (graph M r D rules).mcB (strength rules) (List.finRange _) = true ↔ Extends M r rules := by
  obtain ⟨hs, ix, hr⟩ := validates_sound h
  refine ⟨closure_sound r rules hs, fun hc =>
    (LGraph.mcB_iff (closed r rules hs) fun k => List.mem_finRange k).mpr fun i hi => ?_⟩
  change i < D.states.length at hi
  obtain ⟨σ, n, h0, hn, he⟩ := endpoint (hr _ (List.getElem_mem hi))
  obtain ⟨τ, hp, hf⟩ := hc σ h0 hn n
  have hh := fair_suffix r rules hs ix hf n
  rwa [hp _ (Nat.le_refl n), he, ix i hi] at hh

def unprojected (a : Fair) : Rule := ⟨a.act, a.strong, none⟩

/-- The ordinary case recovers the existing constrained certificate target. -/
theorem ordinary_iff :
    Extends M .constrained (M.fairness.map unprojected) ↔ MachineClosedC M := by
  have e : ruleOn M .constrained ∘ unprojected = fun a => Fair.onC a M := by
    funext a
    simp [Function.comp, unprojected, ruleOn, Fair.onC]
  simp only [Extends, Run, MachineClosedC, Model.FairBehaviorC, Model.FairnessC, List.map_map, e]

end Pipeline.Obligations
