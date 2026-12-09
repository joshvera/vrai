import Pipeline.Closure
import Pipeline.Live
import Cert.ClosureTest

/-!
# Machine closure of a model, decided

`MachineClosed M`: every finite prefix of a behaviour of `M` extends to a fair behaviour.
Two tests, both sound:

- `subB`, the sub-action condition at a state: each enabled fairness action has a
  state-changing step among the steps of `next` (`machineClosed_of_subAction`). Sufficient,
  not necessary.
- `closedB`, the exact test on the graph of the model's states: `formal/Cert`'s
  `LGraph.mcB` (every node reaches the largest fair core; `LGraph.mcB_iff`), on
  `closureGraph`. `closedB_sound` carries a fair path of the graph to a fair behaviour of the
  model. It accepts a strongly fair action that is no step of `next` when the model can stay
  where the action is disabled, which the sub-action condition rejects.

The index `ix` of a state in the list is a hint: an edge whose target it does not name
becomes a stutter, which is sound.

`closedB` is also complete (`closedB_complete`, `closedB_iff`) when the list holds exactly the
reachable states and `ix` is its index (`IndexOf`). Those two hypotheses are not proved of the
search's list and index, so `checkRefine` uses the sound direction only.
-/

namespace Pipeline

open TypedTLA
open LeslieSim (LGraph FairT)

/-- A model's fairness condition, on its states. -/
def Fair.on (a : Fair) (M : Model) : FairOn Val := ⟨a.strong, M.Act a.act⟩

def Model.Fairness (M : Model) : List (FairOn Val) := M.fairness.map (·.on M)

/-- The fair behaviours of a model. -/
def Model.FairBehavior (M : Model) (σ : Behavior Val) : Prop :=
  Pipeline.FairBehavior M.Init M.Next M.Fairness σ

/-- **Machine closure**: every finite prefix of a behaviour of `M` (`Init`, then `Next` steps
or stutters) extends to a fair behaviour of `M`. So the fairness conditions constrain no
finite behaviour, and `Refines` is not vacuous. -/
def MachineClosed (M : Model) : Prop :=
  ∀ σ0 : Behavior Val, M.Init (σ0 0) → NextOrStutter M.Next σ0 → ∀ n,
    ∃ σ, (∀ k, k ≤ n → σ k = σ0 k) ∧ M.FairBehavior σ

/-- The sub-action condition of a model, at its reachable states (`Pipeline.SubAction`). -/
def Model.SubAction (M : Model) : Prop :=
  Pipeline.SubAction M.Next M.Fairness (Reachable M.Init M.Next)

/-- **The sub-action rule**, for weak and strong fairness, on any state space. -/
theorem machineClosed_of_subAction {M : Model} (h : M.SubAction) : MachineClosed M :=
  fun σ0 h0 hN n => fair_extends h σ0 h0 hN n

/-- Every reachable state of a machine-closed model is a state of a fair behaviour. -/
theorem fairBehavior_through {M : Model} (hm : MachineClosed M) {s : Val}
    (hs : Reachable M.Init M.Next s) : ∃ σ k, M.FairBehavior σ ∧ σ k = s := by
  suffices ∃ σ0 : Behavior Val, ∃ n, M.Init (σ0 0) ∧ NextOrStutter M.Next σ0 ∧ σ0 n = s by
    obtain ⟨σ0, n, h0, hN, rfl⟩ := this
    obtain ⟨σ, hpre, hσ⟩ := hm σ0 h0 hN n
    exact ⟨σ, n, hσ, hpre n (Nat.le_refl n)⟩
  induction hs with
  | init h => exact ⟨fun _ => _, 0, h, fun _ => Or.inr rfl, rfl⟩
  | @step s s' _ hstep ih =>
    obtain ⟨σ0, n, h0, hN, rfl⟩ := ih
    refine ⟨fun k => if k ≤ n then σ0 k else s', n + 1, by simpa using h0, fun k => ?_,
      by simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte]⟩
    show M.Next (if k ≤ n then σ0 k else s') (if k + 1 ≤ n then σ0 (k + 1) else s') ∨
      (if k + 1 ≤ n then σ0 (k + 1) else s') = (if k ≤ n then σ0 k else s')
    by_cases hk : k < n
    · simp only [show k ≤ n by omega, show k + 1 ≤ n by omega, ↓reduceIte]; exact hN k
    · by_cases hk' : k = n
      · subst hk'
        simp only [Nat.le_refl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]; exact hstep
      · simp only [show ¬ k ≤ n by omega, show ¬ k + 1 ≤ n by omega, ↓reduceIte]
        exact Or.inr trivial

/-- The successors of `s` by the action `a`. -/
def succs (M : Model) (a : Action) (s : Val) : List Val := (M.evA (Model.env s) a).1

theorem mem_succs {M : Model} {a : Action} {s s' : Val} : memB s' (succs M a s) = true ↔ M.Act a s s' := by
  rw [memB_iff, succs]; rfl

/-- Some element of `l`, the successors of `s` by an action, changes the state. -/
def enabledIn (l : List Val) (s : Val) : Bool := l.any (fun v => !eqB v s)

theorem enabledIn_iff {M : Model} {a : Action} {s : Val} :
    enabledIn (succs M a s) s = true ↔ Enabled (M.Act a) s := by
  simp only [enabledIn, List.any_eq_true, Bool.not_eq_true', succs, Enabled,
    NonStutterStep, Model.Act]
  constructor
  · rintro ⟨v, hv, hne⟩
    exact ⟨v, hv, fun h => by rw [eqB_iff.2 h] at hne; cases hne⟩
  · rintro ⟨v, hv, hne⟩
    exact ⟨v, hv, Bool.eq_false_iff.2 fun h => hne (eqB_iff.1 h)⟩

/-- The sub-action condition at `s`, decided: each fairness action of the model that is enabled
(successors `cs`) has a state-changing step among the successors `nx` of `next`. -/
def subB (nx : List Val) (cs : List (List Val)) (s : Val) : Bool :=
  cs.all fun l => !enabledIn l s || l.any fun v => !eqB v s && memB v nx

theorem subB_sound {M : Model} {s : Val}
    (h : subB (succs M M.next s) (M.fairness.map fun a => succs M a.act s) s = true) :
    ∀ a ∈ M.Fairness, Enabled a.act s → ∃ s', NonStutterStep a.act s s' ∧ M.Next s s' := by
  intro a ha he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  simp only [subB, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    Bool.and_eq_true] at h
  rcases h b hb with h | ⟨v, hv, hne, hn⟩
  · rw [enabledIn_iff.2 he] at h; cases h
  · exact ⟨v, ⟨mem_succs.1 (memB_iff.2 hv), fun e => by rw [eqB_iff.2 e] at hne; cases hne⟩,
      mem_succs.1 hn⟩

/-! ## The exact test -/

/-- **A fair path's fairness is the behaviour's**: `Cert`'s `FairT` on the positions of a
suffix gives `WeakFair` or `StrongFair` of the whole behaviour. -/
theorem holds_of_fairT {S : Type} {a : FairOn S} {σ : Behavior S} {n : Nat} {ena took : Nat → Prop}
    (he : ∀ t, Enabled a.act (σ (n + t)) → ena t)
    (ht : ∀ t, took t → NonStutterStep a.act (σ (n + t)) (σ (n + t + 1)))
    (h : FairT a.strong ena took) : a.Holds σ := by
  unfold FairOn.Holds
  by_cases hinf : ∀ k, ∃ m, m ≥ k ∧ NonStutterStep a.act (σ m) (σ (m + 1))
  · split
    · exact Or.inr hinf
    · exact Or.inr hinf
  · obtain ⟨K, hK⟩ := not_inf_often hinf
    split
    · next hs =>
      refine Or.inl (Classical.byContradiction fun hne => ?_)
      have hen : ∀ k, ∃ m, m ≥ k ∧ Enabled a.act (σ m) := fun k =>
        Classical.byContradiction fun h' =>
          hne ⟨k, fun m hm hE => h' ⟨m, hm, hE⟩⟩
      rw [hs] at h
      obtain ⟨t, ht'⟩ := h K fun m => by
        obtain ⟨j, hj, hE⟩ := hen (n + (K + m))
        refine ⟨j - (n + (K + m)), he _ ?_⟩
        rwa [show n + (K + (m + (j - (n + (K + m))))) = j by omega]
      exact hK (n + (K + t)) (by omega) (ht _ ht')
    · next hs =>
      refine Or.inl fun k => Classical.byContradiction fun hne => ?_
      have hen : ∀ m, m ≥ k → Enabled a.act (σ m) := fun m hm =>
        Classical.byContradiction fun h' => hne ⟨m, hm, h'⟩
      rw [Bool.not_eq_true] at hs
      rw [hs] at h
      obtain ⟨t, ht'⟩ := h (K + k) fun m => he _ (hen _ (by omega))
      exact hK (n + (K + k + t)) (by omega) (ht _ ht')

/-- An edge of the closure graph from node `n` (state `s`) for the successor `v`: the index of
`v` when `ix` names it, and per fairness action (successors `cs`) whether `v` is a
state-changing step of it; otherwise a stutter. -/
def cedge (SA : Array Val) (ix : Val → Nat) (cs : List (List Val)) (n : Nat) (s v : Val) :
    Nat × List Bool :=
  match SA[ix v]? with
  | some w => if eqB w v then (ix v, cs.map fun l => !eqB v s && memB v l) else (n, [])
  | none => (n, [])

/-- A node of the closure graph: where each fairness action is enabled, and the edges. -/
structure CNode where
  en : List Bool
  edges : Array (Nat × List Bool)
  deriving Inhabited

def cnode (M : Model) (SA : Array Val) (ix : Val → Nat) (n : Nat) (s : Val) : CNode :=
  let cs := M.fairness.map fun a => succs M a.act s
  { en := cs.map (enabledIn · s)
    edges := ((succs M M.next s).map (cedge SA ix cs n s)).toArray }

def cnodes (M : Model) (S : List Val) (ix : Val → Nat) : Array CNode :=
  let SA := S.toArray
  (S.zipIdx.map fun (s, n) => cnode M SA ix n s).toArray

/-- **The graph of a model on the states `S`**, for `LGraph.mcB`: nodes are positions in `S`,
edges the steps of `next`, helpers the model's fairness conditions. -/
def closureGraph (M : Model) (S : List Val) (ix : Val → Nat) : LGraph (Fin M.fairness.length) :=
  let nodes := cnodes M S ix
  { size := S.length
    deg := fun n => (nodes.getD n default).edges.size
    tgt := fun n j => ((nodes.getD n default).edges.getD j (n, [])).1
    q := fun _ => false
    flag := fun _ _ => false
    en := fun k n => (nodes.getD n default).en.getD k false
    hb := fun k n j => ((nodes.getD n default).edges.getD j (n, [])).2.getD k false
    hs := fun _ _ => false }

/-- **The exact machine-closure test** on the states `S`. -/
def closedB (M : Model) (S : List Val) (ix : Val → Nat) : Bool :=
  (closureGraph M S ix).mcB (fun k => M.fairness[k.1].strong) (List.finRange _)

section Sound

variable {M : Model} {S : List Val} {ix : Val → Nat}

theorem cedge_facts {cs : List (List Val)} {n : Nat} {s v : Val} (hn : n < S.length) :
    (cedge S.toArray ix cs n s v).1 < S.length ∧
    (S.getD (cedge S.toArray ix cs n s v).1 default = v ∨ (cedge S.toArray ix cs n s v).1 = n) ∧
    ∀ k, (cedge S.toArray ix cs n s v).2.getD k false = true →
      S.getD (cedge S.toArray ix cs n s v).1 default = v ∧ v ≠ s ∧ ∃ l, cs[k]? = some l ∧ v ∈ l := by
  unfold cedge
  split
  · next w hw =>
    rw [List.getElem?_toArray, List.getElem?_eq_some_iff] at hw
    obtain ⟨hlt, hw⟩ := hw
    split
    · next he =>
      have hv : S.getD (ix v) default = v := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, hw]
        exact eqB_iff.1 he
      refine ⟨hlt, Or.inl hv, fun k hk => ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hk
      cases hl : cs[k]? with
      | none => rw [hl] at hk; cases hk
      | some l =>
        rw [hl] at hk
        simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true'] at hk
        exact ⟨hv, fun e => by rw [eqB_iff.2 e] at hk; exact absurd hk.1 (by simp), l, rfl,
          memB_iff.1 hk.2⟩
    · exact ⟨hn, Or.inr rfl, fun k hk => by simp at hk⟩
  · exact ⟨hn, Or.inr rfl, fun k hk => by simp at hk⟩

theorem getD_map_toArray {α β : Type} {f : α → β} {l : List α} {j : Nat} {d : β}
    (h : j < l.length) : (l.map f).toArray.getD j d = f l[j] := by
  simp [h]

theorem getD_getElem {n : Nat} (hn : n < S.length) : S.getD n default = S[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

theorem cnodes_getD {n : Nat} (hn : n < S.length) :
    (cnodes M S ix).getD n default = cnode M S.toArray ix n S[n] := by
  simp [cnodes, Array.getD, hn]

theorem closureGraph_closed : (closureGraph M S ix).Closed := by
  intro n hn j hj
  have hn' : n < S.length := hn
  show (((cnodes M S ix).getD n default).edges.getD j (n, [])).1 < S.length
  have hj' : j < ((cnodes M S ix).getD n default).edges.size := hj
  rw [cnodes_getD hn'] at hj' ⊢
  simp only [cnode, List.size_toArray, List.length_map] at hj'
  simp only [cnode]
  rw [getD_map_toArray hj']
  exact (cedge_facts hn').1

/-- A step of the graph is a step of the model or a stutter, and a helper's step is a
state-changing step of its action. -/
theorem closureGraph_step {n m : Nat} {o : Option Nat} (hn : n < S.length)
    (h : (closureGraph M S ix).Step n o m) :
    (M.Next (S.getD n default) (S.getD m default) ∨ S.getD m default = S.getD n default) ∧
    ∀ k : Fin M.fairness.length, (closureGraph M S ix).isH k n o = true →
      NonStutterStep (M.Act M.fairness[k.1].act) (S.getD n default) (S.getD m default) := by
  have hs := getD_getElem hn
  cases o with
  | none =>
    have hm : m = n := h
    subst hm
    exact ⟨Or.inr rfl, fun k hk => by cases hk⟩
  | some j =>
    obtain ⟨hj, hm⟩ := h
    have hj' : j < ((cnodes M S ix).getD n default).edges.size := hj
    have hm' : m = (((cnodes M S ix).getD n default).edges.getD j (n, [])).1 := hm
    rw [cnodes_getD hn] at hj' hm'
    simp only [cnode, List.size_toArray, List.length_map] at hj'
    simp only [cnode] at hm'
    rw [getD_map_toArray hj'] at hm'
    obtain ⟨-, hv, hk⟩ := cedge_facts (S := S) (ix := ix)
      (cs := M.fairness.map fun a => succs M a.act S[n]) (s := S[n])
      (v := (succs M M.next S[n])[j]) hn
    rw [← hm'] at hv hk
    have hnext : M.Next S[n] (succs M M.next S[n])[j] :=
      mem_succs.1 (memB_iff.2 (List.getElem_mem hj'))
    refine ⟨?_, fun k hk' => ?_⟩
    · rcases hv with hv | hv
      · rw [hv, hs]; exact Or.inl hnext
      · rw [hv]; exact Or.inr rfl
    · have hk'' : (((cnodes M S ix).getD n default).edges.getD j (n, [])).2.getD k.1 false = true :=
        hk'
      rw [cnodes_getD hn] at hk''
      simp only [cnode] at hk''
      rw [getD_map_toArray hj'] at hk''
      obtain ⟨hv, hne, l, hl, hmem⟩ := hk k.1 hk''
      rw [List.getElem?_map, List.getElem?_eq_getElem k.2, Option.map_some,
        Option.some.injEq] at hl
      subst hl
      rw [hv, hs]
      exact ⟨mem_succs.1 (memB_iff.2 hmem), hne⟩

theorem closureGraph_en {n : Nat} (hn : n < S.length) (k : Fin M.fairness.length) :
    (closureGraph M S ix).en k n = true ↔
      Enabled (M.Act M.fairness[k.1].act) (S.getD n default) := by
  show ((cnodes M S ix).getD n default).en.getD k.1 false = true ↔ _
  rw [cnodes_getD hn, getD_getElem hn, ← enabledIn_iff]
  simp [cnode, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2]

/-- **The exact test is sound**: when `S` holds every reachable state and the graph of `M` on
`S` is machine closed, `M` is. -/
theorem closedB_sound (hS : ∀ s, Reachable M.Init M.Next s → s ∈ S)
    (h : closedB M S ix = true) : MachineClosed M := by
  intro σ0 h0 hN n
  have hG := closureGraph_closed (M := M) (S := S) (ix := ix)
  have hreach := reachable_of_behavior h0 hN
  obtain ⟨i, hi, hsi⟩ := List.getElem_of_mem (hS _ (hreach n))
  obtain ⟨P, hP0, hPf⟩ := LGraph.mcB_sound hG (fun k => List.mem_finRange k) h i hi
  have hlt : ∀ t, P.ν t < S.length := P.lt hG
  let σ : Behavior Val := fun k => if k ≤ n then σ0 k else S.getD (P.ν (k - n)) default
  have hpre : ∀ k, k ≤ n → σ k = σ0 k := fun k hk => by simp only [σ, hk, ↓reduceIte]
  have htail : ∀ t, σ (n + t) = S.getD (P.ν t) default := fun t => by
    by_cases ht : t = 0
    · subst ht
      rw [Nat.add_zero, hpre n (Nat.le_refl n), hP0, ← hsi, getD_getElem hi]
    · simp only [σ, show ¬ n + t ≤ n by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  refine ⟨σ, hpre, by rw [hpre 0 (Nat.zero_le n)]; exact h0, fun k => ?_, fun a ha => ?_⟩
  · by_cases hk : k < n
    · rw [hpre k (by omega), hpre (k + 1) (by omega)]; exact hN k
    · obtain ⟨t, rfl⟩ : ∃ t, k = n + t := ⟨k - n, by omega⟩
      rw [show n + t + 1 = n + (t + 1) by omega, htail, htail]
      exact (closureGraph_step (hlt t) (P.step t)).1
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    refine holds_of_fairT (n := n)
      (ena := fun t => (closureGraph M S ix).en ⟨j, hj⟩ (P.ν t) = true)
      (took := fun t => (closureGraph M S ix).isH ⟨j, hj⟩ (P.ν t) (P.ε t) = true)
      (fun t hE => ?_) (fun t ht => ?_) (hPf ⟨j, hj⟩)
    · rw [htail] at hE
      exact (closureGraph_en (hlt t) ⟨j, hj⟩).2 hE
    · rw [show n + t + 1 = n + (t + 1) by omega, htail, htail]
      exact (closureGraph_step (hlt t) (P.step t)).2 ⟨j, hj⟩ ht

end Sound

/-! ## The exact test is complete on the graph of the reachable states

The converse of `closedB_sound`, when `S` lists exactly the reachable states and `ix` is its
index: a behaviour of the model is a path of the graph, and its fairness is the path's. So on
such a list the test fails only on a model that is not machine closed (`closedB_iff`). -/

/-- The converse of `holds_of_fairT`. -/
theorem fairT_of_holds {S : Type} {a : FairOn S} {σ : Behavior S} {n : Nat} {ena took : Nat → Prop}
    (he : ∀ t, ena t → Enabled a.act (σ (n + t)))
    (ht : ∀ t, NonStutterStep a.act (σ (n + t)) (σ (n + t + 1)) → took t)
    (h : a.Holds σ) : FairT a.strong ena took := by
  have hstep : (∀ k, ∃ m, m ≥ k ∧ NonStutterStep a.act (σ m) (σ (m + 1))) →
      ∀ N, ∃ t, took (N + t) := by
    intro hs N
    obtain ⟨m, hm, hst⟩ := hs (n + N)
    refine ⟨m - (n + N), ht _ ?_⟩
    rwa [show n + (N + (m - (n + N))) = m by omega]
  unfold FairOn.Holds at h
  split at h
  · next hs =>
    rw [hs]
    show ∀ N, (∀ m, ∃ t, ena (N + (m + t))) → ∃ t, took (N + t)
    intro N hen
    rcases h with ⟨k, hk⟩ | h
    · obtain ⟨t, ht'⟩ := hen k
      exact absurd (he _ ht') (hk _ (by omega))
    · exact hstep h N
  · next hs =>
    rw [Bool.not_eq_true] at hs
    rw [hs]
    show ∀ N, (∀ m, ena (N + m)) → ∃ t, took (N + t)
    intro N hen
    rcases h with h | h
    · obtain ⟨m, hm, hne⟩ := h (n + N)
      have := he _ (hen (m - (n + N)))
      rw [show n + (N + (m - (n + N))) = m by omega] at this
      exact absurd this hne
    · exact hstep h N

section Complete

variable {M : Model} {S : List Val} {ix : Val → Nat}

/-- `ix` is the index of `S`. -/
def IndexOf (S : List Val) (ix : Val → Nat) : Prop := ∀ i (h : i < S.length), ix S[i] = i

theorem IndexOf.at (hix : IndexOf S ix) {s : Val} (hs : s ∈ S) :
    ∃ h : ix s < S.length, S[ix s] = s := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  rw [hix i hi]; exact ⟨hi, rfl⟩

theorem cedge_ix (hix : IndexOf S ix) {cs : List (List Val)} {n : Nat} {s v : Val} (hv : v ∈ S) :
    cedge S.toArray ix cs n s v = (ix v, cs.map fun l => !eqB v s && memB v l) := by
  obtain ⟨hlt, hv'⟩ := hix.at hv
  unfold cedge
  rw [List.getElem?_toArray, List.getElem?_eq_getElem hlt, hv']
  simp only [eqB_iff.2 rfl, ↓reduceIte]

/-- The node of a state of `S`, at its index. -/
theorem cnodes_ix (hix : IndexOf S ix) {s : Val} (hs : s ∈ S) :
    (cnodes M S ix).getD (ix s) default = cnode M S.toArray ix (ix s) s := by
  obtain ⟨hlt, hs'⟩ := hix.at hs
  rw [cnodes_getD hlt, hs']

/-- A step of the model between states of `S` is an edge of the graph, and it is a helper's
edge when it is a state-changing step of the helper's action. -/
theorem closureGraph_edge (hix : IndexOf S ix) {s v : Val} (hs : s ∈ S) (hv : v ∈ S)
    (hn : M.Next s v) :
    ∃ j, (closureGraph M S ix).Step (ix s) (some j) (ix v) ∧
      ∀ k : Fin M.fairness.length, NonStutterStep (M.Act M.fairness[k.1].act) s v →
        (closureGraph M S ix).isH k (ix s) (some j) = true := by
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem (memB_iff.1 (mem_succs.2 hn))
  have hedge : ((cnodes M S ix).getD (ix s) default).edges.getD j (ix s, []) =
      (ix v, (M.fairness.map fun a => succs M a.act s).map fun l => !eqB v s && memB v l) := by
    rw [cnodes_ix hix hs]
    simp only [cnode]
    rw [getD_map_toArray hj, hjv, cedge_ix hix hv]
  refine ⟨j, ⟨?_, ?_⟩, fun k hk => ?_⟩
  · show j < ((cnodes M S ix).getD (ix s) default).edges.size
    rw [cnodes_ix hix hs]
    simpa [cnode] using hj
  · show ix v = (((cnodes M S ix).getD (ix s) default).edges.getD j (ix s, [])).1
    rw [hedge]
  · show (((cnodes M S ix).getD (ix s) default).edges.getD j (ix s, [])).2.getD k.1 false = true
    rw [hedge]
    simp only [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem k.2, Option.map_some, Option.getD_some, Function.comp_apply,
      Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨Bool.eq_false_iff.2 fun e => hk.2 (eqB_iff.1 e), mem_succs.2 hk.1⟩

/-- **A fair behaviour's suffix is a fair path of the graph.** -/
theorem closureGraph_fairFrom (hix : IndexOf S ix) {σ : Behavior Val} (hσ : M.FairBehavior σ)
    (hS : ∀ k, σ k ∈ S) (n : Nat) :
    (closureGraph M S ix).FairFrom (fun k => M.fairness[k.1].strong) (ix (σ n)) := by
  classical
  obtain ⟨-, hN, hF⟩ := hσ
  have hstep : ∀ t, ∃ o, (closureGraph M S ix).Step (ix (σ (n + t))) o (ix (σ (n + t + 1))) ∧
      ∀ k : Fin M.fairness.length,
        NonStutterStep (M.Act M.fairness[k.1].act) (σ (n + t)) (σ (n + t + 1)) →
        (closureGraph M S ix).isH k (ix (σ (n + t))) o = true := by
    intro t
    rcases hN (n + t) with h | h
    · obtain ⟨j, hj, hk⟩ := closureGraph_edge hix (hS _) (hS _) h
      exact ⟨some j, hj, hk⟩
    · exact ⟨none, by rw [h]; rfl, fun k hk => absurd h hk.2⟩
  let ε : Nat → Option Nat := fun t => Classical.choose (hstep t)
  have hε : ∀ t, _ := fun t => Classical.choose_spec (hstep t)
  refine ⟨{ ν := fun t => ix (σ (n + t)), ε := ε, start := (hix.at (hS _)).1,
            step := fun t => (hε t).1 }, rfl, fun k => ?_⟩
  refine fairT_of_holds (a := M.fairness[k.1].on M) (σ := σ) (n := n) (fun t he => ?_)
    (fun t ht => (hε t).2 k ht) (hF _ (List.mem_map_of_mem (List.getElem_mem k.2)))
  obtain ⟨hlt, hs'⟩ := hix.at (hS (n + t))
  have := (closureGraph_en hlt k).1 he
  rwa [getD_getElem hlt, hs'] at this

/-- **The exact test is complete**: when `S` lists exactly the reachable states and `ix` is
its index, a machine-closed model passes. -/
theorem closedB_complete (hS : ∀ s, Reachable M.Init M.Next s → s ∈ S)
    (hR : ∀ s, s ∈ S → Reachable M.Init M.Next s) (hix : IndexOf S ix)
    (hm : MachineClosed M) : closedB M S ix = true := by
  refine (LGraph.mcB_iff closureGraph_closed fun k => List.mem_finRange k).2 fun i hi => ?_
  have hi' : i < S.length := hi
  obtain ⟨σ, n, hσ, hn⟩ := fairBehavior_through hm (hR _ (List.getElem_mem hi'))
  have := closureGraph_fairFrom hix hσ
    (fun k => hS _ (reachable_of_behavior hσ.1 hσ.2.1 k)) n
  rwa [hn, hix i hi'] at this

/-- **The machine-closure test is exact** on the list of the reachable states. -/
theorem closedB_iff (hS : ∀ s, Reachable M.Init M.Next s → s ∈ S)
    (hR : ∀ s, s ∈ S → Reachable M.Init M.Next s) (hix : IndexOf S ix) :
    closedB M S ix = true ↔ MachineClosed M :=
  ⟨closedB_sound hS, closedB_complete hS hR hix⟩

end Complete

end Pipeline
