/-
Concrete-side counterpart of `LGraph.check_iff`. With exact helper tests and every
certificate node reachable, a ranking for fairness pair `i` passes the graph check iff
every fair behavior of the concrete spec, lifted to certificate nodes, satisfies the
lifted `Progress` (or `SProgress`) of pair `i`. So a rejected ranking problem is never an
artefact of the graph abstraction: it comes with a fair concrete behavior on which the
lifted progress property fails. Std only, Lean 4.36.
-/
import Cert.NodeCert

namespace LeslieSim

universe u v w x y

set_option linter.unusedSectionVars false

/-! ### Graph side: prefixes do not matter -/

/-- Fairness is insensitive to a finite prefix. -/
theorem FairT.shift {strong : Bool} {ena took ena' took' : Nat → Prop} (d : Nat)
    (he : ∀ t, ena' (d + t) ↔ ena t) (ht : ∀ t, took' (d + t) ↔ took t)
    (h : FairT strong ena took) : FairT strong ena' took' := by
  cases strong with
  | false =>
    intro N hen
    obtain ⟨t, h1⟩ := h N fun m => (he (N + m)).mp (by
      have := hen (d + m)
      rwa [show N + (d + m) = d + (N + m) by omega] at this)
    exact ⟨d + t, by
      have := (ht (N + t)).mpr h1
      rwa [show d + (N + t) = N + (d + t) by omega] at this⟩
  | true =>
    intro N hen
    obtain ⟨t, h1⟩ := h N fun m => by
      obtain ⟨t, h2⟩ := hen (d + m)
      exact ⟨t, (he _).mp (by
        rwa [show N + (d + m + t) = d + (N + (m + t)) by omega] at h2)⟩
    exact ⟨d + t, by
      have := (ht (N + t)).mpr h1
      rwa [show d + (N + t) = N + (d + t) by omega] at this⟩

/-- Fairness transfers along implications of the enabledness and step predicates. -/
theorem FairT.mono {strong : Bool} {ena took ena' took' : Nat → Prop}
    (he : ∀ t, ena' t → ena t) (ht : ∀ t, took t → took' t) (h : FairT strong ena took) :
    FairT strong ena' took' := by
  cases strong with
  | false =>
    intro N hen
    obtain ⟨t, h1⟩ := h N fun m => he _ (hen m)
    exact ⟨t, ht _ h1⟩
  | true =>
    intro N hen
    obtain ⟨t, h1⟩ := h N fun m => by
      obtain ⟨t, h2⟩ := hen m
      exact ⟨t, he _ h2⟩
    exact ⟨t, ht _ h1⟩

/-- A fair sequence is fair from any time on. -/
theorem FairT.drop {strong : Bool} {ena took : Nat → Prop} (d : Nat)
    (h : FairT strong ena took) :
    FairT strong (fun t => ena (d + t)) (fun t => took (d + t)) := by
  cases strong with
  | false =>
    intro N hen
    obtain ⟨t, h1⟩ := h (d + N) fun m => by
      have : ena (d + (N + m)) := hen m
      rwa [← Nat.add_assoc] at this
    exact ⟨t, show took (d + (N + t)) by rwa [← Nat.add_assoc]⟩
  | true =>
    intro N hen
    obtain ⟨t, h1⟩ := h (d + N) fun m => by
      obtain ⟨t, h2⟩ := hen m
      exact ⟨t, by have h2 : ena (d + (N + (m + t))) := h2; rwa [← Nat.add_assoc] at h2⟩
    exact ⟨t, show took (d + (N + t)) by rwa [← Nat.add_assoc]⟩

/-- `fairness` on a behavior is `FairT` of its enabledness and steps. -/
theorem fairness_iff_fairT {σ : Type u} {strong : Bool} {a : action σ} {e : exec σ} :
    fairness strong a e ↔
      FairT strong (fun t => enabled a (e t)) (fun t => a (e t) (e (t + 1))) := by
  cases strong with
  | false => exact wf_iff
  | true => exact sf_iff

section Graph
variable {κ : Type y} {G : LGraph κ}

/-- Nodes reachable from the set `I` along edges of the graph. -/
inductive LGraph.Reach (G : LGraph κ) (I : Nat → Prop) : Nat → Prop
  | init {n : Nat} : I n → n < G.size → LGraph.Reach G I n
  | step {n j : Nat} : LGraph.Reach G I n → j < G.deg n → LGraph.Reach G I (G.tgt n j)

/-- A path with one more step in front. -/
def LGraph.Path.cons (P : G.Path) (n : Nat) (hn : n < G.size) (o : Option Nat)
    (hs : G.Step n o (P.ν 0)) : G.Path where
  ν := fun t => match t with
    | 0 => n
    | t + 1 => P.ν t
  ε := fun t => match t with
    | 0 => o
    | t + 1 => P.ε t
  start := hn
  step := fun t => match t with
    | 0 => hs
    | t + 1 => P.step t

/-- A path from a reachable node is the tail of a path from `I`. -/
theorem LGraph.Reach.extend (hG : G.Closed) {I : Nat → Prop} {n : Nat} (h : G.Reach I n) :
    n < G.size ∧ ∀ P : G.Path, P.ν 0 = n →
      ∃ (P' : G.Path) (d : Nat), I (P'.ν 0) ∧
        ∀ t, P'.ν (d + t) = P.ν t ∧ P'.ε (d + t) = P.ε t := by
  induction h with
  | init hI hn =>
    exact ⟨hn, fun P hP => ⟨P, 0, hP ▸ hI, fun t => by simp⟩⟩
  | @step n j _ hj ih =>
    obtain ⟨hn, ih⟩ := ih
    refine ⟨hG n hn j hj, fun P hP => ?_⟩
    obtain ⟨P', d, hI, hP'⟩ := ih (P.cons n hn (some j) ⟨hj, hP⟩) rfl
    refine ⟨P', d + 1, hI, fun t => ?_⟩
    have := hP' (t + 1)
    rw [show d + 1 + t = d + (t + 1) by omega]
    exact this

/-- A violation from position `d` on, on a path whose tail from `d` is a bad fair path. -/
theorem LGraph.Path.fair_of_tail {P P' : G.Path} {d : Nat} {sf : κ → Bool}
    (hP' : ∀ t, P'.ν (d + t) = P.ν t ∧ P'.ε (d + t) = P.ε t) (hf : P.Fair sf) :
    P'.Fair sf := fun k =>
  FairT.shift d (fun t => by rw [(hP' t).1]) (fun t => by rw [(hP' t).1, (hP' t).2]) (hf k)

end Graph

/-! ### The lifted progress property of a fairness pair -/

variable {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x} {κ : Type y}
  [DecidableEq σ] [DecidableEq τ] [DecidableEq O] [DecidableEq κ]

namespace LiveOracle
variable (o : LiveOracle σ τ O ι κ) (c : LCert σ τ ι κ)

/-- The safety part of `check`. -/
def safeOK : Bool :=
  allIdx (o.checkInit c) o.inits 0 && (List.range c.size).all (o.checkNode c)

theorem safeOK_of_check (h : o.check c = true) : o.safeOK c = true := by
  simp only [check, Bool.and_eq_true] at h
  simp only [safeOK, Bool.and_eq_true]
  exact h.1

/-- `Q i` and `C i` on lifted states, as `toSim` has them. -/
def LQ (i : ι) : LSt σ → Prop := fun x => c.q i x.node = true
def LC (i : ι) : action (LSt σ) :=
  fun x y => (o.lspec c).next x y ∧ o.flag c i x.node y.edge = true

theorem toSim_Q (h : o.check c = true) (i : ι) : (o.toSim c h).Q i = LQ c i := rfl
theorem toSim_C (h : o.check c = true) (i : ι) : (o.toSim c h).C i = o.LC c i := rfl

/-- What the graph check of pair `i` with flag `strong` establishes on a lifted behavior. -/
def LProp (strong : Bool) (i : ι) (e' : exec (LSt σ)) : Prop :=
  if strong = true then SProgress (LQ c i) (o.LC c i) e'
  else Progress (LQ c i) (o.LC c i) e'

/-- The converse directions of the oracle's tests. A model checker that evaluates the
    actions exactly has them; soundness of the certificate check does not need them. -/
structure Exact (o : LiveOracle σ τ O ι κ) : Prop where
  inits_sound : ∀ s, s ∈ o.inits → o.concrete.init s
  succ_sound : ∀ s s', s' ∈ o.succ s → o.concrete.next s s'
  HB_sound : ∀ k s s', o.HB k s s' = true → o.H k s s'
  HenB_complete : ∀ k s, enabled (o.H k) s → o.HenB k s = true

variable {o c}

theorem safe_node (hs : o.safeOK c = true) {n : Nat} (hn : n < c.size) :
    o.checkNode c n = true := by
  simp only [safeOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs
  exact hs.2 n hn

theorem safe_edge (hs : o.safeOK c = true) {n : Nat} (hn : n < c.size) {j : Nat}
    (hj : j < (o.succ (c.st n)).length) :
    o.checkEdge c n j (o.succ (c.st n))[j] = true ∧ c.tgt n j < c.size ∧
      c.st (c.tgt n j) = (o.succ (c.st n))[j] := by
  have h := safe_node hs hn
  simp only [checkNode, Bool.and_eq_true] at h
  have he := allIdx_get h.2 j hj
  rw [Nat.zero_add] at he
  have he' := he
  simp only [checkEdge, Bool.and_eq_true, decide_eq_true_eq] at he'
  exact ⟨he, he'.1.1.1, he'.1.1.2⟩

/-- Initial state `k` is the state of the certificate's node `ini k`, whose image is an
    initial state of the abstract spec. -/
theorem safe_init (hs : o.safeOK c = true) {k : Nat} (hk : k < o.inits.length) :
    c.ini k < c.size ∧ c.st (c.ini k) = o.inits[k] ∧ o.initB (c.rep (c.ini k)) = true := by
  simp only [safeOK, Bool.and_eq_true] at hs
  have := allIdx_get hs.1 k hk
  simp only [checkInit, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem safe_closed (hs : o.safeOK c = true) (i : ι) : (o.graph c i).Closed :=
  fun _ hn _ hj => (safe_edge hs hn hj).2.1

theorem fgraph_closed (hs : o.safeOK c = true) : (o.fgraph c).Closed :=
  fun _ hn _ hj => (safe_edge hs hn hj).2.1

/-- The states along a path of the certificate graph take steps of the concrete spec. -/
theorem path_step (hs : o.safeOK c = true) (hx : o.Exact) (P : (o.fgraph c).Path) (t : Nat) :
    o.concrete.next (c.st (P.ν t)) (c.st (P.ν (t + 1))) ∨ c.st (P.ν t) = c.st (P.ν (t + 1)) := by
  have hst := P.step t
  revert hst
  cases P.ε t with
  | none => intro hst; right; rw [show P.ν (t + 1) = P.ν t from hst]
  | some j =>
    intro hst
    obtain ⟨hj, hν⟩ : j < (o.succ (c.st (P.ν t))).length ∧ P.ν (t + 1) = c.tgt (P.ν t) j := hst
    obtain ⟨-, -, h3⟩ := safe_edge hs (P.lt (fgraph_closed hs) t) hj
    left
    rw [hν, h3]
    exact hx.succ_sound _ _ (List.getElem_mem _)

/-- A step of the path that the graph labels a step of `k` is a step of `H k`. -/
theorem path_took (hx : o.Exact) (P : (o.fgraph c).Path) (k : κ) (t : Nat)
    (ht : (o.fgraph c).isH k (P.ν t) (P.ε t) = true) :
    o.H k (c.st (P.ν t)) (c.st (P.ν (t + 1))) := by
  have hst := P.step t
  revert ht hst
  cases P.ε t with
  | none =>
    intro ht hst
    rw [show P.ν (t + 1) = P.ν t from hst]; exact hx.HB_sound _ _ _ ht
  | some j =>
    intro ht hst
    have hst : _ ∧ P.ν (t + 1) = c.tgt (P.ν t) j := hst
    rw [hst.2]; exact hx.HB_sound _ _ _ ht

/-- A fair path of the certificate graph is fair as a sequence of concrete states. -/
theorem path_fair (hx : o.Exact) (P : (o.fgraph c).Path) (hf : P.Fair o.sf) (k : κ) :
    fairness (o.sf k) (o.H k) (fun t => c.st (P.ν t)) :=
  fairness_iff_fairT.mpr
    (FairT.mono (fun _ h => hx.HenB_complete _ _ h) (path_took hx P k) (hf k))

/-- Lifted behaviors stay on certificate nodes. -/
theorem lspec_inv {e' : exec (LSt σ)} (he : (o.lspec c).safety_stutter e') :
    ∀ t, (e' t).node < c.size ∧ c.st (e' t).node = (e' t).s := by
  obtain ⟨hinit, hstep⟩ := he
  have hstep := always_action_iff.mp hstep
  intro t
  induction t with
  | zero => exact ⟨hinit.2.1, hinit.2.2.1⟩
  | succ t ih =>
    rcases hstep t with hn | heq
    · obtain ⟨-, -, hce, hy⟩ := hn
      simp only [checkEdge, Bool.and_eq_true, decide_eq_true_eq] at hce
      rw [hy]
      exact ⟨hce.1.1.1, hce.1.1.2⟩
    · rw [← heq]; exact ih

/-- With a sound successor function, the states of a lifted behavior form a behavior of the
    concrete spec. -/
theorem lspec_concrete (hs : o.safeOK c = true) (hx : o.Exact) {e' : exec (LSt σ)}
    (he : (o.lspec c).safety_stutter e') :
    o.concrete.toSpec.safety_stutter (fun t => (e' t).s) := by
  have hinv := lspec_inv he
  obtain ⟨hinit, hstep⟩ := he
  have hstep := always_action_iff.mp hstep
  refine ⟨hinit.1, always_action_iff.mpr fun t => ?_⟩
  rcases hstep t with hn | heq
  · left
    obtain ⟨-, hj, hce, -⟩ := hn
    obtain ⟨-, -, h3⟩ := safe_edge hs (hinv t).1 hj
    simp only [checkEdge, Bool.and_eq_true, decide_eq_true_eq] at hce
    have : (e' (t + 1)).s = (o.succ (c.st (e' t).node))[(e' (t + 1)).edge] :=
      hce.1.1.2.symm.trans h3
    show o.concrete.next (e' t).s (e' (t + 1)).s
    rw [this, ← (hinv t).2]
    exact hx.succ_sound _ _ (List.getElem_mem _)
  · right
    show (e' t).s = (e' (t + 1)).s
    rw [heq]

/-! ### Soundness on lifted behaviors -/

/-- **A passing graph check gives the lifted progress property** on every lifted behavior
    whose helpful actions are fair. (`refines` uses the same argument on the lifting of a
    concrete behavior.) -/
theorem live_sound (hs : o.safeOK c = true) (i : ι) {strong : Bool}
    {lv : Nat → List (Level κ)} {depth : Nat}
    (hc : (o.graph c i).check o.sf strong lv depth = true) (e' : exec (LSt σ))
    (he : (o.lspec c).safety_stutter e')
    (hfair : ∀ k, fairness (o.sf k) (o.H k) (fun t => (e' t).s)) :
    o.LProp c strong i e' := by
  classical
  have hinv := lspec_inv he
  have hQ := always_action_iff.mp he.2
  let G := o.graph c i
  let P : G.Path := {
    ν := fun t => (e' t).node
    ε := fun t => if (o.lspec c).next (e' t) (e' (t + 1)) then some (e' (t + 1)).edge else none
    start := (hinv 0).1
    step := fun t => by
      show G.Step _ _ _
      split
      · rename_i hn
        exact ⟨hn.2.1, hn.2.2.2⟩
      · rename_i hn
        rcases hQ t with h1 | h1
        · exact absurd h1 hn
        · show (e' (t + 1)).node = (e' t).node; rw [h1] }
  have hfP : P.Fair o.sf := by
    intro k
    have took : ∀ t, o.H k (e' t).s (e' (t + 1)).s → G.isH k (P.ν t) (P.ε t) = true := by
      intro t hk
      show G.isH k (e' t).node (if (o.lspec c).next (e' t) (e' (t + 1)) then
        some (e' (t + 1)).edge else none) = true
      split
      · rename_i hn
        show o.HB k (c.st (e' t).node) (c.st (c.tgt (e' t).node (e' (t + 1)).edge)) = true
        rw [← hn.2.2.2, (hinv t).2, (hinv (t + 1)).2]
        exact o.HB_complete _ _ _ hk
      · rename_i hn
        rcases hQ t with h1 | h1
        · exact absurd h1 hn
        · show o.HB k (c.st (e' t).node) (c.st (e' t).node) = true
          rw [(hinv t).2]
          rw [← h1] at hk
          exact o.HB_complete _ _ _ hk
    have ena : ∀ t, G.en k (P.ν t) = true → enabled (o.H k) (e' t).s := fun t hb => by
      have := o.HenB_sound _ _ hb
      rwa [(hinv t).2] at this
    have hf := hfair k
    cases hsf : o.sf k with
    | true =>
      rw [hsf] at hf
      intro N hen
      obtain ⟨t, ht⟩ := sf_iff.mp hf N fun m => by
        obtain ⟨t, ht⟩ := hen m; exact ⟨t, ena _ ht⟩
      exact ⟨t, took _ ht⟩
    | false =>
      rw [hsf] at hf
      intro N hen
      obtain ⟨t, ht⟩ := wf_iff.mp hf N fun m => ena _ (hen m)
      exact ⟨t, took _ ht⟩
  have hC : ∀ N, (¬ ∃ t, o.LC c i (e' (N + t)) (e' (N + t + 1))) →
      ∀ t, G.isC (P.ν (N + t)) (P.ε (N + t)) = false := by
    intro N hno t
    show G.isC (e' (N + t)).node (if (o.lspec c).next (e' (N + t)) (e' (N + t + 1)) then
        some (e' (N + t + 1)).edge else none) = false
    split
    · rename_i hn
      cases hb : o.flag c i (e' (N + t)).node (e' (N + t + 1)).edge
      · exact hb
      · exact absurd ⟨t, hn, hb⟩ hno
    · rfl
  have hcl := safe_closed hs i
  cases strong with
  | false =>
    show Progress _ _ _
    intro N hq
    refine Classical.byContradiction fun hno => ?_
    exact LGraph.sound hcl hc P hfP N (hC N hno) (fun t => Or.inr (hq t))
      (fun m => ⟨0, hq (m + 0)⟩)
  | true =>
    show SProgress _ _ _
    intro N hq
    refine Classical.byContradiction fun hno => ?_
    exact LGraph.sound hcl hc P hfP N (hC N hno) (fun _ => Or.inl rfl) hq

/-! ### From a graph path to a fair concrete behavior -/

section Lift
variable (o c)
variable (i : ι) (P : (o.graph c i).Path)

/-- Edge and clock components of the lifted behavior that follows a graph path. -/
def pEdge : Nat → Nat
  | 0 => 0
  | t + 1 => match P.ε t with
    | some j => j
    | none => pEdge t

def pClock : Nat → Nat
  | 0 => 0
  | t + 1 => match P.ε t with
    | some _ => pClock t + 1
    | none => pClock t

/-- The lifted behavior that follows a graph path. -/
def lift : exec (LSt σ) := fun t => ⟨c.st (P.ν t), P.ν t, pEdge o c i P t, pClock o c i P t⟩

variable {o c i}

theorem lift_none {t : Nat} (h : P.ε t = none) : lift o c i P (t + 1) = lift o c i P t := by
  have hs := P.step t
  rw [h] at hs
  have hs : P.ν (t + 1) = P.ν t := hs
  simp only [lift, pEdge, pClock, h, hs]

theorem lift_some (hs : o.safeOK c = true) {t j : Nat} (h : P.ε t = some j) :
    (o.lspec c).next (lift o c i P t) (lift o c i P (t + 1)) ∧
      (lift o c i P (t + 1)).edge = j := by
  have hst := P.step t
  rw [h] at hst
  obtain ⟨hj, hν⟩ : j < (o.succ (c.st (P.ν t))).length ∧ P.ν (t + 1) = c.tgt (P.ν t) j := hst
  have hn : P.ν t < c.size := P.lt (safe_closed hs i) t
  obtain ⟨hce, -, h3⟩ := safe_edge hs hn hj
  have he : (lift o c i P (t + 1)).edge = j := by simp only [lift, pEdge, h]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, he⟩
  · show pClock o c i P (t + 1) = pClock o c i P t + 1
    simp only [pClock, h]
  · rw [he]; exact hj
  · rw [he]
    show o.checkEdge c (P.ν t) j (c.st (P.ν (t + 1))) = true
    rw [hν, h3]; exact hce
  · rw [he]; exact hν

theorem lift_safety (hs : o.safeOK c = true) (hx : o.Exact)
    (h0 : ∃ k, k < o.inits.length ∧ P.ν 0 = c.ini k) :
    (o.lspec c).safety_stutter (lift o c i P) := by
  refine ⟨?_, always_action_iff.mpr fun t => ?_⟩
  · obtain ⟨k, hk, h0⟩ := h0
    obtain ⟨hlt, hst, hB⟩ := safe_init hs hk
    show o.concrete.init (c.st (P.ν 0)) ∧ P.ν 0 < c.size ∧ c.st (P.ν 0) = c.st (P.ν 0) ∧
      o.initB (c.rep (P.ν 0)) = true
    rw [h0]
    exact ⟨by rw [hst]; exact hx.inits_sound _ (List.getElem_mem _), hlt, rfl, hB⟩
  · cases h : P.ε t with
    | none => right; exact (lift_none P h).symm
    | some j => left; exact (lift_some P hs h).1

/-- A fair graph path lifts to a behavior whose helpful actions are fair: `path_fair`, the
    graph of pair `i` and `fgraph` having the same paths and helper labels. -/
theorem lift_fair (hx : o.Exact) (hf : P.Fair o.sf) (k : κ) :
    fairness (o.sf k) (o.H k) (fun t => (lift o c i P t).s) :=
  path_fair hx (c := c) ⟨P.ν, P.ε, P.start, P.step⟩ hf k

/-- A lifted `C i` step along the path is a flagged edge of the path. -/
theorem lift_C (hs : o.safeOK c = true) {t : Nat}
    (h : o.LC c i (lift o c i P t) (lift o c i P (t + 1))) :
    (o.graph c i).isC (P.ν t) (P.ε t) = true := by
  obtain ⟨hn, hfl⟩ := h
  cases he : P.ε t with
  | none =>
    have := lift_none P he
    have hcl := hn.1
    rw [this] at hcl
    omega
  | some j =>
    rw [(lift_some P hs he).2] at hfl
    exact hfl

end Lift

/-! ### Completeness against the concrete spec -/

/-- **A bad fair graph path is a fair concrete behavior that violates the lifted progress
    property.** Needs the exact tests, and the path to start at an initial node. -/
theorem bad_path_behavior (hs : o.safeOK c = true) (hx : o.Exact) (i : ι) (strong : Bool)
    (P : (o.graph c i).Path) (h0 : ∃ k, k < o.inits.length ∧ P.ν 0 = c.ini k)
    (hf : P.Fair o.sf) (d : Nat)
    (hbad : (∀ t, (o.graph c i).isC (P.ν (d + t)) (P.ε (d + t)) = false ∧
        (strong = true ∨ c.q i (P.ν (d + t)) = true)) ∧
      ∀ m, ∃ t, c.q i (P.ν (d + (m + t))) = true) :
    ∃ e' : exec (LSt σ), (o.lspec c).safety_stutter e' ∧
      o.concrete.toSpec.safety_stutter (fun t => (e' t).s) ∧
      (∀ k, fairness (o.sf k) (o.H k) (fun t => (e' t).s)) ∧ ¬ o.LProp c strong i e' := by
  have hsafe := lift_safety P hs hx h0
  refine ⟨lift o c i P, hsafe, lspec_concrete hs hx hsafe, lift_fair P hx hf, fun hp => ?_⟩
  have key : ¬ ∃ t, o.LC c i (lift o c i P (d + t)) (lift o c i P (d + t + 1)) := by
    rintro ⟨t, ht⟩
    have := lift_C P hs ht
    rw [(hbad.1 t).1] at this
    cases this
  cases strong with
  | true => exact key (hp d hbad.2)
  | false =>
    refine key (hp d fun m => ?_)
    rcases (hbad.1 m).2 with h | h
    · cases h
    · exact h

/-- **Completeness against the concrete spec.** Assume the safety part of the check
    passes, the tests are exact, and every certificate node is reachable from an initial
    node. If every fair behavior of the concrete spec, lifted to certificate nodes, has the
    lifted progress property of pair `i`, then a ranking for `i` passes the graph check. -/
theorem live_complete (hs : o.safeOK c = true) (hx : o.Exact) (i : ι) (strong : Bool)
    (hreach : ∀ n, n < c.size →
      (o.graph c i).Reach (fun n => ∃ k, k < o.inits.length ∧ n = c.ini k) n)
    (hprog : ∀ e' : exec (LSt σ), (o.lspec c).safety_stutter e' →
      o.concrete.toSpec.safety_stutter (fun t => (e' t).s) →
      (∀ k, fairness (o.sf k) (o.H k) (fun t => (e' t).s)) → o.LProp c strong i e') :
    ∃ lv : Nat → List (Level κ), (o.graph c i).check o.sf strong lv (c.size + 1) = true := by
  have hcl := safe_closed hs i
  refine LGraph.complete hcl o.sf strong fun P hf hbad => ?_
  obtain ⟨-, hext⟩ := (hreach _ P.start).extend hcl
  obtain ⟨P', d, hI, hP'⟩ := hext P rfl
  obtain ⟨e', h1, h2, h3, h4⟩ := bad_path_behavior hs hx i strong P' hI
    (LGraph.Path.fair_of_tail hP' hf) d
    ⟨fun t => by rw [(hP' t).1, (hP' t).2]; exact hbad.1 t,
     fun m => by
      obtain ⟨t, ht⟩ := hbad.2 m
      exact ⟨t, by rw [(hP' (m + t)).1]; exact ht⟩⟩
  exact h4 (hprog e' h1 h2 h3)

/-- **The node-level liveness check is exact for the lifted progress property.** -/
theorem live_iff (hs : o.safeOK c = true) (hx : o.Exact) (i : ι) (strong : Bool)
    (hreach : ∀ n, n < c.size →
      (o.graph c i).Reach (fun n => ∃ k, k < o.inits.length ∧ n = c.ini k) n) :
    (∃ lv depth, (o.graph c i).check o.sf strong lv depth = true) ↔
      ∀ e' : exec (LSt σ), (o.lspec c).safety_stutter e' →
        (∀ k, fairness (o.sf k) (o.H k) (fun t => (e' t).s)) → o.LProp c strong i e' :=
  ⟨fun ⟨_, _, hc⟩ e' he hf => live_sound hs i hc e' he hf,
   fun h => let ⟨lv, hc⟩ := live_complete hs hx i strong hreach fun e' he _ hf => h e' he hf
     ⟨lv, _, hc⟩⟩

end LiveOracle

end LeslieSim
