/-
Certified `Progress` and `SProgress` with weakly *and* strongly fair helpful actions.
Generalizes `Progress.lean` (one rank and one weakly fair helpful action per node) to a
lexicographic ranking: each certificate node carries a list of levels `(rank, helper)`.
The outer levels name strongly fair helpers that are enabled only somewhere in their
region; the last level names a helper enabled at the node itself (weakly or strongly
fair), or, for `SProgress`, marks a region without `Q` states. A list of length one with
a weakly fair helper is exactly the rule of `Progress.lean`.
Std only, Lean 4.36.
-/
import Cert.Progress

namespace LeslieSim

universe u v w x y

/-- `strong_fairness` or `weak_fairness`, selected by a flag. -/
@[reducible] def fairness {σ : Type u} (strong : Bool) (a : action σ) : pred σ :=
  bif strong then strong_fairness a else weak_fairness a

/-- Strong fairness implies weak fairness, so a strongly fair action may also be used
    where a weakly fair helper is expected. -/
theorem wf_of_sf {σ : Type u} {a : action σ} {e : exec σ} (h : strong_fairness a e) :
    weak_fairness a e :=
  wf_iff.mpr fun n hen => sf_iff.mp h n fun m => ⟨0, hen (m + 0)⟩

theorem progress_of_sprogress {σ : Type u} {Q : σ → Prop} {C : action σ} {e : exec σ}
    (h : SProgress Q C e) : Progress Q C e :=
  fun n hq => h n fun m => ⟨0, hq (m + 0)⟩

/-! ### Levels -/

/-- One level of a lexicographic ranking: a rank and a helpful action; `none` marks a
    region that contains no `Q` state (only meaningful for `SProgress`). -/
abbrev Level (κ : Type y) := Nat × Option κ

section Levels
variable {κ : Type y} [DecidableEq κ]

/-- Edge rule. Walk the two level lists from the outside in. While the levels agree, the
    step must not be a step of that level's helper. At the first disagreement the rank
    must drop strictly; deeper levels are then unconstrained. If either list ends first,
    the edge enters or leaves a sub-region and nothing more is required. `hb k` says the
    step may be a step of helper `k`. -/
def edgeLex (hb : κ → Bool) : List (Level κ) → List (Level κ) → Bool
  | [], _ => true
  | _ :: _, [] => true
  | a :: L, b :: L' =>
    if a = b then (match a.2 with | some k => !hb k | none => true) && edgeLex hb L L'
    else decide (b.1 < a.1)

/-- Node rule on a non-empty level list `a :: L`: every level but the last names a
    strongly fair helper; the last names a helper enabled here (`en`), or is `none` at a
    node that does not satisfy `Q` (`q = false`). -/
def lvOK (sf en : κ → Bool) (q : Bool) : Level κ → List (Level κ) → Bool
  | (_, some k), [] => en k
  | (_, none), [] => !q
  | (_, some k), b :: L => sf k && lvOK sf en q b L
  | (_, none), _ :: _ => false

def lvOKl (sf en : κ → Bool) (q : Bool) : List (Level κ) → Bool
  | [] => false
  | a :: L => lvOK sf en q a L

omit [DecidableEq κ] in
theorem lvOK_last {sf en : κ → Bool} {q : Bool} :
    ∀ (p : List (Level κ)) (a : Level κ), lvOKl sf en q (p ++ [a]) = true →
      match a.2 with
      | some k => en k = true
      | none => q = false
  | [], (r, some k), h => by simpa [lvOKl, lvOK] using h
  | [], (r, none), h => by simpa [lvOKl, lvOK] using h
  | [(r, some k)], a, h => by
    have : lvOKl sf en q ([] ++ [a]) = true := by
      simp only [lvOKl, List.cons_append, List.nil_append, lvOK, Bool.and_eq_true] at h ⊢
      exact h.2
    exact lvOK_last [] a this
  | [(r, none)], a, h => by simp [lvOKl, lvOK] at h
  | (r, some k) :: c :: p, a, h => by
    have : lvOKl sf en q ((c :: p) ++ [a]) = true := by
      simp only [lvOKl, List.cons_append, lvOK, Bool.and_eq_true] at h ⊢
      exact h.2
    exact lvOK_last (c :: p) a this
  | (r, none) :: c :: p, a, h => by simp [lvOKl, lvOK] at h

omit [DecidableEq κ] in
theorem lvOK_mid {sf en : κ → Bool} {q : Bool} :
    ∀ (p : List (Level κ)) (a b : Level κ) (x : List (Level κ)),
      lvOKl sf en q (p ++ a :: b :: x) = true → ∃ k, a.2 = some k ∧ sf k = true
  | [], (r, some k), b, x, h => by
    simp only [lvOKl, List.nil_append, lvOK, Bool.and_eq_true] at h
    exact ⟨k, rfl, h.1⟩
  | [], (r, none), b, x, h => by simp [lvOKl, lvOK] at h
  | [(r, some k)], a, b, x, h => by
    have : lvOKl sf en q ([] ++ a :: b :: x) = true := by
      simp only [lvOKl, List.cons_append, List.nil_append, lvOK, Bool.and_eq_true] at h ⊢
      exact h.2
    exact lvOK_mid [] a b x this
  | [(r, none)], a, b, x, h => by simp [lvOKl, lvOK] at h
  | (r, some k) :: c :: p, a, b, x, h => by
    have : lvOKl sf en q ((c :: p) ++ a :: b :: x) = true := by
      simp only [lvOKl, List.cons_append, lvOK, Bool.and_eq_true] at h ⊢
      exact h.2
    exact lvOK_mid (c :: p) a b x this
  | (r, none) :: c :: p, a, b, x, h => by simp [lvOKl, lvOK] at h

theorem lex_prefix {hb : κ → Bool} :
    ∀ (p : List (Level κ)) {x y : List (Level κ)}, edgeLex hb (p ++ x) (p ++ y) = true →
      (∀ r k, (r, some k) ∈ p → hb k = false) ∧ edgeLex hb x y = true
  | [], _, _, h => ⟨fun _ _ hm => (nomatch hm), by simpa using h⟩
  | a :: p, x, y, h => by
    simp only [List.cons_append, edgeLex, ite_true, Bool.and_eq_true] at h
    obtain ⟨ih1, ih2⟩ := lex_prefix p h.2
    refine ⟨fun r k hm => ?_, ih2⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · simpa using h.1
    · exact ih1 r k hm

theorem lex_head {hb : κ → Bool} {a b : Level κ} {x y : List (Level κ)}
    (h : edgeLex hb (a :: x) (b :: y) = true) : a = b ∨ b.1 < a.1 := by
  by_cases hab : a = b
  · exact Or.inl hab
  · simp only [edgeLex, hab, ite_false, decide_eq_true_eq] at h
    exact Or.inr h

/-- **Lexicographic progress, path form.** Along a behavior, from position `n` on, let
    `L t` be a level list satisfying the edge rule at every step and the node rule at
    every position, with lengths bounded. If every helper is fair as declared by `sf`,
    then `Q` does not hold infinitely often. -/
theorem lex_core {σ : Type u} {Q : σ → Prop} {H : κ → action σ} (sf : κ → Bool)
    (depth : Nat) (e : exec σ) (n : Nat) (L : Nat → List (Level κ))
    (hlen : ∀ t, (L t).length ≤ depth)
    (hstep : ∀ t, ∃ hb : κ → Bool, (∀ k, H k (e (n + t)) (e (n + t + 1)) → hb k = true) ∧
      edgeLex hb (L t) (L (t + 1)) = true)
    (hnode : ∀ t, ∃ (en : κ → Bool) (q : Bool), lvOKl sf en q (L t) = true ∧
      (∀ k, en k = true → enabled (H k) (e (n + t))) ∧ (Q (e (n + t)) → q = true))
    (hfair : ∀ k, fairness (sf k) (H k) e) :
    ¬ ∀ m, ∃ t, Q (e (n + (m + t))) := by
  intro hQ
  -- For every `d`, the first `d` levels are eventually constant.
  have P : ∀ d, ∃ m0 pre, List.length pre = d ∧ ∀ t, ∃ x, L (m0 + t) = pre ++ x := by
    intro d
    induction d with
    | zero => exact ⟨0, [], rfl, fun t => ⟨_, rfl⟩⟩
    | succ d ih =>
      obtain ⟨m0, pre, hlenp, hpre⟩ := ih
      by_cases hA : ∃ m1, ∀ t, ∃ a x, L (m0 + m1 + t) = pre ++ a :: x
      · -- Level `d` exists from some point on: its rank settles, and with it the level.
        obtain ⟨m1, hA⟩ := hA
        let ent := fun t => Classical.choose (hA t)
        have hent : ∀ t, ∃ x, L (m0 + m1 + t) = pre ++ ent t :: x :=
          fun t => Classical.choose_spec (hA t)
        have hs : ∀ t, ent (t + 1) = ent t ∨ (ent (t + 1)).1 < (ent t).1 := by
          intro t
          obtain ⟨x, hx⟩ := hent t
          obtain ⟨y, hy⟩ := hent (t + 1)
          obtain ⟨hb, -, hl⟩ := hstep (m0 + m1 + t)
          rw [hx, show m0 + m1 + t + 1 = m0 + m1 + (t + 1) by omega, hy] at hl
          rcases lex_head (lex_prefix pre hl).2 with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
        obtain ⟨m2, hc⟩ := eventually_const (f := fun t => (ent t).1) (fun t => by
          rcases hs t with h | h
          · show (ent (t + 1)).1 ≤ (ent t).1; rw [h]; exact Nat.le_refl _
          · exact Nat.le_of_lt h)
        have hconst : ∀ dd, ent (m2 + dd) = ent m2 := by
          intro dd
          induction dd with
          | zero => rfl
          | succ dd ih =>
            rcases hs (m2 + dd) with h | h
            · rw [← ih]; exact h
            · have h1 := hc (dd + 1)
              have h2 := hc dd
              simp only [← Nat.add_assoc] at h1 h2
              omega
        refine ⟨m0 + m1 + m2, pre ++ [ent m2], by simp [hlenp], fun t => ?_⟩
        obtain ⟨x, hx⟩ := hent (m2 + t)
        rw [hconst t, ← Nat.add_assoc] at hx
        exact ⟨x, by simpa using hx⟩
      · -- Level `d - 1` is the last one infinitely often: its helper must fire.
        exfalso
        have hB : ∀ m1, ∃ t, L (m0 + m1 + t) = pre := by
          intro m1
          apply Classical.byContradiction
          intro hno
          apply hA
          refine ⟨m1, fun t => ?_⟩
          obtain ⟨x, hx⟩ := hpre (m1 + t)
          rw [← Nat.add_assoc] at hx
          cases x with
          | nil => exact absurd ⟨t, by simpa using hx⟩ hno
          | cons a x => exact ⟨a, x, hx⟩
        obtain ⟨t0, ht0⟩ := hB 0
        obtain ⟨en0, q0, hok0, -, -⟩ := hnode (m0 + 0 + t0)
        rw [ht0] at hok0
        have hne : pre ≠ [] := by
          rintro rfl; simp [lvOKl] at hok0
        obtain ⟨p, a, rfl⟩ : ∃ p a, pre = p ++ [a] :=
          ⟨pre.dropLast, pre.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
        -- A step of the helper at the last settled level is ruled out by the edge rule.
        have noH : ∀ k, a.2 = some k → ∀ t,
            ¬ H k (e (n + (m0 + t))) (e (n + (m0 + t) + 1)) := by
          intro k hk t hH
          obtain ⟨hb, hbc, hl⟩ := hstep (m0 + t)
          obtain ⟨x, hx⟩ := hpre t
          obtain ⟨y, hy⟩ := hpre (t + 1)
          rw [hx, show m0 + t + 1 = m0 + (t + 1) by omega, hy] at hl
          have := (lex_prefix (p ++ [a]) hl).1 a.1 k (by rw [← hk]; simp)
          rw [hbc k hH] at this
          exact absurd this (by decide)
        -- If that level cannot have sub-levels, the list is exactly `p ++ [a]` throughout.
        have exact_of : (∀ k, a.2 = some k → sf k = false) →
            ∀ t, L (m0 + t) = p ++ [a] := by
          intro hns t
          obtain ⟨x, hx⟩ := hpre t
          cases x with
          | nil => simpa using hx
          | cons b x =>
            obtain ⟨en, q, hok, -, -⟩ := hnode (m0 + t)
            rw [hx, List.append_assoc] at hok
            obtain ⟨k, hk, hsf⟩ := lvOK_mid p a b x hok
            rw [hns k hk] at hsf
            exact absurd hsf (by decide)
        cases ha : a.2 with
        | none =>
          have hex := exact_of (fun k hk => by rw [ha] at hk; cases hk)
          obtain ⟨t, hq⟩ := hQ m0
          obtain ⟨en, q, hok, -, hqq⟩ := hnode (m0 + t)
          rw [hex t] at hok
          have := lvOK_last p a hok
          rw [ha] at this
          have h2 := hqq hq
          rw [this] at h2
          cases h2
        | some k =>
          have hen_at : ∀ t, L (m0 + t) = p ++ [a] → enabled (H k) (e (n + (m0 + t))) := by
            intro t ht
            obtain ⟨en, q, hok, hen, -⟩ := hnode (m0 + t)
            rw [ht] at hok
            have := lvOK_last p a hok
            rw [ha] at this
            exact hen k this
          have hf := hfair k
          cases hsf : sf k with
          | true =>
            rw [hsf] at hf
            have hf : strong_fairness (H k) e := hf
            obtain ⟨t, ht⟩ := sf_iff.mp hf (n + m0) (fun m => by
              obtain ⟨t, ht⟩ := hB m
              rw [Nat.add_assoc] at ht
              exact ⟨t, by simpa [Nat.add_assoc] using hen_at (m + t) ht⟩)
            exact noH k ha t (by simpa [Nat.add_assoc] using ht)
          | false =>
            rw [hsf] at hf
            have hf : weak_fairness (H k) e := hf
            have hex := exact_of (fun k' hk' => by
              rw [ha] at hk'; cases hk'; exact hsf)
            obtain ⟨t, ht⟩ := wf_iff.mp hf (n + m0) (fun m => by
              simpa [Nat.add_assoc] using hen_at m (hex m))
            exact noH k ha t (by simpa [Nat.add_assoc] using ht)
  obtain ⟨m0, pre, hl, hp⟩ := P (depth + 1)
  obtain ⟨x, hx⟩ := hp 0
  have := hlen (m0 + 0)
  rw [hx] at this
  simp at this
  omega

end Levels
/-! ### The certificate check -/

/-- Emitted per certificate node: its level list, outermost level first, and a bound on
    the list lengths. -/
structure LexRanking (κ : Type y) where
  depth : Nat
  lv : Nat → List (Level κ)

variable {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x} {κ : Type y}
  [DecidableEq σ] [DecidableEq τ] [DecidableEq O] [DecidableEq κ]
  {Q : σ → Prop} {C : action σ}

/-- Edge check. `C` steps are exempt. With `strong = false` (for `Progress`) only edges
    between `Q` states are constrained; with `strong = true` (for `SProgress`) all are. -/
def ProgressOracle.lexEdgeOK (p : ProgressOracle κ Q C) (c : Cert σ τ ι) (strong : Bool)
    (rk : LexRanking κ) (n j : Nat) (s' : σ) : Bool :=
  let t := c.tgt n j
  decide (t < c.size) && decide (c.st t = s') &&
  (p.CB (c.st n) s' || (!strong && !(p.QB (c.st n) && p.QB s')) ||
    edgeLex (fun k => p.HB k (c.st n) s') (rk.lv n) (rk.lv t))

/-- Node check: bounded length, the node rule `lvOKl`, and the edge rule for the stutter
    step (unless the stutter is a `C` step), so no helper can be satisfied by stuttering.
    With `strong = false` only `Q` nodes are checked. `sf k` declares helper `k` strongly
    fair; only such helpers may stand at an outer level. -/
def ProgressOracle.lexNodeOK (p : ProgressOracle κ Q C) (c : Cert σ τ ι) (sf : κ → Bool)
    (strong : Bool) (rk : LexRanking κ) (n : Nat) : Bool :=
  let s := c.st n
  !(strong || p.QB s) ||
    (decide ((rk.lv n).length ≤ rk.depth) &&
     lvOKl sf (fun k => p.HenB k s) (p.QB s) (rk.lv n) &&
     (p.CB s s || edgeLex (fun k => p.HB k s s) (rk.lv n) (rk.lv n)))

def ProgressOracle.lexCheckNode (p : ProgressOracle κ Q C) (o : CertOracle σ τ O ι)
    (c : Cert σ τ ι) (sf : κ → Bool) (strong : Bool) (rk : LexRanking κ) (n : Nat) : Bool :=
  p.lexNodeOK c sf strong rk n && allIdx (p.lexEdgeOK c strong rk n) (o.succ (c.st n)) 0

def ProgressOracle.lexCheck (p : ProgressOracle κ Q C) (o : CertOracle σ τ O ι)
    (c : Cert σ τ ι) (sf : κ → Bool) (strong : Bool) (rk : LexRanking κ) : Bool :=
  (List.range c.size).all (p.lexCheckNode o c sf strong rk)

/-- Nodes `lo … lo+len-1` pass; chunks assemble with `lexCheck_intro`, as for
    `CertOracle.checkRange`. -/
def ProgressOracle.lexCheckRange (p : ProgressOracle κ Q C) (o : CertOracle σ τ O ι)
    (c : Cert σ τ ι) (sf : κ → Bool) (strong : Bool) (rk : LexRanking κ) (lo len : Nat) :
    Bool :=
  (List.range len).all (fun d => p.lexCheckNode o c sf strong rk (lo + d))

omit [DecidableEq τ] [DecidableEq O] in
theorem ProgressOracle.lexCheckRange_sound {p : ProgressOracle κ Q C}
    {o : CertOracle σ τ O ι} {c : Cert σ τ ι} {sf : κ → Bool} {strong : Bool}
    {rk : LexRanking κ} {lo len : Nat} (h : p.lexCheckRange o c sf strong rk lo len = true)
    {n : Nat} (h1 : lo ≤ n) (h2 : n < lo + len) : p.lexCheckNode o c sf strong rk n = true := by
  simp only [ProgressOracle.lexCheckRange, List.all_eq_true, List.mem_range] at h
  have := h (n - lo) (by omega)
  rwa [show lo + (n - lo) = n by omega] at this

omit [DecidableEq τ] [DecidableEq O] in
theorem ProgressOracle.lexCheck_intro {p : ProgressOracle κ Q C} {o : CertOracle σ τ O ι}
    {c : Cert σ τ ι} {sf : κ → Bool} {strong : Bool} {rk : LexRanking κ}
    (hn : ∀ n, n < c.size → p.lexCheckNode o c sf strong rk n = true) :
    p.lexCheck o c sf strong rk = true := by
  simp only [ProgressOracle.lexCheck, List.all_eq_true, List.mem_range]
  exact hn

/-- Common core of `lex_progress` and `lex_sprogress`: from position `n` on, with no `C`
    step and every position covered by the check, `Q` cannot hold infinitely often. -/
theorem ProgressOracle.lex_noQ (p : ProgressOracle κ Q C) {o : CertOracle σ τ O ι}
    {c : Cert σ τ ι} {sf : κ → Bool} {strong : Bool} {rk : LexRanking κ}
    (h : o.check c = true) (hp : p.lexCheck o c sf strong rk = true) {e : exec σ}
    (he : o.concrete.safety_stutter e) (hfair : ∀ k, fairness (sf k) (p.H k) e) (n : Nat)
    (hnoC : ∀ t, ¬ C (e (n + t)) (e (n + t + 1)))
    (hact : ∀ t, strong = true ∨ p.QB (e (n + t)) = true) :
    ¬ ∀ m, ∃ t, Q (e (n + (m + t))) := by
  simp only [ProgressOracle.lexCheck, ProgressOracle.lexCheckNode, List.all_eq_true,
    List.mem_range, Bool.and_eq_true] at hp
  obtain ⟨ν, hν, hmove⟩ := o.nodePath h (p.lexEdgeOK c strong rk) (fun n hn => (hp n hn).2)
    (fun n j s' hj => by
      simp only [ProgressOracle.lexEdgeOK, Bool.and_eq_true, decide_eq_true_eq] at hj
      exact hj.1) he
  have hCB : ∀ t, p.CB (e (n + t)) (e (n + t + 1)) = false := fun t => by
    cases hb : p.CB (e (n + t)) (e (n + t + 1))
    · rfl
    · exact absurd (p.CB_sound _ _ hb) (hnoC t)
  -- The node check at position `n + t`, with its guard discharged.
  have hnd : ∀ t, (rk.lv (ν (n + t))).length ≤ rk.depth ∧
      lvOKl sf (fun k => p.HenB k (e (n + t))) (p.QB (e (n + t))) (rk.lv (ν (n + t))) = true ∧
      (p.CB (e (n + t)) (e (n + t)) = true ∨
        edgeLex (fun k => p.HB k (e (n + t)) (e (n + t))) (rk.lv (ν (n + t)))
          (rk.lv (ν (n + t))) = true) := by
    intro t
    have hnode := (hp (ν (n + t)) (hν (n + t)).1).1
    simp only [ProgressOracle.lexNodeOK, (hν (n + t)).2, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq] at hnode
    rcases hnode with ⟨hs, hq⟩ | hnode
    · rcases hact t with h1 | h1
      · rw [h1] at hs; cases hs
      · rw [h1] at hq; cases hq
    · exact ⟨hnode.1.1, hnode.1.2, hnode.2⟩
  refine lex_core (Q := Q) (H := p.H) sf rk.depth e n (fun t => rk.lv (ν (n + t)))
    (fun t => (hnd t).1) (fun t => ?_) (fun t => ?_) hfair
  · have hs := (hν (n + t)).2
    rcases hmove (n + t) with ⟨j, hj, hnx⟩ | ⟨heq, hnx⟩
    · refine ⟨fun k => p.HB k (e (n + t)) (e (n + t + 1)),
        fun k hk => p.HB_complete _ _ _ hk, ?_⟩
      simp only [ProgressOracle.lexEdgeOK, hs, hCB t, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.and_eq_false_iff, Bool.false_or, decide_eq_true_eq] at hj
      show edgeLex _ (rk.lv (ν (n + t))) (rk.lv (ν (n + t + 1))) = true
      rw [hnx]
      rcases hj.2 with ⟨hs', hq⟩ | hl
      · exfalso
        rcases hact t with h1 | h1
        · rw [h1] at hs'; cases hs'
        · rcases hq with hq | hq
          · rw [h1] at hq; cases hq
          · rcases hact (t + 1) with h2 | h2
            · rw [h2] at hs'; cases hs'
            · rw [show n + (t + 1) = n + t + 1 from rfl, hq] at h2; cases h2
      · exact hl
    · refine ⟨fun k => p.HB k (e (n + t)) (e (n + t)),
        fun k hk => p.HB_complete _ _ _ (by rwa [heq] at hk), ?_⟩
      show edgeLex _ (rk.lv (ν (n + t))) (rk.lv (ν (n + t + 1))) = true
      rw [hnx]
      rcases (hnd t).2.2 with hc | hl
      · have := hCB t
        rw [heq, hc] at this; cases this
      · exact hl
  · exact ⟨fun k => p.HenB k (e (n + t)), p.QB (e (n + t)), (hnd t).2.1,
      fun k hk => p.HenB_sound _ _ hk, fun hq => p.QB_complete _ hq⟩

/-- **Certified progress, weakly and strongly fair helpers.** -/
theorem ProgressOracle.lex_progress (p : ProgressOracle κ Q C) {o : CertOracle σ τ O ι}
    {c : Cert σ τ ι} {sf : κ → Bool} {rk : LexRanking κ} (h : o.check c = true)
    (hp : p.lexCheck o c sf false rk = true) {e : exec σ}
    (he : o.concrete.safety_stutter e) (hfair : ∀ k, fairness (sf k) (p.H k) e) :
    Progress Q C e := by
  intro n hQ
  refine Classical.byContradiction fun hno => ?_
  exact p.lex_noQ h hp he hfair n (fun t hc => hno ⟨t, hc⟩)
    (fun t => Or.inr (p.QB_complete _ (hQ t))) (fun m => ⟨0, hQ (m + 0)⟩)

/-- **Certified strong progress**: `Q` infinitely often forces a `C` step. This is the
    premise of abstract *strong* fairness. -/
theorem ProgressOracle.lex_sprogress (p : ProgressOracle κ Q C) {o : CertOracle σ τ O ι}
    {c : Cert σ τ ι} {sf : κ → Bool} {rk : LexRanking κ} (h : o.check c = true)
    (hp : p.lexCheck o c sf true rk = true) {e : exec σ}
    (he : o.concrete.safety_stutter e) (hfair : ∀ k, fairness (sf k) (p.H k) e) :
    SProgress Q C e := by
  intro n hQ
  refine Classical.byContradiction fun hno => ?_
  exact p.lex_noQ h hp he hfair n (fun t hc => hno ⟨t, hc⟩) (fun _ => Or.inl rfl) hQ

/-- **Certificate soundness with certified liveness.** For the fairness pairs in `W`
    (resp. `S`) a passing weak (resp. strong) lexicographic check turns concrete fairness
    of the helpful actions into abstract weak (resp. strong) fairness of `A i`. No
    `Progress` or `SProgress` premise remains. -/
theorem CertOracle.refines_live (o : CertOracle σ τ O ι) (c : Cert σ τ ι)
    (h : o.check c = true) (hi : o.checkIrrefl c = true) (sf : κ → Bool)
    (po : ∀ i, ProgressOracle κ (o.Q i) (o.C i)) (W S : ι → Prop)
    (rkW rkS : ι → LexRanking κ)
    (hW : ∀ i, W i → (po i).lexCheck o c sf false (rkW i) = true)
    (hS : ∀ i, S i → (po i).lexCheck o c sf true (rkS i) = true)
    (e : exec σ) (he : o.concrete.safety_stutter e)
    (hfair : ∀ i k, fairness (sf k) ((po i).H k) e) :
    ∃ ea, o.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) ∧
        (∀ k, c.R (e k) (ea (f k))) ∧
        (∀ i, W i → weak_fairness (o.A i) ea) ∧
        (∀ i, S i → strong_fairness (o.A i) ea) := by
  obtain ⟨ea, hs, f, hx, hR, hw, hsf⟩ := o.refines_stutter c h hi e he
  exact ⟨ea, hs, f, hx, hR,
    fun i hi' => hw i ((po i).lex_progress h (hW i hi') he (hfair i)),
    fun i hi' => hsf i ((po i).lex_sprogress h (hS i hi') he (hfair i))⟩

/-! ### Spec-level statement -/

/-- `Init ∧ □[Next]_vars ∧ ∀ a ∈ fair, WF(a)`: the behaviors of a spec with its
    (weak) fairness list. -/
def Spec.fair_stutter {σ : Type u} (spec : Spec σ) : pred σ :=
  fun e => spec.safety_stutter e ∧ ∀ a, a ∈ spec.fair → weak_fairness a e

/-- **End-to-end refinement of fair specs.** If the helpful actions are fair actions of
    the concrete spec and every fair action of the abstract spec is some `A i`, every
    fair concrete behavior has a fair abstract behavior with the same observations up to
    stuttering. `Q`, `C`, ranks and helpers no longer occur in the statement. -/
theorem CertOracle.refines_spec (o : CertOracle σ τ O ι) (c : Cert σ τ ι)
    (h : o.check c = true) (hi : o.checkIrrefl c = true)
    (po : ∀ i, ProgressOracle κ (o.Q i) (o.C i)) (rk : ι → LexRanking κ)
    (hp : ∀ i, (po i).lexCheck o c (fun _ => false) false (rk i) = true)
    (hH : ∀ i k, (po i).H k ∈ o.concrete.fair)
    (hA : ∀ a, a ∈ o.abstract.fair → ∃ i, o.A i = a)
    (e : exec σ) (he : o.concrete.fair_stutter e) :
    ∃ ea, o.abstract.fair_stutter ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) := by
  obtain ⟨ea, hs, f, hx, -, hw, -⟩ :=
    o.refines_live c h hi (fun _ => false) po (fun _ => True) (fun _ => False) rk rk
      (fun i _ => hp i) (fun _ hf => hf.elim) e he.1 (fun i k => he.2 _ (hH i k))
  refine ⟨ea, ⟨hs, fun a ha => ?_⟩, f, hx⟩
  obtain ⟨i, rfl⟩ := hA a ha
  exact hw i trivial

/-! ### Example: a strongly fair helper that is enabled only intermittently

State `(b, done)`. `toggle` flips `b` while not done; `finish` sets `done` and needs
`b`. The abstract spec sets `done` under fairness, so `Q := ¬ done`, weaker than
`enabled finish`. Weak fairness of `finish` is not enough (toggling disables it again);
strong fairness of `finish` with weak fairness of `toggle` is. The ranking has `finish`
at the outer level and, where `finish` is disabled, `toggle` below it. -/

def sfc : Spec (Bool × Bool) where
  init := fun s => s = (false, false)
  next := fun s s' => (s.2 = false ∧ s' = (!s.1, false)) ∨
    (s.1 = true ∧ s.2 = false ∧ s' = (true, true))

def toggle : action (Bool × Bool) := fun s s' => s.2 = false ∧ s' = (!s.1, false)
def finish : action (Bool × Bool) := fun s s' => s.1 = true ∧ s.2 = false ∧ s' = (true, true)

def sfa : Spec Bool where
  init := fun a => a = false
  next := fun a a' => a = false ∧ a' = true

def sfOracle : CertOracle (Bool × Bool) Bool Bool Unit where
  concrete := sfc
  abstract := sfa
  obs_c := fun s => s.2
  obs_a := fun a => a
  C := fun _ => finish
  A := fun _ => sfa.next
  Q := fun _ s => s.2 = false
  inits := [(false, false)]
  inits_complete := fun s h => by simp [sfc] at h; simp [h]
  succ := fun s => if s.2 then [] else if s.1 then [(false, false), (true, true)]
    else [(true, false)]
  succ_complete := fun s s' h => by
    obtain ⟨b, d⟩ := s
    rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
    · simp only at h1; subst h1; cases b <;> simp
    · simp only at h1 h2; subst h1; subst h2; simp
  initB := fun a => !a
  initB_sound := fun a h => by simpa [sfa] using h
  nextB := fun a b => !a && b
  nextB_sound := fun a b h => by simpa [sfa] using h
  idx := [()]
  idx_complete := fun i => by simp
  CB := fun _ s s' => s.1 && !s.2 && s' == (true, true)
  CB_complete := fun _ s s' h => by obtain ⟨h1, h2, rfl⟩ := h; simp [h1, h2]
  AB := fun _ a b => !a && b
  AB_sound := fun _ a b h => by simpa [sfa] using h
  enB := fun _ a => !a
  enB_complete := fun _ a h => by obtain ⟨_, h1, _⟩ := h; simp [h1]
  QB := fun _ s => !s.2
  QB_sound := fun _ s h => by simpa using h

/-- Nodes: `0 = (false, false)`, `1 = (true, false)`, `2 = (true, true)`. -/
def sfCert : Cert (Bool × Bool) Bool Unit where
  size := 3
  st := fun n => match n with
    | 0 => (false, false)
    | 1 => (true, false)
    | _ => (true, true)
  rep := fun n => match n with
    | 0 => false
    | 1 => false
    | _ => true
  ini := fun _ => 0
  tgt := fun n k => match n, k with
    | 0, _ => 1
    | 1, 0 => 0
    | _, _ => 2
  seg := fun n k => match n, k with
    | 1, 1 => [false, true]
    | 2, _ => [true, true]
    | _, _ => [false, false]
  wit := fun _ _ _ => 0

theorem sf_check : sfOracle.check sfCert = true := by decide
theorem sf_irrefl : sfOracle.checkIrrefl sfCert = true := by decide

/-- Helper `true` is `finish`, helper `false` is `toggle`. -/
def sfProgress : ProgressOracle Bool (fun s : Bool × Bool => s.2 = false) finish where
  H := fun k => if k then finish else toggle
  QB := fun s => !s.2
  QB_complete := fun s h => by simp [h]
  CB := fun s s' => s.1 && !s.2 && s' == (true, true)
  CB_sound := fun s s' h => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  HB := fun k s s' => if k then s.1 && !s.2 && s' == (true, true)
    else !s.2 && s' == (!s.1, false)
  HB_complete := fun k s s' h => by
    cases k
    · obtain ⟨h1, rfl⟩ := h; simp [h1]
    · obtain ⟨h1, h2, rfl⟩ := h; simp [h1, h2]
  HenB := fun k s => if k then s.1 && !s.2 else !s.2
  HenB_sound := fun k s h => by
    cases k
    · exact ⟨(!s.1, false), by simpa using h, rfl⟩
    · simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨(true, true), h.1, h.2, rfl⟩

/-- `finish` is strongly fair, `toggle` weakly fair. -/
def sfStrong : Bool → Bool := fun k => k

def sfRanking : LexRanking Bool where
  depth := 2
  lv := fun n => match n with
    | 0 => [(0, some true), (0, some false)]
    | 1 => [(0, some true)]
    | _ => [(0, none)]

theorem sf_weak_check : sfProgress.lexCheck sfOracle sfCert sfStrong false sfRanking = true := by
  decide

theorem sf_strong_check : sfProgress.lexCheck sfOracle sfCert sfStrong true sfRanking = true := by
  decide

/-- The check is not vacuous: with `finish` only weakly fair the same ranking is
    rejected, as it must be (toggling forever is then a fair behavior). -/
theorem sf_needs_strong :
    sfProgress.lexCheck sfOracle sfCert (fun _ => false) false sfRanking = false := by
  decide

/-- Concrete `SF(finish) ∧ WF(toggle)` gives abstract `WF` and `SF` of the abstract
    action; neither `finish` nor `toggle` is continuously enabled-and-helpful alone. -/
theorem sf_refines (e : exec (Bool × Bool)) (he : sfc.safety_stutter e)
    (hfin : strong_fairness finish e) (htog : weak_fairness toggle e) :
    ∃ ea, sfa.safety_stutter ea ∧ weak_fairness sfa.next ea ∧ strong_fairness sfa.next ea := by
  obtain ⟨ea, hs, _, _, _, hw, hsf⟩ :=
    sfOracle.refines_live sfCert sf_check sf_irrefl sfStrong (fun _ => sfProgress)
      (fun _ => True) (fun _ => True) (fun _ => sfRanking) (fun _ => sfRanking)
      (fun _ _ => sf_weak_check) (fun _ _ => sf_strong_check) e he
      (fun _ k => by cases k <;> assumption)
  exact ⟨ea, hs, hw () trivial, hsf () trivial⟩

/-- The flat rule of `Progress.lean` as a one-level lexicographic ranking: `tp3` again. -/
def tp3Lex : LexRanking Bool where
  depth := 1
  lv := fun n => [(if n % 2 == 1 then 0 else 1, some (n % 2 == 1))]

theorem tp3_lex_check :
    tp3Progress.lexCheck tp3Oracle tp3Cert (fun _ => false) false tp3Lex = true := by decide

/-- A large check split into chunks and reassembled. -/
theorem tp3_lex_check_chunked :
    tp3Progress.lexCheck tp3Oracle tp3Cert (fun _ => false) false tp3Lex = true := by
  have h1 : tp3Progress.lexCheckRange tp3Oracle tp3Cert (fun _ => false) false tp3Lex 0 3
      = true := by decide
  have h2 : tp3Progress.lexCheckRange tp3Oracle tp3Cert (fun _ => false) false tp3Lex 3 3
      = true := by decide
  refine ProgressOracle.lexCheck_intro fun n hn => ?_
  rcases Nat.lt_or_ge n 3 with h | h
  · exact ProgressOracle.lexCheckRange_sound h1 (Nat.zero_le _) (by omega)
  · exact ProgressOracle.lexCheckRange_sound h2 h (by have : n < 6 := hn; omega)

/-- End-to-end on specs with fairness lists: `tp3` with `WF(flip3) ∧ WF(incr3)` refines
    `tick3` with `WF(⟨tick⟩_id)`. -/
def tp3Fair : Spec (Nat × Bool) := { tp3 with fair := [flip3, incr3] }
def tick3Fair : Spec Nat := { tick3 with fair := [angle tick3.next id] }

theorem tp3_refines_spec (e : exec (Nat × Bool)) (he : tp3Fair.fair_stutter e) :
    ∃ ea, tick3Fair.fair_stutter ea ∧
      ∃ f, StutterExpands f (fun n => ea n) (fun k => (e k).1) :=
  CertOracle.refines_spec { tp3Oracle with concrete := tp3Fair, abstract := tick3Fair }
    tp3Cert tp3_check tp3_irrefl (fun _ => tp3Progress) (fun _ => tp3Lex)
    (fun _ => tp3_lex_check) (fun _ k => by cases k <;> simp [tp3Fair, tp3Progress])
    (fun a ha => ⟨(), by
      have : a = angle tick3.next id := by simpa [tick3Fair] using ha
      exact this.symm⟩) e he

end LeslieSim
