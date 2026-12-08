/-
Liveness certificates on the certificate graph: the lexicographic ranking rule of
`ProgressLex.lean` restated on a finite labelled graph (nodes, edges, per-node `Q`,
per-edge `C` flags, helper enabledness and helper steps), its soundness for fair paths,
and its completeness: if no fair path of the graph violates progress, a ranking that
passes the check exists. Std only, Lean 4.36.
-/
import Cert.ProgressLex

namespace LeslieSim

universe u v w x y

/-- Weak (`false`) or strong (`true`) fairness of a helper, stated on time indices:
    `ena t`, the helper is enabled at time `t`; `took t`, step `t` is a helper step. -/
def FairT (strong : Bool) (ena took : Nat → Prop) : Prop :=
  match strong with
  | true => ∀ N, (∀ m, ∃ t, ena (N + (m + t))) → ∃ t, took (N + t)
  | false => ∀ N, (∀ m, ena (N + m)) → ∃ t, took (N + t)

section Core
variable {κ : Type y} [DecidableEq κ]

/-- `lex_core` with enabledness and helper steps abstracted to time-indexed predicates. -/
theorem lex_core_t (sf : κ → Bool) (depth : Nat) (took ena : κ → Nat → Prop)
    (qq : Nat → Prop) (n : Nat) (L : Nat → List (Level κ))
    (hlen : ∀ t, (L t).length ≤ depth)
    (hstep : ∀ t, ∃ hb : κ → Bool, (∀ k, took k (n + t) → hb k = true) ∧
      edgeLex hb (L t) (L (t + 1)) = true)
    (hnode : ∀ t, ∃ (en : κ → Bool) (q : Bool), lvOKl sf en q (L t) = true ∧
      (∀ k, en k = true → ena k (n + t)) ∧ (qq (n + t) → q = true))
    (hfair : ∀ k, FairT (sf k) (ena k) (took k)) :
    ¬ ∀ m, ∃ t, qq (n + (m + t)) := by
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
            ¬ took k (n + (m0 + t)) := by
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
          have hen_at : ∀ t, L (m0 + t) = p ++ [a] → ena k (n + (m0 + t)) := by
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
            have hf : ∀ N, (∀ m, ∃ t, ena k (N + (m + t))) → ∃ t, took k (N + t) := hf
            obtain ⟨t, ht⟩ := hf (n + m0) (fun m => by
              obtain ⟨t, ht⟩ := hB m
              rw [Nat.add_assoc] at ht
              exact ⟨t, by simpa [Nat.add_assoc] using hen_at (m + t) ht⟩)
            exact noH k ha t (by simpa [Nat.add_assoc] using ht)
          | false =>
            rw [hsf] at hf
            have hf : ∀ N, (∀ m, ena k (N + m)) → ∃ t, took k (N + t) := hf
            have hex := exact_of (fun k' hk' => by
              rw [ha] at hk'; cases hk'; exact hsf)
            obtain ⟨t, ht⟩ := hf (n + m0) (fun m => by
              simpa [Nat.add_assoc] using hen_at m (hex m))
            exact noH k ha t (by simpa [Nat.add_assoc] using ht)
  obtain ⟨m0, pre, hl, hp⟩ := P (depth + 1)
  obtain ⟨x, hx⟩ := hp 0
  have := hlen (m0 + 0)
  rw [hx] at this
  simp at this
  omega

/-- Fable's `lex_core` is the instance on a behavior. -/
theorem lex_core' {σ : Type u} {Q : σ → Prop} {H : κ → action σ} (sf : κ → Bool)
    (depth : Nat) (e : exec σ) (n : Nat) (L : Nat → List (Level κ))
    (hlen : ∀ t, (L t).length ≤ depth)
    (hstep : ∀ t, ∃ hb : κ → Bool, (∀ k, H k (e (n + t)) (e (n + t + 1)) → hb k = true) ∧
      edgeLex hb (L t) (L (t + 1)) = true)
    (hnode : ∀ t, ∃ (en : κ → Bool) (q : Bool), lvOKl sf en q (L t) = true ∧
      (∀ k, en k = true → enabled (H k) (e (n + t))) ∧ (Q (e (n + t)) → q = true))
    (hfair : ∀ k, fairness (sf k) (H k) e) :
    ¬ ∀ m, ∃ t, Q (e (n + (m + t))) :=
  lex_core_t sf depth (fun k t => H k (e t) (e (t + 1))) (fun k t => enabled (H k) (e t))
    (fun t => Q (e t)) n L hlen hstep hnode (fun k => by
      have hf := hfair k
      cases hsf : sf k with
      | true => rw [hsf] at hf; exact sf_iff.mp hf
      | false => rw [hsf] at hf; exact wf_iff.mp hf)

end Core

/-! ### The labelled certificate graph -/

/-- What the liveness check sees: nodes `0 … size-1`; node `n` has edges `j < deg n` to
    `tgt n j`; `q n` is the fairness condition `Q` at the node; `flag n j` marks a `C` edge
    (it carries the abstract step); `en k n`, helper `k` is enabled at `n`; `hb k n j`, edge
    `j` may be a step of helper `k`; `hs k n`, a stutter at `n` may be a step of `k`. -/
structure LGraph (κ : Type y) where
  size : Nat
  deg : Nat → Nat
  tgt : Nat → Nat → Nat
  q : Nat → Bool
  flag : Nat → Nat → Bool
  en : κ → Nat → Bool
  hb : κ → Nat → Nat → Bool
  hs : κ → Nat → Bool

section Graph
variable {κ : Type y} (G : LGraph κ)

/-- Edges stay inside the graph. -/
def LGraph.Closed : Prop := ∀ n, n < G.size → ∀ j, j < G.deg n → G.tgt n j < G.size

/-- A step from `n`: a stutter (`none`) or edge `j`. -/
def LGraph.Step (n : Nat) : Option Nat → Nat → Prop
  | none, n' => n' = n
  | some j, n' => j < G.deg n ∧ n' = G.tgt n j

def LGraph.isH (k : κ) (n : Nat) : Option Nat → Bool
  | none => G.hs k n
  | some j => G.hb k n j

def LGraph.isC (n : Nat) : Option Nat → Bool
  | none => false
  | some j => G.flag n j

/-- An infinite path of the graph, with the step taken at each position. -/
structure LGraph.Path where
  ν : Nat → Nat
  ε : Nat → Option Nat
  start : ν 0 < G.size
  step : ∀ t, G.Step (ν t) (ε t) (ν (t + 1))

/-- Each helper `k` is weakly or strongly fair (per `sf k`) along the path. -/
def LGraph.Path.Fair {G : LGraph κ} (P : G.Path) (sf : κ → Bool) : Prop :=
  ∀ k, FairT (sf k) (fun t => G.en k (P.ν t) = true) (fun t => G.isH k (P.ν t) (P.ε t) = true)

theorem LGraph.Path.lt {G : LGraph κ} (hG : G.Closed) (P : G.Path) : ∀ t, P.ν t < G.size
  | 0 => P.start
  | t + 1 => by
    have h := P.step t
    have ih := LGraph.Path.lt hG P t
    revert h
    cases P.ε t with
    | none => intro h; rw [h]; exact ih
    | some j => intro h; rw [h.2]; exact hG _ ih _ h.1

variable [DecidableEq κ]

/-- Node rule; with `strong = false` only `Q` nodes are checked. The stutter is checked as
    an edge (never a `C` step). -/
def LGraph.nodeOK (sf : κ → Bool) (strong : Bool) (lv : Nat → List (Level κ))
    (depth n : Nat) : Bool :=
  !(strong || G.q n) ||
    (decide ((lv n).length ≤ depth) && lvOKl sf (fun k => G.en k n) (G.q n) (lv n) &&
     edgeLex (fun k => G.hs k n) (lv n) (lv n))

/-- Edge rule: `C` edges are exempt; with `strong = false`, so are edges that leave or
    enter a non-`Q` node. -/
def LGraph.edgeOK (strong : Bool) (lv : Nat → List (Level κ)) (n j : Nat) : Bool :=
  G.flag n j || (!strong && !(G.q n && G.q (G.tgt n j))) ||
    edgeLex (fun k => G.hb k n j) (lv n) (lv (G.tgt n j))

def LGraph.check (sf : κ → Bool) (strong : Bool) (lv : Nat → List (Level κ))
    (depth : Nat) : Bool :=
  (List.range G.size).all fun n =>
    G.nodeOK sf strong lv depth n && (List.range (G.deg n)).all (G.edgeOK strong lv n)

theorem LGraph.check_at {sf : κ → Bool} {strong : Bool} {lv : Nat → List (Level κ)}
    {depth : Nat} (h : G.check sf strong lv depth = true) {n : Nat} (hn : n < G.size) :
    G.nodeOK sf strong lv depth n = true ∧ ∀ j, j < G.deg n → G.edgeOK strong lv n j = true := by
  simp only [LGraph.check, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  exact h n hn

/-- **Soundness on the graph.** From position `N` on, along a fair path with no `C` step,
    `Q` does not hold infinitely often (with `strong = false`: provided `Q` holds at every
    position, i.e. `Q` does not hold forever). -/
theorem LGraph.sound {G : LGraph κ} (hG : G.Closed) {sf : κ → Bool} {strong : Bool}
    {lv : Nat → List (Level κ)} {depth : Nat} (hc : G.check sf strong lv depth = true)
    (P : G.Path) (hf : P.Fair sf) (N : Nat)
    (hnoC : ∀ t, G.isC (P.ν (N + t)) (P.ε (N + t)) = false)
    (hact : ∀ t, strong = true ∨ G.q (P.ν (N + t)) = true) :
    ¬ ∀ m, ∃ t, G.q (P.ν (N + (m + t))) = true := by
  have hnd : ∀ t, (lv (P.ν (N + t))).length ≤ depth ∧
      lvOKl sf (fun k => G.en k (P.ν (N + t))) (G.q (P.ν (N + t))) (lv (P.ν (N + t))) = true ∧
      edgeLex (fun k => G.hs k (P.ν (N + t))) (lv (P.ν (N + t))) (lv (P.ν (N + t))) = true := by
    intro t
    have h := (G.check_at hc (P.lt hG (N + t))).1
    simp only [LGraph.nodeOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_true_eq] at h
    rcases h with ⟨hs, hq⟩ | h
    · rcases hact t with h1 | h1
      · rw [h1] at hs; cases hs
      · rw [h1] at hq; cases hq
    · exact ⟨h.1.1, h.1.2, h.2⟩
  refine lex_core_t sf depth (fun k t => G.isH k (P.ν t) (P.ε t) = true)
    (fun k t => G.en k (P.ν t) = true) (fun t => G.q (P.ν t) = true) N
    (fun t => lv (P.ν (N + t))) (fun t => (hnd t).1) (fun t => ?_)
    (fun t => ⟨_, _, (hnd t).2.1, fun _ h => h, fun h => h⟩) hf
  refine ⟨fun k => G.isH k (P.ν (N + t)) (P.ε (N + t)), fun _ h => h, ?_⟩
  have hs := P.step (N + t)
  have hC := hnoC t
  show edgeLex _ (lv (P.ν (N + t))) (lv (P.ν (N + t + 1))) = true
  revert hs hC
  cases P.ε (N + t) with
  | none => intro hs _; rw [hs]; exact (hnd t).2.2
  | some j =>
    intro hs hC
    rw [hs.2]
    have he := (G.check_at hc (P.lt hG (N + t))).2 j hs.1
    simp only [LGraph.isC] at hC
    simp only [LGraph.edgeOK, hC, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff] at he
    rcases he with ⟨hs', hq⟩ | hl
    · exfalso
      rcases hact t with h1 | h1
      · rw [h1] at hs'; cases hs'
      · rcases hq with hq | hq
        · rw [h1] at hq; cases hq
        · rcases hact (t + 1) with h2 | h2
          · rw [h2] at hs'; cases hs'
          · have : P.ν (N + (t + 1)) = G.tgt (P.ν (N + t)) j := hs.2
            rw [this, hq] at h2; cases h2
    · exact hl

end Graph

/-! ### Completeness for weakly fair helpers -/

section Complete
variable {κ : Type y} (G : LGraph κ)

/-- An unflagged edge inside the node set `D`. -/
def LGraph.E (D : Nat → Prop) (a b : Nat) : Prop :=
  D a ∧ D b ∧ ∃ j, j < G.deg a ∧ G.flag a j = false ∧ b = G.tgt a j

inductive LGraph.Rch (D : Nat → Prop) : Nat → Nat → Prop
  | refl (a : Nat) : LGraph.Rch D a a
  | tail {a b c : Nat} : LGraph.Rch D a b → G.E D b c → LGraph.Rch D a c

variable {G}

theorem LGraph.Rch.trans {D : Nat → Prop} {a b c : Nat} (h1 : G.Rch D a b)
    (h2 : G.Rch D b c) : G.Rch D a c := by
  induction h2 with
  | refl => exact h1
  | tail _ he ih => exact LGraph.Rch.tail ih he

theorem LGraph.Rch.single {D : Nat → Prop} {a b : Nat} (h : G.E D a b) : G.Rch D a b :=
  LGraph.Rch.tail (LGraph.Rch.refl a) h

theorem LGraph.Rch.mem {D : Nat → Prop} {a b : Nat} (h : G.Rch D a b) (ha : D a) : D b := by
  induction h with
  | refl => exact ha
  | tail _ he _ => exact he.2.1

/-- A finite walk: a list of (node, step) pairs, each step leading to the next node. -/
def LGraph.IsWalk (G : LGraph κ) : Nat → List (Nat × Option Nat) → Nat → Prop
  | a, [], b => a = b
  | a, x :: w, b => x.1 = a ∧ ∃ a', G.Step a x.2 a' ∧ G.IsWalk a' w b

theorem LGraph.IsWalk.append : ∀ {a b c : Nat} {w w' : List (Nat × Option Nat)},
    G.IsWalk a w b → G.IsWalk b w' c → G.IsWalk a (w ++ w') c
  | _, _, _, [], _, h1, h2 => by simp only [LGraph.IsWalk] at h1; subst h1; exact h2
  | _, _, _, x :: w, _, ⟨hx, a', hs, h1⟩, h2 => ⟨hx, a', hs, LGraph.IsWalk.append h1 h2⟩

theorem LGraph.IsWalk.step : ∀ {a b : Nat} {w : List (Nat × Option Nat)},
    G.IsWalk a w b → ∀ i (hi : i < w.length),
      G.Step w[i].1 w[i].2 (if h : i + 1 < w.length then w[i + 1].1 else b)
  | _, _, [], _, i, hi => absurd hi (by simp)
  | a, b, x :: w, ⟨hx, a', hs, h⟩, i, hi => by
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.length_cons, Nat.zero_add]
      rw [hx]
      cases w with
      | nil =>
        simp only [LGraph.IsWalk] at h; subst h
        simpa using hs
      | cons y w =>
        obtain ⟨hy, -⟩ := h
        simp only [List.length_cons, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, ↓reduceDIte,
          List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hy]; exact hs
    | succ i =>
      have := LGraph.IsWalk.step h i (by simpa using hi)
      simpa using this

theorem LGraph.IsWalk.head : ∀ {a b : Nat} {w : List (Nat × Option Nat)},
    G.IsWalk a w b → (h : 0 < w.length) → w[0].1 = a
  | _, _, [], _, h => absurd h (by simp)
  | _, _, _ :: _, ⟨hx, _⟩, _ => hx

/-- Every reachability is a walk along unflagged edges between reachable nodes. -/
theorem LGraph.walk_of_rch {D : Nat → Prop} {a b : Nat} (h : G.Rch D a b) :
    ∃ w, G.IsWalk a w b ∧
      ∀ x, x ∈ w → G.Rch D a x.1 ∧ G.Rch D x.1 b ∧ G.isC x.1 x.2 = false := by
  induction h with
  | refl => exact ⟨[], rfl, fun _ h => absurd h (by simp)⟩
  | @tail b c hab he ih =>
    obtain ⟨w, hw, hx⟩ := ih
    obtain ⟨hDb, hDc, j, hj, hf, rfl⟩ := he
    have he : G.E D b (G.tgt b j) := ⟨hDb, hDc, j, hj, hf, rfl⟩
    refine ⟨w ++ [(b, some j)], LGraph.IsWalk.append hw ⟨rfl, _, ⟨hj, rfl⟩, rfl⟩,
      fun x hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨h1, h2, h3⟩ := hx x hm
      exact ⟨h1, LGraph.Rch.tail h2 he, h3⟩
    · simp only [List.mem_singleton] at hm; subst hm
      exact ⟨hab, LGraph.Rch.single he, hf⟩

/-- `(N + (L - N % L + i)) % L = i` for `i < L`: every index recurs after any time. -/
theorem mod_hit {L N i : Nat} (hi : i < L) : (N + (L - N % L + i)) % L = i := by
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have h1 := Nat.div_add_mod N L
  have h2 := Nat.mod_lt N hL
  have : N + (L - N % L + i) = L * (N / L + 1) + i := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem mod_succ {L t : Nat} (hL : 0 < L) :
    (t + 1) % L = if t % L + 1 < L then t % L + 1 else 0 := by
  have h1 := Nat.div_add_mod t L
  have h2 := Nat.mod_lt t hL
  split
  · rename_i h
    have : t + 1 = L * (t / L) + (t % L + 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · have : t + 1 = L * (t / L + 1) + 0 := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_add_mod]; rfl

/-- A closed walk, repeated forever, is a path. -/
def LGraph.cycle (G : LGraph κ) {n : Nat} (hn : n < G.size) (w : List (Nat × Option Nat))
    (hw : G.IsWalk n w n) (hL : 0 < w.length) : G.Path where
  ν := fun t => (w[t % w.length]'(Nat.mod_lt _ hL)).1
  ε := fun t => (w[t % w.length]'(Nat.mod_lt _ hL)).2
  start := by simp only [Nat.zero_mod]; rw [hw.head hL]; exact hn
  step := fun t => by
    have := hw.step (t % w.length) (Nat.mod_lt _ hL)
    have hs := mod_succ (t := t) hL
    split at this
    · rename_i h
      simp only [hs, h, ↓reduceIte]
      exact this
    · rename_i h
      simp only [hs, h, ↓reduceIte]
      rw [hw.head hL]; exact this

theorem LGraph.cycle_hit {n : Nat} {hn : n < G.size} {w : List (Nat × Option Nat)}
    {hw : G.IsWalk n w n} {hL : 0 < w.length} {x : Nat × Option Nat} (hx : x ∈ w) (N : Nat) :
    ∃ t, (G.cycle hn w hw hL).ν (N + t) = x.1 ∧ (G.cycle hn w hw hL).ε (N + t) = x.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨w.length - N % w.length + i, ?_, ?_⟩ <;>
  · simp only [LGraph.cycle]
    congr 2 <;> exact mod_hit hi

theorem LGraph.cycle_mem {n : Nat} {hn : n < G.size} {w : List (Nat × Option Nat)}
    {hw : G.IsWalk n w n} {hL : 0 < w.length} (t : Nat) :
    ((G.cycle hn w hw hL).ν t, (G.cycle hn w hw hL).ε t) ∈ w :=
  List.getElem_mem _

theorem countP_eq_imp {α : Type u} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x, x ∈ l → p x = true → q x = true) →
      l.countP p = l.countP q → ∀ x, x ∈ l → q x = true → p x = true
  | [], _, _, _, hx, _ => absurd hx (by simp)
  | a :: l, h, he, x, hx, hq => by
    have hle : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun y hy => h y (List.mem_cons_of_mem a hy)
    rw [List.countP_cons, List.countP_cons] at he
    have hqp : q a = true → p a = true := by
      intro hqa
      cases hpa : p a
      · rw [hpa, hqa] at he; simp at he; omega
      · rfl
    have htail : l.countP p = l.countP q := by
      cases hpa : p a
      · cases hqa : q a
        · rw [hpa, hqa] at he; simpa using he
        · have := hqp hqa; rw [hpa] at this; cases this
      · rw [hpa, h a List.mem_cons_self hpa] at he; simpa using he
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hqp hq
    · exact countP_eq_imp (fun y hy => h y (List.mem_cons_of_mem a hy)) htail x hx hq

end Complete


/-! ### Completeness with weakly and strongly fair helpers -/

section CompleteLex
variable {κ : Type y} {G : LGraph κ}

/-- A fair path that violates the property: no `C` step, `Q` infinitely often, and (for
    `strong = false`) `Q` at every position. -/
def LGraph.Bad (G : LGraph κ) (strong : Bool) (P : G.Path) : Prop :=
  (∀ t, G.isC (P.ν t) (P.ε t) = false ∧ (strong = true ∨ G.q (P.ν t) = true)) ∧
  ∀ m, ∃ t, G.q (P.ν (m + t)) = true

open Classical in
/-- Number of nodes in `D`. -/
noncomputable def LGraph.card (G : LGraph κ) (D : Nat → Prop) : Nat :=
  (List.range G.size).countP fun m => decide (D m)

open Classical in
/-- Number of nodes reachable from `n` inside `D`. -/
noncomputable def LGraph.rank (G : LGraph κ) (D : Nat → Prop) (n : Nat) : Nat :=
  (List.range G.size).countP fun m => decide (G.Rch D n m)

/-- The strongly connected component of `n` inside `D`. -/
def LGraph.SCC (G : LGraph κ) (D : Nat → Prop) (n m : Nat) : Prop :=
  G.Rch D n m ∧ G.Rch D m n

/-- No step inside `S` (stutter or unflagged edge) is a step of `k`. -/
def LGraph.noStep (G : LGraph κ) (S : Nat → Prop) (k : κ) : Prop :=
  (∀ m, S m → G.hs k m = false) ∧
  (∀ m, S m → ∀ j, j < G.deg m → G.flag m j = false → S (G.tgt m j) → G.hb k m j = false)

/-- `k` can close the component `S` as its last level: enabled throughout, never taken. -/
def LGraph.validWF (G : LGraph κ) (S : Nat → Prop) (k : κ) : Prop :=
  (∀ m, S m → G.en k m = true) ∧ G.noStep S k

/-- `k` can stand at an outer level of `S`: strongly fair, enabled somewhere, never taken. -/
def LGraph.validSF (G : LGraph κ) (sf : κ → Bool) (S : Nat → Prop) (k : κ) : Prop :=
  sf k = true ∧ G.noStep S k ∧ ∃ m, S m ∧ G.en k m = true

/-- For `SProgress`: a component without `Q` nodes needs no helper. -/
def LGraph.noQ (G : LGraph κ) (strong : Bool) (S : Nat → Prop) : Prop :=
  strong = true ∧ ∀ m, S m → G.q m = false

open Classical in
/-- One step of the ranking construction on a component `S` with rank `r`. -/
noncomputable def LGraph.body (G : LGraph κ) (sf : κ → Bool) (strong : Bool)
    (rec : (Nat → Prop) → Nat → List (Level κ)) (S : Nat → Prop) (r n : Nat) :
    List (Level κ) :=
  if h1 : ∃ k, G.validWF S k then [(r, some (Classical.choose h1))]
  else if G.noQ strong S then [(r, none)]
  else if h3 : ∃ k, G.validSF sf S k then
    if G.en (Classical.choose h3) n = true then [(r, some (Classical.choose h3))]
    else (r, some (Classical.choose h3)) ::
      rec (fun m => S m ∧ G.en (Classical.choose h3) m = false) n
  else []

/-- The ranking used for completeness, on the node set `D`, with recursion budget `f`. -/
noncomputable def LGraph.lvD (G : LGraph κ) (sf : κ → Bool) (strong : Bool) :
    Nat → (Nat → Prop) → Nat → List (Level κ)
  | 0, _, _ => []
  | f + 1, D, n => G.body sf strong (G.lvD sf strong f) (G.SCC D n) (G.rank D n) n

theorem LGraph.lvD_len (sf : κ → Bool) (strong : Bool) :
    ∀ f D n, (G.lvD sf strong f D n).length ≤ f
  | 0, _, _ => Nat.le_refl _
  | f + 1, D, n => by
    simp only [LGraph.lvD, LGraph.body]
    split
    · simp
    · split
      · simp
      · split
        · split
          · simp
          · simp only [List.length_cons]
            exact Nat.succ_le_succ (LGraph.lvD_len sf strong f _ n)
        · simp

theorem LGraph.rank_le {D : Nat → Prop} {n t : Nat} (h : G.Rch D n t) :
    G.rank D t ≤ G.rank D n := by
  unfold LGraph.rank
  exact List.countP_mono_left fun m _ hm => by
    simp only [decide_eq_true_eq] at hm ⊢; exact h.trans hm

theorem LGraph.rank_eq {D : Nat → Prop} {n t : Nat} (hn : n < G.size) (h : G.Rch D n t)
    (he : G.rank D t = G.rank D n) : G.Rch D t n := by
  unfold LGraph.rank at he
  have := countP_eq_imp (l := List.range G.size)
    (p := fun m => @decide (G.Rch D t m) (Classical.propDecidable _))
    (q := fun m => @decide (G.Rch D n m) (Classical.propDecidable _))
    (fun m _ hm => by simp only [decide_eq_true_eq] at hm ⊢; exact h.trans hm) he n
    (List.mem_range.mpr hn) (by simp only [decide_eq_true_eq]; exact LGraph.Rch.refl n)
  simpa using this

theorem LGraph.card_lt {D D' : Nat → Prop} (hsub : ∀ m, D' m → D m) {m : Nat}
    (hm : m < G.size) (hD : D m) (hD' : ¬ D' m) : G.card D' < G.card D := by
  unfold LGraph.card
  have hle := List.countP_mono_left (l := List.range G.size)
    (p := fun m => @decide (D' m) (Classical.propDecidable _))
    (q := fun m => @decide (D m) (Classical.propDecidable _))
    (fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; exact hsub x hx)
  refine Nat.lt_of_le_of_ne hle fun he => hD' ?_
  have := countP_eq_imp (l := List.range G.size)
    (p := fun m => @decide (D' m) (Classical.propDecidable _))
    (q := fun m => @decide (D m) (Classical.propDecidable _))
    (fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; exact hsub x hx) he m
    (List.mem_range.mpr hm) (by simpa using hD)
  simpa using this

theorem LGraph.card_pos {D : Nat → Prop} {m : Nat} (hm : m < G.size) (hD : D m) :
    0 < G.card D :=
  Nat.lt_of_le_of_lt (Nat.zero_le _)
    (LGraph.card_lt (D' := fun _ => False) (fun _ h => h.elim) hm hD id)

theorem LGraph.SCC_eq {D : Nat → Prop} {n t : Nat} (h1 : G.Rch D n t) (h2 : G.Rch D t n) :
    G.SCC D t = G.SCC D n := by
  funext m
  apply propext
  exact ⟨fun h => ⟨h1.trans h.1, h.2.trans h2⟩, fun h => ⟨h2.trans h.1, h.2.trans h1⟩⟩

/-- A closed path through every node and every inner unflagged edge of a component. -/
theorem LGraph.scc_cycle {D : Nat → Prop} (hD : ∀ m, D m → m < G.size) {n : Nat}
    (hn : D n) : ∃ P : G.Path,
      (∀ t, G.SCC D n (P.ν t) ∧ G.isC (P.ν t) (P.ε t) = false) ∧
      (∀ m, G.SCC D n m → ∀ N, ∃ t, P.ν (N + t) = m ∧ P.ε (N + t) = none) ∧
      (∀ m j, G.SCC D n m → j < G.deg m → G.flag m j = false → G.SCC D n (G.tgt m j) →
        ∀ N, ∃ t, P.ν (N + t) = m ∧ P.ε (N + t) = some j) := by
  classical
  have hS_lt : ∀ m, G.SCC D n m → m < G.size := fun m hm => hD m (hm.1.mem hn)
  let items : List (Nat × Option Nat) := (List.range G.size).flatMap fun m =>
    if G.SCC D n m then (m, none) :: (List.range (G.deg m)).filterMap (fun j =>
      if G.flag m j = false ∧ G.SCC D n (G.tgt m j) then some (m, some j) else none) else []
  have mem_none : ∀ m, G.SCC D n m → (m, none) ∈ items := fun m hm => by
    simp only [items, List.mem_flatMap, List.mem_range]
    exact ⟨m, hS_lt m hm, by simp [hm]⟩
  have mem_some : ∀ m j, G.SCC D n m → j < G.deg m → G.flag m j = false →
      G.SCC D n (G.tgt m j) → (m, some j) ∈ items := fun m j hm hj hf ht => by
    simp only [items, List.mem_flatMap, List.mem_range]
    refine ⟨m, hS_lt m hm, ?_⟩
    simp only [hm, ↓reduceIte, List.mem_cons, List.mem_filterMap, List.mem_range]
    exact Or.inr ⟨j, hj, by simp [hf, ht]⟩
  have items_ok : ∀ x, x ∈ items → G.SCC D n x.1 ∧ (∃ m', G.Step x.1 x.2 m' ∧ G.SCC D n m') ∧
      G.isC x.1 x.2 = false := by
    intro x hx
    simp only [items, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨m, -, hx⟩ := hx
    by_cases hm : G.SCC D n m
    · simp only [hm, ↓reduceIte, List.mem_cons, List.mem_filterMap, List.mem_range] at hx
      rcases hx with rfl | ⟨j, hj, hx⟩
      · exact ⟨hm, ⟨m, rfl, hm⟩, rfl⟩
      · by_cases hc : G.flag m j = false ∧ G.SCC D n (G.tgt m j)
        · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hx
          subst hx
          exact ⟨hm, ⟨_, ⟨hj, rfl⟩, hc.2⟩, hc.1⟩
        · simp [hc] at hx
    · simp [hm] at hx
  have piece : ∀ x, x ∈ items → ∃ w, G.IsWalk n w n ∧ x ∈ w ∧
      ∀ y, y ∈ w → G.SCC D n y.1 ∧ G.isC y.1 y.2 = false := by
    intro x hx
    obtain ⟨hm, ⟨m', hs, hm'⟩, hc⟩ := items_ok x hx
    obtain ⟨w1, hw1, h1⟩ := LGraph.walk_of_rch hm.1
    obtain ⟨w2, hw2, h2⟩ := LGraph.walk_of_rch hm'.2
    refine ⟨w1 ++ x :: w2, LGraph.IsWalk.append hw1 ⟨rfl, m', hs, hw2⟩, by simp, ?_⟩
    intro y hy
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · obtain ⟨a, b, c⟩ := h1 y hy
      exact ⟨⟨a, b.trans hm.2⟩, c⟩
    · exact ⟨hm, hc⟩
    · obtain ⟨a, b, c⟩ := h2 y hy
      exact ⟨⟨hm'.1.trans a, b⟩, c⟩
  have all : ∀ l : List (Nat × Option Nat), (∀ x, x ∈ l → x ∈ items) →
      ∃ W, G.IsWalk n W n ∧ (∀ x, x ∈ l → x ∈ W) ∧
        ∀ y, y ∈ W → G.SCC D n y.1 ∧ G.isC y.1 y.2 = false := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
    | cons x l ih =>
      intro hl
      obtain ⟨W, hW, hc, hg⟩ := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
      obtain ⟨w, hw, hxw, hgw⟩ := piece x (hl x List.mem_cons_self)
      refine ⟨w ++ W, LGraph.IsWalk.append hw hW, fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_append_left _ hxw
        · exact List.mem_append_right _ (hc y hy)
      · rcases List.mem_append.mp hy with hy | hy
        · exact hgw y hy
        · exact hg y hy
  obtain ⟨W, hW, hcov, hgood⟩ := all items fun x hx => hx
  have hnS : G.SCC D n n := ⟨LGraph.Rch.refl n, LGraph.Rch.refl n⟩
  have hL : 0 < W.length := List.length_pos_of_mem (hcov _ (mem_none n hnS))
  refine ⟨G.cycle (hD n hn) W hW hL,
    fun t => hgood _ (LGraph.cycle_mem (hn := hD n hn) (hw := hW) (hL := hL) t),
    fun m hm N => ?_, fun m j hm hj hf ht N => ?_⟩
  · exact LGraph.cycle_hit (hn := hD n hn) (hw := hW) (hL := hL) (hcov _ (mem_none m hm)) N
  · exact LGraph.cycle_hit (hn := hD n hn) (hw := hW) (hL := hL)
      (hcov _ (mem_some m j hm hj hf ht)) N

/-- Every component of a node set inside the active region admits one of the three
    ranking steps, unless a bad fair path exists. -/
theorem LGraph.cases_exist {sf : κ → Bool} {strong : Bool}
    (hnone : ∀ P : G.Path, P.Fair sf → ¬ G.Bad strong P)
    {D : Nat → Prop} (hD : ∀ m, D m → m < G.size ∧ (strong = true ∨ G.q m = true))
    {n : Nat} (hn : D n) :
    (∃ k, G.validWF (G.SCC D n) k) ∨ G.noQ strong (G.SCC D n) ∨
      ∃ k, G.validSF sf (G.SCC D n) k := by
  refine Classical.byContradiction fun hno => ?_
  have hW : ¬ ∃ k, G.validWF (G.SCC D n) k := fun h => hno (Or.inl h)
  have hN : ¬ G.noQ strong (G.SCC D n) := fun h => hno (Or.inr (Or.inl h))
  have hSF : ¬ ∃ k, G.validSF sf (G.SCC D n) k := fun h => hno (Or.inr (Or.inr h))
  obtain ⟨P, hin, hnode, hedge⟩ := LGraph.scc_cycle (fun m h => (hD m h).1) hn
  have hDm : ∀ m, G.SCC D n m → D m := fun m hm => hm.1.mem hn
  apply hnone P
  · intro k
    -- If no `k` step happens from `N` on, `k` takes no step inside the component.
    have nost : ∀ N, ¬ (∃ t, G.isH k (P.ν (N + t)) (P.ε (N + t)) = true) →
        G.noStep (G.SCC D n) k := by
      intro N hno
      refine ⟨fun m hm => ?_, fun m hm j hj hf ht => ?_⟩
      · obtain ⟨t, h1, h2⟩ := hnode m hm N
        cases hh : G.hs k m
        · rfl
        · exact absurd ⟨t, by rw [h1, h2]; exact hh⟩ hno
      · obtain ⟨t, h1, h2⟩ := hedge m j hm hj hf ht N
        cases hh : G.hb k m j
        · rfl
        · exact absurd ⟨t, by rw [h1, h2]; exact hh⟩ hno
    cases hsf : sf k with
    | false =>
      show ∀ N, (∀ m, G.en k (P.ν (N + m)) = true) → ∃ t, G.isH k (P.ν (N + t)) (P.ε (N + t)) = true
      intro N hen
      refine Classical.byContradiction fun hno => hW ⟨k, fun m hm => ?_, nost N hno⟩
      obtain ⟨t, h1, -⟩ := hnode m hm N
      have := hen t; rwa [h1] at this
    | true =>
      show ∀ N, (∀ m, ∃ t, G.en k (P.ν (N + (m + t))) = true) →
        ∃ t, G.isH k (P.ν (N + t)) (P.ε (N + t)) = true
      intro N hen
      refine Classical.byContradiction fun hno => hSF ⟨k, hsf, nost N hno, ?_⟩
      obtain ⟨t, ht⟩ := hen 0
      exact ⟨_, (hin _).1, ht⟩
  · refine ⟨fun t => ⟨(hin t).2, (hD _ (hDm _ (hin t).1)).2⟩, fun m => ?_⟩
    have : ∃ x, G.SCC D n x ∧ G.q x = true := by
      refine Classical.byContradiction fun hx => ?_
      cases hs : strong
      · have := (hD n hn).2
        rw [hs] at this
        rcases this with h | h
        · cases h
        · exact hx ⟨n, ⟨LGraph.Rch.refl n, LGraph.Rch.refl n⟩, h⟩
      · exact hN ⟨hs, fun x hx' => by
          cases hq : G.q x
          · rfl
          · exact absurd ⟨x, hx', hq⟩ hx⟩
    obtain ⟨x, hx, hq⟩ := this
    obtain ⟨t, h1, -⟩ := hnode x hx m
    exact ⟨t, by rw [h1]; exact hq⟩

end CompleteLex

section CompleteLex2
variable {κ : Type y} {G : LGraph κ}

theorem LGraph.body_cases (sf : κ → Bool) (strong : Bool)
    (rec : (Nat → Prop) → Nat → List (Level κ)) (S : Nat → Prop) (r : Nat) :
    (∃ k, G.validWF S k ∧ ∀ n, G.body sf strong rec S r n = [(r, some k)]) ∨
    (G.noQ strong S ∧ ∀ n, G.body sf strong rec S r n = [(r, none)]) ∨
    (∃ k, G.validSF sf S k ∧ ∀ n, G.body sf strong rec S r n =
      if G.en k n = true then [(r, some k)]
      else (r, some k) :: rec (fun m => S m ∧ G.en k m = false) n) ∨
    ((¬ ∃ k, G.validWF S k) ∧ ¬ G.noQ strong S ∧ (¬ ∃ k, G.validSF sf S k) ∧
      ∀ n, G.body sf strong rec S r n = []) := by
  by_cases h1 : ∃ k, G.validWF S k
  · exact Or.inl ⟨_, Classical.choose_spec h1, fun n => by unfold LGraph.body; rw [dif_pos h1]⟩
  by_cases h2 : G.noQ strong S
  · exact Or.inr (Or.inl ⟨h2, fun n => by unfold LGraph.body; rw [dif_neg h1, if_pos h2]⟩)
  by_cases h3 : ∃ k, G.validSF sf S k
  · exact Or.inr (Or.inr (Or.inl ⟨_, Classical.choose_spec h3, fun n => by
      unfold LGraph.body; rw [dif_neg h1, if_neg h2, dif_pos h3]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, fun n => by
      unfold LGraph.body; rw [dif_neg h1, if_neg h2, dif_neg h3]⟩))

theorem LGraph.body_head (sf : κ → Bool) (strong : Bool)
    (rec : (Nat → Prop) → Nat → List (Level κ)) (S : Nat → Prop) (r n : Nat) :
    G.body sf strong rec S r n = [] ∨ ∃ o L, G.body sf strong rec S r n = (r, o) :: L := by
  unfold LGraph.body
  split
  · exact Or.inr ⟨_, _, rfl⟩
  · split
    · exact Or.inr ⟨_, _, rfl⟩
    · split
      · split
        · exact Or.inr ⟨_, _, rfl⟩
        · exact Or.inr ⟨_, _, rfl⟩
      · exact Or.inl rfl

theorem edgeLex_nil_right [DecidableEq κ] {hb : κ → Bool} : ∀ (L : List (Level κ)), edgeLex hb L [] = true
  | [] => rfl
  | _ :: _ => rfl

/-- The constructed ranking satisfies the node and edge rules inside `D`. -/
theorem LGraph.lvD_ok [DecidableEq κ] {sf : κ → Bool} {strong : Bool}
    (hA : ∀ D : Nat → Prop, (∀ m, D m → m < G.size ∧ (strong = true ∨ G.q m = true)) →
      ∀ n, D n → (∃ k, G.validWF (G.SCC D n) k) ∨ G.noQ strong (G.SCC D n) ∨
        ∃ k, G.validSF sf (G.SCC D n) k) :
    ∀ f (D : Nat → Prop), (∀ m, D m → m < G.size ∧ (strong = true ∨ G.q m = true)) →
      G.card D < f →
      (∀ n, D n → lvOKl sf (fun k => G.en k n) (G.q n) (G.lvD sf strong f D n) = true ∧
        edgeLex (fun k => G.hs k n) (G.lvD sf strong f D n) (G.lvD sf strong f D n) = true) ∧
      (∀ n j, D n → j < G.deg n → G.flag n j = false → D (G.tgt n j) →
        edgeLex (fun k => G.hb k n j) (G.lvD sf strong f D n)
          (G.lvD sf strong f D (G.tgt n j)) = true)
  | 0, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | f + 1, D, hD, hc => by
    have hnS : ∀ n, G.SCC D n n := fun n => ⟨LGraph.Rch.refl n, LGraph.Rch.refl n⟩
    -- The recursive call, on the part of a component where its strong helper is disabled.
    have sub : ∀ n k, D n → G.validSF sf (G.SCC D n) k →
        let D' := fun m => G.SCC D n m ∧ G.en k m = false
        (∀ m, D' m → m < G.size ∧ (strong = true ∨ G.q m = true)) ∧ G.card D' < f := by
      intro n k hn hv
      obtain ⟨-, -, m, hm, hen⟩ := hv
      refine ⟨fun x hx => hD x (hx.1.1.mem hn), ?_⟩
      have := LGraph.card_lt (D := D) (D' := fun m => G.SCC D n m ∧ G.en k m = false)
        (fun x hx => hx.1.1.mem hn) (hD m (hm.1.mem hn)).1 (hm.1.mem hn)
        (fun h => absurd (h.2.symm.trans hen) (by decide))
      omega
    refine ⟨fun n hn => ?_, fun n j hn hj hf ht => ?_⟩
    · show lvOKl sf _ _ (G.body sf strong (G.lvD sf strong f) (G.SCC D n) (G.rank D n) n) = true ∧
        edgeLex _ (G.body sf strong (G.lvD sf strong f) (G.SCC D n) (G.rank D n) n)
          (G.body sf strong (G.lvD sf strong f) (G.SCC D n) (G.rank D n) n) = true
      rcases LGraph.body_cases (G := G) sf strong (G.lvD sf strong f) (G.SCC D n) (G.rank D n)
        with ⟨k, hv, hb⟩ | ⟨h2, hb⟩ | ⟨k, hv, hb⟩ | ⟨h1, h2, h3, -⟩
      · rw [hb]; simp [lvOKl, lvOK, edgeLex, hv.1 n (hnS n), hv.2.1 n (hnS n)]
      · rw [hb]; simp [lvOKl, lvOK, edgeLex, h2.2 n (hnS n)]
      · rw [hb]
        by_cases he : G.en k n = true
        · rw [if_pos he]; simp [lvOKl, lvOK, edgeLex, he, hv.2.1.1 n (hnS n)]
        rw [if_neg he]
        obtain ⟨hD', hc'⟩ := sub n k hn hv
        have hn' : G.SCC D n n ∧ G.en k n = false :=
          ⟨hnS n, by cases h : G.en k n; rfl; exact absurd h he⟩
        obtain ⟨hok, hst⟩ := (LGraph.lvD_ok hA f _ hD' hc').1 n hn'
        refine ⟨?_, ?_⟩
        · revert hok
          cases G.lvD sf strong f (fun m => G.SCC D n m ∧ G.en k m = false) n with
          | nil => intro h; simp [lvOKl] at h
          | cons b L =>
            intro h
            simp only [lvOKl, lvOK, hv.1, Bool.true_and]
            exact h
        · simp only [edgeLex, ↓reduceIte, hv.2.1.1 n (hnS n), Bool.not_false, Bool.true_and]
          exact hst
      · exfalso
        rcases hA D hD n hn with h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
    · -- Edge rule.
      have hE : G.E D n (G.tgt n j) := ⟨hn, ht, j, hj, hf, rfl⟩
      have hle := LGraph.rank_le (LGraph.Rch.single hE)
      show edgeLex _ (G.body sf strong (G.lvD sf strong f) (G.SCC D n) (G.rank D n) n)
        (G.body sf strong (G.lvD sf strong f) (G.SCC D (G.tgt n j)) (G.rank D (G.tgt n j))
          (G.tgt n j)) = true
      by_cases heq : G.rank D (G.tgt n j) = G.rank D n
      · have hback := LGraph.rank_eq (hD n hn).1 (LGraph.Rch.single hE) heq
        have htS : G.SCC D n (G.tgt n j) := ⟨LGraph.Rch.single hE, hback⟩
        rw [LGraph.SCC_eq (LGraph.Rch.single hE) hback, heq]
        rcases LGraph.body_cases (G := G) sf strong (G.lvD sf strong f) (G.SCC D n)
          (G.rank D n) with ⟨k, hv, hb⟩ | ⟨h2, hb⟩ | ⟨k, hv, hb⟩ | ⟨-, -, -, hb⟩
        · rw [hb, hb]; simp [edgeLex, hv.2.2 n (hnS n) j hj hf htS]
        · rw [hb, hb]; simp [edgeLex]
        · rw [hb, hb]
          have hnb := hv.2.1.2 n (hnS n) j hj hf htS
          by_cases he : G.en k n = true
          · rw [if_pos he]
            split <;> simp [edgeLex, hnb]
          rw [if_neg he]
          by_cases he' : G.en k (G.tgt n j) = true
          · rw [if_pos he']
            simp only [edgeLex, ↓reduceIte, hnb, Bool.not_false, Bool.true_and]
            exact edgeLex_nil_right _
          rw [if_neg he']
          simp only [edgeLex, ↓reduceIte, hnb, Bool.not_false, Bool.true_and]
          obtain ⟨hD', hc'⟩ := sub n k hn hv
          exact (LGraph.lvD_ok hA f _ hD' hc').2 n j
            ⟨hnS n, by cases h : G.en k n; rfl; exact absurd h he⟩ hj hf
            ⟨htS, by cases h : G.en k (G.tgt n j); rfl; exact absurd h he'⟩
        · rw [hb, hb]; rfl
      · have hlt : G.rank D (G.tgt n j) < G.rank D n := Nat.lt_of_le_of_ne hle heq
        rcases LGraph.body_head (G := G) sf strong (G.lvD sf strong f) (G.SCC D n)
          (G.rank D n) n with h | ⟨o, L, h⟩
        · rw [h]; rfl
        · rw [h]
          rcases LGraph.body_head (G := G) sf strong (G.lvD sf strong f)
            (G.SCC D (G.tgt n j)) (G.rank D (G.tgt n j)) (G.tgt n j) with h' | ⟨o', L', h'⟩
          · rw [h']; rfl
          · rw [h']
            have hne : (G.rank D n, o) ≠ (G.rank D (G.tgt n j), o') := by
              intro e; have := congrArg Prod.fst e; simp only at this; omega
            simp [edgeLex, hne, hlt]

/-- **Completeness of the lexicographic rule on the certificate graph.** If no fair path of
    the graph violates the property (`Progress` for `strong = false`, `SProgress` for
    `strong = true`), a ranking of depth at most `size + 1` passes the check. -/
theorem LGraph.complete [DecidableEq κ] (hG : G.Closed) (sf : κ → Bool) (strong : Bool)
    (hnone : ∀ P : G.Path, P.Fair sf → ¬ G.Bad strong P) :
    ∃ lv : Nat → List (Level κ), G.check sf strong lv (G.size + 1) = true := by
  let D0 : Nat → Prop := fun m => m < G.size ∧ (strong = true ∨ G.q m = true)
  have hD0 : ∀ m, D0 m → m < G.size ∧ (strong = true ∨ G.q m = true) := fun _ h => h
  have hc : G.card D0 < G.size + 1 := by
    unfold LGraph.card
    have := List.countP_le_length (l := List.range G.size)
      (p := fun m => @decide (D0 m) (Classical.propDecidable _))
    simp only [List.length_range] at this
    omega
  have hok := LGraph.lvD_ok (G := G) (sf := sf) (strong := strong)
    (fun D hD n hn => LGraph.cases_exist hnone hD hn) (G.size + 1) D0 hD0 hc
  refine ⟨G.lvD sf strong (G.size + 1) D0, ?_⟩
  simp only [LGraph.check, List.all_eq_true, List.mem_range, Bool.and_eq_true]
  intro n hn
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [LGraph.nodeOK, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases hact : strong = true ∨ G.q n = true
    · obtain ⟨h1, h2⟩ := hok.1 n ⟨hn, hact⟩
      exact Or.inr ⟨⟨LGraph.lvD_len sf strong _ _ _, h1⟩, h2⟩
    · refine Or.inl ⟨?_, ?_⟩
      · cases h : strong; rfl; exact absurd (Or.inl h) hact
      · cases h : G.q n; rfl; exact absurd (Or.inr h) hact
  · simp only [LGraph.edgeOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff]
    cases hf : G.flag n j
    · by_cases hx : (strong = true ∨ G.q n = true) ∧ (strong = true ∨ G.q (G.tgt n j) = true)
      · exact Or.inr (hok.2 n j ⟨hn, hx.1⟩ hj hf ⟨hG n hn j hj, hx.2⟩)
      · refine Or.inl (Or.inr ⟨?_, ?_⟩)
        · cases h : strong
          · rfl
          · exact absurd ⟨Or.inl h, Or.inl h⟩ hx
        · cases h1 : G.q n
          · exact Or.inl rfl
          · cases h2 : G.q (G.tgt n j)
            · exact Or.inr rfl
            · exact absurd ⟨Or.inr h1, Or.inr h2⟩ hx
    · exact Or.inl (Or.inl rfl)

end CompleteLex2

/-! ### Sound and complete -/

section Iff
variable {κ : Type y} {G : LGraph κ} [DecidableEq κ]

theorem LGraph.no_bad (hG : G.Closed) {sf : κ → Bool} {strong : Bool}
    {lv : Nat → List (Level κ)} {depth : Nat} (hc : G.check sf strong lv depth = true)
    (P : G.Path) (hf : P.Fair sf) : ¬ G.Bad strong P := fun ⟨h1, h2⟩ =>
  LGraph.sound hG hc P hf 0 (fun t => by simpa using (h1 t).1) (fun t => by simpa using (h1 t).2)
    (fun m => by simpa using h2 m)

/-- **The rule is exact on the graph**: some ranking passes iff no fair path violates the
    property. -/
theorem LGraph.check_iff (hG : G.Closed) (sf : κ → Bool) (strong : Bool) :
    (∃ lv depth, G.check sf strong lv depth = true) ↔
      ∀ P : G.Path, P.Fair sf → ¬ G.Bad strong P :=
  ⟨fun ⟨_, _, hc⟩ P hf => LGraph.no_bad hG hc P hf,
   fun h => let ⟨lv, hc⟩ := LGraph.complete hG sf strong h; ⟨lv, _, hc⟩⟩

end Iff

end LeslieSim
