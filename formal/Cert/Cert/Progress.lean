/-
Certified `Progress`: the liveness premise of fairness transfer when `Q` is weaker than
`enabled C` (Lamport's WF2 with helpful actions). The model checker emits, per node of
its certificate graph, a rank and a helpful action; a Boolean check over the same graph
plus concrete weak fairness of the helpful actions yields `Progress Q C`.
This flat rule is complete for weakly fair helpers on a finite graph, but cannot use a
strongly fair helper that is enabled only intermittently, and does not certify
`SProgress`; ProgressLex.lean generalizes it to both.
Std only, Lean 4.36.
-/
import Cert.Cert

namespace LeslieSim

universe u v w x y

/-- Executable side of one progress obligation `Progress Q C` under weak fairness of the
    helpful actions `H k`. Directions: `Q` complete, `C` sound, `H` complete, enabledness
    of `H` sound. -/
structure ProgressOracle {σ : Type u} (κ : Type y) (Q : σ → Prop) (C : action σ) where
  H : κ → action σ
  QB : σ → Bool
  QB_complete : ∀ s, Q s → QB s = true
  CB : σ → σ → Bool
  CB_sound : ∀ s s', CB s s' = true → C s s'
  HB : κ → σ → σ → Bool
  HB_complete : ∀ k s s', H k s s' → HB k s s' = true
  HenB : κ → σ → Bool
  HenB_sound : ∀ k s, HenB k s = true → enabled (H k) s

/-- Emitted per certificate node: a rank and the helpful action at that node. -/
structure Ranking (κ : Type y) where
  rank : Nat → Nat
  help : Nat → κ

variable {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x} {κ : Type y}
  [DecidableEq σ] [DecidableEq τ] [DecidableEq O] [DecidableEq κ]
  {Q : σ → Prop} {C : action σ}

/-- A `Q`-to-`Q` edge that is not a `C` step never raises the rank, keeps the helpful
    action while the rank stays, and strictly lowers the rank on a helpful step. -/
def ProgressOracle.edgeOK (p : ProgressOracle κ Q C) (c : Cert σ τ ι) (rk : Ranking κ)
    (n j : Nat) (s' : σ) : Bool :=
  let t := c.tgt n j
  decide (t < c.size) && decide (c.st t = s') &&
  (!(p.QB (c.st n) && p.QB s' && !p.CB (c.st n) s') ||
    (decide (rk.rank t ≤ rk.rank n) &&
     (!p.HB (rk.help n) (c.st n) s' || decide (rk.rank t < rk.rank n)) &&
     (decide (rk.rank t < rk.rank n) || decide (rk.help t = rk.help n))))

/-- At a `Q` node the helpful action is enabled, and (unless the stutter is a `C` step)
    it is not a self-loop, so weak fairness cannot be met by stuttering. -/
def ProgressOracle.nodeOK (p : ProgressOracle κ Q C) (c : Cert σ τ ι) (rk : Ranking κ)
    (n : Nat) : Bool :=
  let s := c.st n
  (!p.QB s || p.HenB (rk.help n) s) &&
  (!(p.QB s && !p.CB s s) || !p.HB (rk.help n) s s)

def ProgressOracle.check (p : ProgressOracle κ Q C) (o : CertOracle σ τ O ι)
    (c : Cert σ τ ι) (rk : Ranking κ) : Bool :=
  (List.range c.size).all fun n =>
    p.nodeOK c rk n && allIdx (p.edgeOK c rk n) (o.succ (c.st n)) 0

/-! ### Following a behavior through the certificate graph -/

/-- Every behavior of the concrete spec is traced by a path of certificate nodes, moving
    along an edge accepted by `E` on a `next` step and staying put on a stutter. -/
theorem CertOracle.nodePath {o : CertOracle σ τ O ι} {c : Cert σ τ ι}
    (h : o.check c = true) (E : Nat → Nat → σ → Bool)
    (hall : ∀ n, n < c.size → allIdx (E n) (o.succ (c.st n)) 0 = true)
    (hE : ∀ n j s', E n j s' = true → c.tgt n j < c.size ∧ c.st (c.tgt n j) = s')
    {e : exec σ} (he : o.concrete.safety_stutter e) :
    ∃ ν : Nat → Nat, (∀ k, ν k < c.size ∧ c.st (ν k) = e k) ∧
      ∀ k, (∃ j, E (ν k) j (e (k + 1)) = true ∧ ν (k + 1) = c.tgt (ν k) j) ∨
        (e (k + 1) = e k ∧ ν (k + 1) = ν k) := by
  obtain ⟨hinit, hstep⟩ := he
  have hstep := always_action_iff.mp hstep
  obtain ⟨ν, hP, hQ⟩ := dep_choice
    (P := fun k n => n < c.size ∧ c.st n = e k)
    (Q := fun k n n' => (∃ j, E n j (e (k + 1)) = true ∧ n' = c.tgt n j) ∨
      (e (k + 1) = e k ∧ n' = n))
    (by obtain ⟨n, hn, hs, -⟩ := o.check_init h hinit; exact ⟨n, hn, hs⟩)
    (fun k n ⟨hn, hs⟩ => by
      rcases hstep k with hx | heq
      · rw [← hs] at hx
        obtain ⟨j, hj⟩ := allIdx_mem (hall n hn) _ (o.succ_complete _ _ hx)
        exact ⟨c.tgt n j, Or.inl ⟨j, hj, rfl⟩, hE n j _ hj⟩
      · exact ⟨n, Or.inr ⟨heq.symm, rfl⟩, hn, hs.trans heq⟩)
  exact ⟨ν, hP, hQ⟩

/-- A non-increasing `Nat` sequence is eventually constant. -/
theorem eventually_const {f : Nat → Nat} (hf : ∀ m, f (m + 1) ≤ f m) :
    ∃ m0, ∀ d, f (m0 + d) = f m0 := by
  have mono : ∀ m d, f (m + d) ≤ f m := fun m d => by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (hf (m + d)) ih
  have key : ∀ v m, f m = v → ∃ m0, ∀ d, f (m0 + d) = f m0 := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro m hm
      by_cases hc : ∀ d, f (m + d) = f m
      · exact ⟨m, hc⟩
      · have ⟨d, hd⟩ : ∃ d, f (m + d) ≠ f m := Classical.byContradiction fun hn =>
          hc fun d => Classical.byContradiction fun h' => hn ⟨d, h'⟩
        have := mono m d
        exact ih (f (m + d)) (by omega) (m + d) rfl
  exact key _ 0 rfl

/-- **Certified progress.** If the certificate and its progress check pass, every
    stuttering concrete behavior in which each helpful action is weakly fair satisfies
    `Progress Q C`: once `Q` holds forever, a `C` step happens. -/
theorem ProgressOracle.progress (p : ProgressOracle κ Q C) {o : CertOracle σ τ O ι}
    {c : Cert σ τ ι} {rk : Ranking κ} (h : o.check c = true)
    (hp : p.check o c rk = true) {e : exec σ} (he : o.concrete.safety_stutter e)
    (hwf : ∀ k, weak_fairness (p.H k) e) : Progress Q C e := by
  simp only [ProgressOracle.check, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hp
  obtain ⟨ν, hν, hmove⟩ := o.nodePath h (p.edgeOK c rk) (fun n hn => (hp n hn).2)
    (fun n j s' hj => by
      simp only [ProgressOracle.edgeOK, Bool.and_eq_true, decide_eq_true_eq] at hj
      exact hj.1) he
  intro n hQ
  refine Classical.byContradiction fun hno => ?_
  have hnoC : ∀ t, ¬ C (e (n + t)) (e (n + t + 1)) := fun t hc => hno ⟨t, hc⟩
  have hQB : ∀ t, p.QB (e (n + t)) = true := fun t => p.QB_complete _ (hQ t)
  have hCB : ∀ t, p.CB (e (n + t)) (e (n + t + 1)) = false := fun t => by
    cases hb : p.CB (e (n + t)) (e (n + t + 1))
    · rfl
    · exact absurd (p.CB_sound _ _ hb) (hnoC t)
  -- One step of the path, from position `n + t`.
  have step : ∀ t, rk.rank (ν (n + t + 1)) ≤ rk.rank (ν (n + t)) ∧
      (rk.rank (ν (n + t + 1)) = rk.rank (ν (n + t)) →
        rk.help (ν (n + t + 1)) = rk.help (ν (n + t))) ∧
      (p.H (rk.help (ν (n + t))) (e (n + t)) (e (n + t + 1)) →
        rk.rank (ν (n + t + 1)) < rk.rank (ν (n + t))) := by
    intro t
    have hs := (hν (n + t)).2
    rcases hmove (n + t) with ⟨j, hj, hnx⟩ | ⟨heq, hnx⟩
    · simp only [ProgressOracle.edgeOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hj
      have hq' : p.QB (e (n + t + 1)) = true := by
        simpa [Nat.add_assoc] using hQB (t + 1)
      rcases hj.2 with hb | ⟨⟨hle, hH⟩, hhelp⟩
      · rw [hs, hQB t, hq', hCB t] at hb; exact absurd hb (by decide)
      · rw [hnx]
        refine ⟨hle, fun heq => ?_, fun hh => ?_⟩
        · rcases hhelp with hlt | hhe
          · omega
          · exact hhe
        · rcases hH with hb | hlt
          · rw [hs, p.HB_complete _ _ _ hh] at hb; exact absurd hb (by decide)
          · exact hlt
    · rw [hnx]
      refine ⟨Nat.le_refl _, fun _ => rfl, fun hh => ?_⟩
      have hnode := (hp (ν (n + t)) (hν (n + t)).1).1
      simp only [ProgressOracle.nodeOK, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hnode
      have hcs : p.CB (e (n + t)) (e (n + t)) = false := by
        have := hCB t; rwa [heq] at this
      rcases hnode.2 with hb | hb
      · rw [hs, hQB t, hcs] at hb; exact absurd hb (by decide)
      · rw [hs, p.HB_complete _ _ _ (by rwa [heq] at hh)] at hb; exact absurd hb (by decide)
  -- The rank settles, and with it the helpful action.
  obtain ⟨m0, hconst⟩ := eventually_const (f := fun t => rk.rank (ν (n + t)))
    (fun t => by simpa [Nat.add_assoc] using (step t).1)
  have hrank : ∀ d, rk.rank (ν (n + (m0 + d))) = rk.rank (ν (n + m0)) := hconst
  have hhelp : ∀ d, rk.help (ν (n + (m0 + d))) = rk.help (ν (n + m0)) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have h1 := (step (m0 + d)).2.1
      have e1 := hrank (d + 1)
      have e2 := hrank d
      simp only [← Nat.add_assoc] at h1 e1 e2 ih ⊢
      rw [← ih]; exact h1 (by omega)
  -- The helpful action is enabled from then on, so it fires, lowering the rank.
  have hen : ∀ d, enabled (p.H (rk.help (ν (n + m0)))) (e (n + m0 + d)) := by
    intro d
    have hnode := (hp (ν (n + (m0 + d))) (hν _).1).1
    simp only [ProgressOracle.nodeOK, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hnode
    have hs := (hν (n + (m0 + d))).2
    rcases hnode.1 with hb | hb
    · rw [hs, hQB (m0 + d)] at hb; exact absurd hb (by decide)
    · have := p.HenB_sound _ _ hb
      rw [hhelp d, hs] at this
      simpa [Nat.add_assoc] using this
  obtain ⟨t, ht⟩ := wf_iff.mp (hwf (rk.help (ν (n + m0)))) (n + m0) hen
  have hdrop := (step (m0 + t)).2.2
  have e1 := hrank (t + 1)
  have e2 := hrank t
  have hh := hhelp t
  simp only [← Nat.add_assoc] at hdrop e1 e2 hh
  rw [hh] at hdrop
  have := hdrop ht
  omega

/-- **Certificate soundness with certified progress.** Abstract weak fairness of every
    `A i` follows from concrete weak fairness of the helpful actions alone. -/
theorem CertOracle.refines_progress (o : CertOracle σ τ O ι) (c : Cert σ τ ι)
    (h : o.check c = true) (hi : o.checkIrrefl c = true)
    (po : ∀ i, ProgressOracle κ (o.Q i) (o.C i)) (rk : ι → Ranking κ)
    (hp : ∀ i, (po i).check o c (rk i) = true)
    (e : exec σ) (he : o.concrete.safety_stutter e)
    (hwf : ∀ i k, weak_fairness ((po i).H k) e) :
    ∃ ea, o.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) ∧
        (∀ k, c.R (e k) (ea (f k))) ∧ ∀ i, weak_fairness (o.A i) ea := by
  obtain ⟨ea, hs, f, hx, hR, hw, -⟩ := o.refines_stutter c h hi e he
  exact ⟨ea, hs, f, hx, hR, fun i => hw i ((po i).progress h (hp i) he (hwf i))⟩

/-! ### Example: `tp3` with `Q := True`, now without a `Progress` premise -/

def flip3 : action (Nat × Bool) := fun s s' => s.2 = false ∧ s' = (s.1, true)

/-- Helpful action `false` is `flip3`, `true` is `incr3`. -/
def tp3Progress : ProgressOracle Bool (fun _ : Nat × Bool => True) incr3 where
  H := fun b => if b then incr3 else flip3
  QB := fun _ => true
  QB_complete := fun _ _ => rfl
  CB := fun s s' => s.2 && s' == ((s.1 + 1) % 3, false)
  CB_sound := fun s s' h => by
    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
  HB := fun b s s' => if b then s.2 && s' == ((s.1 + 1) % 3, false)
    else !s.2 && s' == (s.1, true)
  HB_complete := fun b s s' h => by
    cases b
    · obtain ⟨h1, rfl⟩ := h; simp [h1]
    · obtain ⟨h1, rfl⟩ := h; simp [h1]
  HenB := fun b s => if b then s.2 else !s.2
  HenB_sound := fun b s h => by
    cases b
    · exact ⟨(s.1, true), by simpa using h, rfl⟩
    · exact ⟨((s.1 + 1) % 3, false), by simpa using h, rfl⟩

/-- Rank 1 before the flip, 0 after; the helpful action is the one enabled. -/
def tp3Ranking : Ranking Bool where
  rank := fun n => if n % 2 == 1 then 0 else 1
  help := fun n => n % 2 == 1

theorem tp3_progress_check : tp3Progress.check tp3Oracle tp3Cert tp3Ranking = true := by
  decide

/-- `tp3_refines` with its `Progress` premise replaced by concrete weak fairness of the
    two concrete actions. -/
theorem tp3_refines_fair (e : exec (Nat × Bool)) (he : tp3.safety_stutter e)
    (hflip : weak_fairness flip3 e) (hincr : weak_fairness incr3 e) :
    ∃ ea, tick3.safety_stutter ea ∧ weak_fairness (angle tick3.next id) ea := by
  obtain ⟨ea, hs, _, _, _, hw⟩ :=
    tp3Oracle.refines_progress tp3Cert tp3_check tp3_irrefl (fun _ => tp3Progress)
      (fun _ => tp3Ranking) (fun _ => tp3_progress_check) e he
      (fun _ k => by cases k <;> assumption)
  exact ⟨ea, hs, hw ()⟩

end LeslieSim
