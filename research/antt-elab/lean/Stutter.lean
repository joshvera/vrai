namespace X
structure StutterMap (f : Nat → Nat) : Prop where
  zero : f 0 = 0
  step : ∀ i, f (i + 1) = f i ∨ f (i + 1) = f i + 1
  unbounded : ∀ n, ∃ i, n ≤ f i

theorem StutterMap.mono {f : Nat → Nat} (hf : StutterMap f) : ∀ {i j}, i ≤ j → f i ≤ f j := by
  intro i j hij
  induction hij with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one]
    rcases hf.step m with h | h <;> omega

theorem StutterMap.surj {f : Nat → Nat} (hf : StutterMap f) : ∀ n, ∃ i, f i = n := by
  intro n
  induction n with
  | zero => exact ⟨0, hf.zero⟩
  | succ n ih =>
    -- Find least `j` with `n + 1 ≤ f j`; by `step`, `f j = n + 1`.
    rcases hf.unbounded (n + 1) with ⟨N, hN⟩
    suffices ∀ k, n + 1 ≤ f k → ∃ i, f i = n + 1 from this N hN
    intro k
    induction k with
    | zero => rw [hf.zero]; omega
    | succ m ihm =>
      intro hm
      by_cases hprev : n + 1 ≤ f m
      · exact ihm hprev
      · rcases hf.step m with h | h
        · omega
        · exact ⟨m + 1, by omega⟩

/-- Every `n` has a last index sent to it: the one whose step is `σ₂`'s step from `n`. -/
theorem StutterMap.last {f : Nat → Nat} (hf : StutterMap f) (n : Nat) :
    ∃ i, f i = n ∧ f (i + 1) = n + 1 := by
  rcases hf.surj (n + 1) with ⟨N, hN⟩
  suffices ∀ k, n + 1 ≤ f k → ∃ i, f i = n ∧ f (i + 1) = n + 1 from
    this N (Nat.le_of_eq hN.symm)
  intro k
  induction k with
  | zero => rw [hf.zero]; omega
  | succ m ihm =>
    intro hm
    by_cases hprev : n + 1 ≤ f m
    · exact ihm hprev
    · rcases hf.step m with hs | hs
      · omega
      · exact ⟨m, by omega, by omega⟩
/-- A `StutterMap` hits every integer between `f a` and `f b` on `[a, b]`. -/
theorem StutterMap.ivt {f : Nat → Nat} (hf : StutterMap f) {a b n : Nat}
    (hab : a ≤ b) (hlo : f a ≤ n) (hhi : n ≤ f b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ f m = n := by
  induction hab with
  | refl =>
    have : f a = n := by omega
    exact ⟨a, Nat.le_refl a, Nat.le_refl a, this⟩
  | @step r har ih =>
    have har' : a ≤ r := har
    rw [Nat.succ_eq_add_one] at hhi ⊢
    by_cases hle : n ≤ f r
    · rcases ih hle with ⟨m, ham, hmr, hfm⟩
      exact ⟨m, ham, by omega, hfm⟩
    · rcases hf.step r with hs | hs
      · omega
      · refine ⟨r + 1, by omega, Nat.le_refl _, by omega⟩

/-- If `n < f b`, the last index mapped to `n` lies strictly before `b`. -/
theorem StutterMap.last_lt {f : Nat → Nat} (hf : StutterMap f) {b n : Nat}
    (hlt : n < f b) : ∃ j, j < b ∧ f j = n ∧ f (j + 1) = n + 1 := by
  rcases hf.last n with ⟨j, hfj, hfj1⟩
  have hjb : j < b := by
    refine Classical.byContradiction fun hge => ?_
    have hle : f b ≤ f j := hf.mono (by omega)
    omega
  exact ⟨j, hjb, hfj, hfj1⟩

/-! ## LTL + Past Syntax and Indexed Satisfaction -/
end X
