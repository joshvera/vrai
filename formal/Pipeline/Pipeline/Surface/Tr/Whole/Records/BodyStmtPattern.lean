import Pipeline.Surface.Tr.Pattern

/-! F0019, #440. Fuel spent by a path that resolves to a fieldless
constructor. Even its empty payload goes through `subPats`. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA

variable {c : Cx} {ty : Check.Ty} {p : _root_.Surface.Path} {s : Span}
  {i n : Nat} {pts : List Ty} {Φ : FnTyEnv} {τ : Ty} {v : Open Φ τ}

theorem bareConstructorShort (ctor : ctorOf c ty p = .ok (some (i, [], pts))) (short : n < 3) :
    matchPat n c (.mk (.path p) s) ty τ v = .error exhausted := by
  match n with
  | 0 => rfl
  | 1 | 2 =>
    rw [matchPat.eq_def]
    simp only [ctor, Bind.bind, Except.bind]
    rfl
  | _+3 => omega

/-- A resolved constructor witnesses at least one payload type, even
when its own field list is empty. -/
theorem ctorPayloadsNonempty {fs} (ctor : ctorOf c ty p = .ok (some (i, fs, pts))) :
    pts ≠ [] := by
  intro empty
  subst pts
  cases ty <;> simp only [ctorOf, Cx.ctorInfo, Cx.payloadTys, Cx.ctors, Bind.bind,
    Except.bind, pure, Except.pure] at ctor <;> try solve | cases ctor
  case' def_ id =>
    split at ctor <;> try solve | cases ctor
    rename_i cs eq
    cases cs
    · simp [eq] at ctor
    simp only [eq, List.map_cons] at ctor
  all_goals
    split at ctor <;> try solve | cases ctor
    split at ctor <;> try solve | cases ctor
    rename_i lay
    cases ctor
    rw [List.mapM_cons] at lay
    simp only [Bind.bind, Except.bind] at lay
    repeat' first | split at lay | cases lay

variable {Γ : TyEnv}

private theorem ctorChain (tmp : Var) (i k : Nat) (nonempty : pts ≠ [])
    (x : Tm Φ Γ (Front.sumTy pts)) :
    ∃ test, Tr.chain tmp (fun j => ⟨generated "ignore",
      fun _ _ => pure (Tm.boolLit (decide (j = i)))⟩) pts k Γ x = .ok test := by
  induction pts generalizing Γ k with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => rw [Tr.chain]; exact ⟨_,rfl⟩
    | cons b bs =>
      let t := Front.sumTy (b :: bs)
      have fresh : ∃ y, varAt (Φ := Φ) (Γ := Γ.extend tmp t) tmp t = .ok y := by
        unfold varAt Tm.var
        split <;> rename_i he <;> simp [TyEnv.extend] at he
        cases he
        simp [Bind.bind, Except.bind, STm.at, Tm.at?, pure, Except.pure]
      obtain ⟨y,get⟩ := fresh
      obtain ⟨test,next⟩ := ih (k+1) (by simp) y
      rw [Tr.chain]
      dsimp only
      rw [get]
      simp only [Bind.bind, Except.bind, pure, Except.pure] at next ⊢
      rw [next]
      exact ⟨_,rfl⟩

/-- The fieldless case of the pattern child. A readable scrutinee at the
sum layout gives an executable test, no lets and the deeper context. -/
theorem bareConstructorReady (ctor : ctorOf c ty p = .ok (some (i, [], pts))) (room : 3 ≤ n)
    {input : Open Φ (Front.sumTy pts)} (read : ∃ x, input Γ = .ok x) :
    ∃ r, matchPat n c (.mk (.path p) s) ty (Front.sumTy pts) input = .ok r ∧
      r.lets = [] ∧ r.cx = c.deeper ∧ ∃ test, r.cond Γ = .ok test := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [Nat.add_comm, matchPat.eq_def]
  simp only [ctor, Bind.bind, Except.bind]
  refine ⟨_,rfl,rfl,rfl,?_⟩
  let sv : Open Φ (Front.sumTy pts) := fun Δ => do
    (← input Δ).at? (Front.sumTy pts) "a variant"
  change ∃ test, (if pts.length = 1 then (trueO, true) else
    (isCtor (generated "m") pts i sv, false)).1 Γ = .ok test
  split
  · exact ⟨_,rfl⟩
  · obtain ⟨x,h⟩ := read
    simp only [isCtor, sv, h, Bind.bind, Except.bind, Tm.at?, ↓reduceDIte, pure, Except.pure]
    exact ctorChain (generated "m") i 0 (ctorPayloadsNonempty ctor) x

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
