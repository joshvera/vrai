import Pipeline.Surface.Tr.Pattern
import Pipeline.Surface.Tr.Whole.Records.BodyLimits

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

variable {a : Cx}

/-- The scanner compares the last segment against the same constructor
table as the translator, even under a deeper pattern context. -/
private theorem namesAt {cs} (same : a.st = c.st) (read : c.ctorInfo ty = .ok cs) :
    cs = (BodyLimits.ctors a ty).map (fun k => (k.name,k.fields)) := by
  cases ty <;> simp only [Cx.ctorInfo,BodyLimits.ctors,same] at * <;> try contradiction
  · split at read <;> try contradiction
    rename_i eq
    rw [eq]
    cases read
    rfl
  · cases read
    rfl

theorem constructorSeen {fs} (same : a.st = c.st)
    (ctor : ctorOf c ty p = .ok (some (i,fs,pts))) :
    p.segments.getLast?.any (fun x => (BodyLimits.ctors a ty).any (·.name == x.text)) = true := by
  unfold ctorOf at ctor
  cases read : c.ctorInfo ty with
  | error msg =>
    rw [read] at ctor
    simp only [Bind.bind, Except.bind] at ctor
    repeat' first | split at ctor | cases ctor
  | ok cs =>
    rw [read] at ctor
    have found : ∃ k ∈ cs, p.segments.getLast?.map (·.text) = some k.1 := by
      cases hit : cs.zipIdx.find? (fun pair =>
          p.segments.getLast?.map (·.text) == some pair.1.1) with
      | none =>
        simp only [Bind.bind, Except.bind, hit] at ctor
        repeat' first | split at ctor | cases ctor
      | some pair =>
        obtain ⟨⟨x,fields⟩,j⟩ := pair
        obtain ⟨_,_,eq⟩ := List.mem_zipIdx (List.mem_of_find?_eq_some hit)
        have last := List.find?_some hit
        exact ⟨(x,fields),eq.symm ▸ List.getElem_mem _,eq_of_beq last⟩
    rw [namesAt same read] at found
    obtain ⟨k,mem,last⟩ := found
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨y,e,t⟩ := Option.map_eq_some_iff.mp last
    exact (Option.any_eq_true _ _).mpr ⟨y,e,List.any_eq_true.mpr ⟨x,h,beq_iff_eq.mpr t.symm⟩⟩

theorem bareConstructorRoom {fs} (same : a.st = c.st)
    (ctor : ctorOf c ty p = .ok (some (i,fs,pts)))
    (scan : BodyLimits.pattern a false n ty (.mk (.path p) s) = .ok ()) : 3 ≤ n := by
  have hit := constructorSeen same ctor
  match n with
  | 0 => rw [BodyLimits.pattern.eq_def] at scan; contradiction
  | 1 | 2 =>
    rw [BodyLimits.pattern.eq_def] at scan
    simp only [hit, ↓reduceIte] at scan
    contradiction
  | _+3 => omega

theorem bareConstructorScanned (same : a.st = c.st)
    (ctor : ctorOf c ty p = .ok (some (i,[],pts)))
    (scan : BodyLimits.pattern a false n ty (.mk (.path p) s) = .ok ())
    {v : Open Φ (Front.sumTy pts)} (read : ∃ x, v Γ = .ok x) :
    ∃ r, matchPat n c (.mk (.path p) s) ty (Front.sumTy pts) v = .ok r ∧
      r.lets = [] ∧ r.cx = c.deeper ∧ ∃ test, r.cond Γ = .ok test :=
  bareConstructorReady ctor (bareConstructorRoom same ctor scan) read

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
