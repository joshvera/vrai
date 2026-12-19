import Pipeline.Surface.Tr.Whole.Records.BodyLayoutTerms

/-! F0019, #440. Generated checks for sets, options, sequences
and maps. The value predicate for a map runs at an actual lookup under
the key binder, even when there is no key predicate. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface TypedTLA
open Front (CTy lay layDepth tupTy sumTy)
open BodyStmt

variable {c : Cx} {n : Nat} {τ σ : Ty} {v : Subject} {t u : CTy}

theorem full {d : Nat} (le : d ≤ layDepth) (h : lay c.st d t = some τ) :
    lay c.st layDepth t = some τ ∧ c.lay t = .ok τ := by
  have ok := BodyExpr.layoutMore le h
  exact ⟨ok,by rw [Cx.lay,ok]; rfl⟩

theorem atSelf {Γ : TyEnv} (a : Tm .empty Γ τ) (msg : String) :
    STm.at (⟨τ,a⟩ : STm .empty Γ) τ msg = .ok a := by
  simp only [STm.at,Tm.at?,↓reduceDIte]
  rfl

theorem setCheck (layT : lay c.st layDepth t = some τ) (child : Builds c n t)
    (active : natNested (.set t) = false) (v : Subject) :
    Checks (n+1) v (.set τ) (tyOk c c.unit (n+1) (.set t) v) := by
  let x := generated "type" (toString n)
  obtain ⟨q,run,ok⟩ := child layT (fun _ => Tm.var x)
  dsimp only [x] at run
  rw [tyOk]
  simp only [active,Bool.false_eq_true,↓reduceIte,(full (c := c) (Nat.le_refl _) layT).2,run,
    Bind.bind,Except.bind,pure,Except.pure]
  cases q with
  | none => exact nothing
  | some p =>
    refine ⟨_,rfl,?_⟩
    intro _ eq Γ usable
    obtain ⟨s,read⟩ := usable.here
    cases eq
    obtain ⟨body,check⟩ := ok p rfl _ (Stable.bound Γ n τ)
    exact ⟨Tm.forallIn x s body,by simp only [read,atSelf,check]; rfl⟩

theorem optionCheck (layT : lay c.st layDepth t = some τ) (child : Builds c n t)
    (active : natNested (.option t) = false) (v : Subject) :
    Checks (n+1) v (.sum .bool τ) (tyOk c c.unit (n+1) (.option t) v) := by
  let x := generated "type" (toString n)
  obtain ⟨q,run,ok⟩ := child layT (fun _ => Tm.var x)
  dsimp only [x] at run
  rw [tyOk]
  simp only [active,Bool.false_eq_true,↓reduceIte,(full (c := c) (Nat.le_refl _) layT).2,run,
    Bind.bind,Except.bind,pure,Except.pure]
  cases q with
  | none => exact nothing
  | some p =>
    refine ⟨_,rfl,?_⟩
    intro _ eq Γ usable
    obtain ⟨s,read⟩ := usable.here
    cases eq
    obtain ⟨body,check⟩ := ok p rfl _ (Stable.bound Γ n τ)
    exact ⟨Tm.matchSum s (generated "ignore") (Tm.boolLit true) x body,by simp only [read,atSelf,check]; rfl⟩

theorem sequenceCheck (layT : lay c.st layDepth t = some τ) (child : Builds c n t)
    (active : natNested (.seq t) = false) (v : Subject) :
    Checks (n+1) v (.seq τ) (tyOk c c.unit (n+1) (.seq t) v) := by
  let x := generated "type" (toString n)
  obtain ⟨q,run,ok⟩ := child layT (fun _ => Tm.var x)
  dsimp only [x] at run
  rw [tyOk]
  simp only [active,Bool.false_eq_true,↓reduceIte,(full (c := c) (Nat.le_refl _) layT).2,run,
    Bind.bind,Except.bind,pure,Except.pure]
  cases q with
  | none => exact nothing
  | some p =>
    refine ⟨_,rfl,?_⟩
    intro _ eq Γ usable
    obtain ⟨s,read⟩ := usable.here
    cases eq
    obtain ⟨body,check⟩ := ok p rfl _ (Stable.bound Γ n τ)
    obtain ⟨xs,elems⟩ := seqElements (distinctSeqNames (toString n)) s
    exact ⟨Tm.forallIn x xs body,by simp only [read,atSelf,elems,check]; rfl⟩

theorem mapCheck (key : lay c.st layDepth t = some τ) (val : lay c.st layDepth u = some σ)
    (keys : Builds c n t) (vals : Builds c n u) (active : natNested (.map t u) = false)
    (v : Subject) : Checks (n+1) v (.map τ σ) (tyOk c c.unit (n+1) (.map t u) v) := by
  let x := generated "type" (toString n)
  let vm : Open .empty (.map τ σ) := fun Γ => do (← v Γ).at (.map τ σ) "a map"
  let lookup : Subject := fun Γ => do return ⟨σ, Tm.mapIdx (← vm Γ) (← varAt x τ)⟩
  obtain ⟨pk,kr,kok⟩ := keys key (fun _ => Tm.var x)
  obtain ⟨pv,vr,vok⟩ := vals val lookup
  have usable (Γ : TyEnv) (read : Stable (n+1) v (.map τ σ) Γ) :
      ∀ p ∈ [pk,pv].filterMap id, Runs p (Γ.extend x τ) := by
    intro p mem
    obtain ⟨q,hq,eq⟩ := List.mem_filterMap.mp mem
    rcases List.mem_cons.mp hq with rfl | last
    · exact kok p eq _ (Stable.bound Γ n τ)
    · cases List.mem_singleton.mp last
      apply vok p eq
      intro Δ h
      obtain ⟨a,run⟩ := read Δ h.outer
      obtain ⟨k,get⟩ := Guard.variableRead (Φ := .empty) (Γ := Δ) (x := x) (ξ := τ) h.key
      exact ⟨Tm.mapIdx a k,by simp [lookup,vm,run,get,atSelf,Bind.bind,Except.bind,pure,Except.pure]⟩
  rw [tyOk]
  simp only [active,Bool.false_eq_true,↓reduceIte,
    (full (c := c) (Nat.le_refl _) key).2,(full (c := c) (Nat.le_refl _) val).2]
  dsimp only [x,lookup,vm,Bind.bind,Except.bind] at vr kr ⊢
  rw [kr,vr]
  dsimp only
  cases eq : [pk,pv].filterMap id with
  | nil => exact nothing
  | cons a as =>
    rw [eq] at usable
    refine ⟨_,rfl,?_⟩
    rintro _ h Γ read
    cases h
    obtain ⟨body,check⟩ := conjunction (usable Γ read)
    obtain ⟨m,run⟩ := read.here
    dsimp only [x] at check
    exact ⟨Tm.forallIn x (Tm.mapDom m) body,by simp only [run,atSelf,check]; rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
