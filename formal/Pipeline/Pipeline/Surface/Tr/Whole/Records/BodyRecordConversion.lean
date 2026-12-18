import Pipeline.Surface.Tr.Whole.Records.BodyRecordStructScan
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardFields

/-! F0019, #440. Nested Nat conversions at written destinations.
The scan bounds recursion on source and destination types. The
translated child already has the destination layout. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open Front (CTy lay layDepth)
open BodyLimits (conversion)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {src dst : CTy} {τ : Ty}
  {k n : Nat} {e : SExpr}

def PartsAt (c : Cx) (n : Nat) (src dst : CTy) (τ : Ty) : Prop :=
  ∀ {Φ Γ} (a : Tm Φ Γ τ), ∃ p, natParts c n Γ src dst ⟨τ,a⟩ = .ok p

theorem PartsAt.same : PartsAt c (n+1) dst dst τ := by
  intro Φ Γ a
  refine ⟨none,?_⟩
  rw [natParts.eq_def]
  simp [pure,Except.pure]

private theorem boundRead (x : Var) (τ : Ty) :
    ∃ a, varAt (Φ := Φ) (Γ := Γ.extend x τ) x τ = .ok a :=
  BodyStmt.Guard.variableRead (by simp [TyEnv.extend])

theorem PartsAt.narrow (fromInt : src = .int ∨ ∃ lo hi, src = .range lo hi) :
    PartsAt c (n+1) src .nat .int := by
  intro Φ Γ a
  rcases fromInt with rfl | ⟨_,_,rfl⟩
  all_goals
    rw [natParts]
    refine ⟨some (Tm.le (Tm.intLit 0) a),?_⟩
    simp [Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]

theorem PartsAt.option (child : PartsAt c n src dst τ) :
    PartsAt c (n+1) (.option src) (.option dst) (.sum .bool τ) := by
  intro Φ Γ a
  obtain ⟨v,read⟩ := boundRead (Φ := Φ) (Γ := Γ) (c.temp s!"natElement{n}") τ
  obtain ⟨p,ok⟩ := child v
  rw [natParts]
  dsimp only
  split
  · exact ⟨_,rfl⟩
  cases p <;> simp only [read,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,
    ↓reduceDIte] <;> exact ⟨_,rfl⟩

theorem PartsAt.set (child : PartsAt c n src dst τ) :
    PartsAt c (n+1) (.set src) (.set dst) (.set τ) := by
  intro Φ Γ a
  obtain ⟨v,read⟩ := boundRead (Φ := Φ) (Γ := Γ) (c.temp s!"natElement{n}") τ
  obtain ⟨p,ok⟩ := child v
  rw [natParts]
  dsimp only
  split
  · exact ⟨_,rfl⟩
  cases p <;> simp only [read,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,
    ↓reduceDIte] <;> exact ⟨_,rfl⟩

/-- A map value is read with the key in scope. The generated map
binder remains visible there, regardless of the source locals. -/
theorem PartsAt.map {left right : CTy} {κ : Ty} (child : PartsAt c n src dst τ) :
    PartsAt c (n+1) (.map left src) (.map right dst) (.map κ τ) := by
  intro Φ Γ a
  let x := c.temp s!"natElement{n}"
  let m := c.temp s!"natValue{n}"
  let Δ := Γ.extend m (.map κ τ)
  have ne : m ≠ x := by
    simp [m,x,Cx.temp,generated,String.append_left_inj]
    intro eq
    change String.ofList (("natValue" ++ toString n).toList.flatMap _) =
      String.ofList (("natElement" ++ toString n).toList.flatMap _) at eq
    simp only [String.toList_append,List.flatMap_append,String.ofList_inj] at eq
    exact (by decide : "natValue".toList ≠ "natElement".toList) (List.append_cancel_right eq)
  obtain ⟨key,get⟩ := boundRead (Φ := Φ) (Γ := Δ) x κ
  obtain ⟨mv,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Δ.extend x κ)
    (x := m) (ξ := .map κ τ) (by simp [Δ,TyEnv.extend,ne])
  obtain ⟨_,whole⟩ := boundRead (Φ := Φ) (Γ := Γ) m (.map κ τ)
  obtain ⟨p,ok⟩ := child (Tm.mapIdx mv key)
  dsimp only [Δ,x,m] at read whole get ok
  rw [natParts]
  dsimp only
  split
  · exact ⟨_,rfl⟩
  cases p <;> simp only [read,whole,get,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,
    ↓reduceDIte] <;> exact ⟨_,rfl⟩

private theorem afterFields {α β γ : Type} {items : List α} {init : β}
    {step : α → β → E (ForInStep β)} {finish : β → E γ}
    (each : ∀ x ∈ items, ∀ b, ∃ next, step x b = .ok (.yield next))
    (done : ∀ b, ∃ v, finish b = .ok v) :
    ∃ v, (forIn items init step >>= finish) = .ok v := by
  induction items generalizing init with
  | nil => exact done init
  | cons x xs ih =>
    obtain ⟨next,run⟩ := each x (by simp) init
    rw [List.forIn_cons,run]
    exact ih (init := next) (fun y mem => each y (List.mem_cons_of_mem _ mem))

theorem PartsAt.tuple {as_ bs : List CTy}
    (layout : lay c.st layDepth (.tuple bs) = some τ)
    (child : ∀ a b, (a,b) ∈ as_.zip bs → ∀ {σ},
      lay c.st layDepth b = some σ → PartsAt c n a b σ) :
    PartsAt c (n+1) (.tuple as_) (.tuple bs) τ := by
  intro Φ Γ v
  obtain ⟨ts,rfl,types,slots⟩ := BodyStmt.Guard.tupleLayout (a := c) layout
  obtain ⟨whole,read⟩ := boundRead (Φ := Φ) (Γ := Γ) (c.temp s!"natTuple{n}") (Front.tupTy ts)
  rw [natParts]
  dsimp only
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  rw [types]
  simp only [Bind.bind,Except.bind,read]
  apply afterFields
  · rintro ⟨⟨a,b⟩,i⟩ mem ps
    obtain ⟨j,entry⟩ := List.mem_iff_getElem?.mp mem
    simp only [List.getElem?_zipIdx,Nat.zero_add,Option.map_eq_some_iff,Prod.mk.injEq] at entry
    obtain ⟨pair,hit,rfl,rfl⟩ := entry
    have member := List.mem_of_getElem? hit
    obtain ⟨len,idx⟩ := List.getElem?_eq_some_iff.mp hit
    rw [List.getElem_zip] at idx
    have lt := List.getElem?_eq_some_iff.mpr ⟨_,(Prod.mk.inj idx).2⟩
    obtain ⟨σ,atSlot,layB⟩ := slots _ _ lt
    obtain ⟨a',proj⟩ := BodyExpr.fieldAt atSlot whole
    obtain ⟨p,ok⟩ := child _ _ member layB a'
    cases p <;> simp only [proj,ok,pure,Except.pure] <;> exact ⟨_,rfl⟩
  · intro ps
    cases ps <;> exact ⟨_,rfl⟩

/-- The scan and translator walk the same type pairs. Only the
destination layout is needed, since the child already translated
at that layout before the nested test is built. -/
theorem PartsAt.ofScan {sc : Cx} {s : Span}
    (scan : conversion sc s n src dst = .ok ())
    (layout : lay c.st layDepth dst = some τ) : PartsAt c n src dst τ := by
  induction n generalizing src dst τ with
  | zero => contradiction
  | succ n ih =>
    rw [conversion.eq_def] at scan
    dsimp only at scan
    split at scan
    · have eq : src = dst := eq_of_beq (by assumption)
      subst src
      intro Φ Γ v
      exact PartsAt.same v
    rename_i diff
    have peel : layDepth = (layDepth-1)+1 := rfl
    split at scan
    · rename_i a b
      rw [peel,lay] at layout
      cases slot : lay c.st (layDepth-1) b with
      | none => rw [slot] at layout; contradiction
      | some υ =>
        rw [slot] at layout
        cases layout
        apply PartsAt.set
        intro Φ Γ v
        exact ih scan (BodyExpr.layoutMore (Nat.sub_le layDepth 1) slot) v
    · rename_i a b
      rw [peel,lay] at layout
      cases slot : lay c.st (layDepth-1) b with
      | none => rw [slot] at layout; contradiction
      | some υ =>
        rw [slot] at layout
        cases layout
        apply PartsAt.option
        intro Φ Γ v
        exact ih scan (BodyExpr.layoutMore (Nat.sub_le layDepth 1) slot) v
    · rename_i left a right b
      rw [peel,lay] at layout
      cases key : lay c.st (layDepth-1) right with
      | none => rw [key] at layout; contradiction
      | some κ =>
        rw [key] at layout
        cases slot : lay c.st (layDepth-1) b with
        | none => rw [slot] at layout; contradiction
        | some υ =>
          rw [slot] at layout
          cases layout
          apply PartsAt.map
          intro Φ Γ v
          exact ih scan (BodyExpr.layoutMore (Nat.sub_le layDepth 1) slot) v
    · apply PartsAt.tuple layout
      intro a b mem σ layB
      obtain ⟨_,loop,_⟩ := BodyLimits.splitRun scan
      exact ih (BodyLimits.eachScan (f := fun pair : CTy × CTy =>
        conversion sc s n pair.1 pair.2) loop (a,b) mem) layB
    · rename_i noSet noOption noMap noTuple
      intro Φ Γ v
      rw [natParts.eq_def]
      simp only [diff,Bool.false_eq_true,↓reduceIte]
      split
      · cases layout; exact ⟨_,rfl⟩
      · cases layout; exact ⟨_,rfl⟩
      · exact False.elim (noOption _ _ rfl rfl)
      · exact False.elim (noSet _ _ rfl rfl)
      · exact False.elim (noMap _ _ _ _ rfl rfl)
      · exact False.elim (noTuple _ _ rfl rfl)
      · exact ⟨_,rfl⟩

theorem PartsAt.meet (parts : PartsAt c 64 src dst τ) (a : Tm Φ Γ τ) :
    ∃ b, natMeet c src dst ⟨τ,a⟩ = .ok ⟨τ,b⟩ := by
  obtain ⟨v,read⟩ := boundRead (Φ := Φ) (Γ := Γ) (c.temp "natMap") τ
  obtain ⟨p,ok⟩ := parts v
  unfold natMeet
  cases p <;> simp only [read,ok,Bind.bind,Except.bind,pure,Except.pure] <;> exact ⟨_,rfl⟩

theorem nestedDestination (nested : natNested dst = true)
    (plain : c.wantAtRec c.unit e.sp = none) (read : c.tyAtRec c.unit e.sp = some src)
    (ready : BodyExpr.Ready k Φ Γ c e τ) (parts : PartsAt c 64 src dst τ) :
    ∃ a, trDest (k+2) Φ Γ c dst τ e = .ok a := by
  obtain ⟨v,atTy⟩ := ready.2
  obtain ⟨a,ok⟩ := parts.meet v
  refine ⟨a,?_⟩
  rw [trDest]
  simp [plain,nested,read,atTy,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
