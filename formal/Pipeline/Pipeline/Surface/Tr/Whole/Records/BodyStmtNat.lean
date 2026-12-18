import Pipeline.Surface.Tr.Whole.Records.BodyStmtDraw
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardFields

/-! F0019, #440. Build scalar and nested Nat destinations for let
bindings. Ported from induct-expr at 652a5793 (BodyExpr.toNatTerm,
BodyExprCollection.mapLayout and the conversion proof of BodyExprNat).
Use the existing statement set layout for this dependency graph. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Destination
open _root_.Surface TypedTLA
open BodyExpr (layoutMore fieldAt)
open Front (lay layDepth)
open BodyLimits (conversion)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k : Nat} {sp : Span}

theorem toNatTerm (x : Var) (a : Tm Φ Γ .int) : ∃ b, toNat x a = .ok b := by
  obtain ⟨b,ok⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Γ.extend x .int)
    (x := x) (ξ := .int) (by simp [TyEnv.extend])
  unfold toNat
  split
  · split
    · exact ⟨_,rfl⟩
    · simp only [ok,Bind.bind,Except.bind]; exact ⟨_,rfl⟩
  · simp only [ok,Bind.bind,Except.bind]; exact ⟨_,rfl⟩

private theorem mapLayout {st : Check.St} {k t : Check.Ty} {τ}
    (h : lay st layDepth (.map k t) = some τ) :
    ∃ κ υ, τ = .map κ υ ∧ lay st layDepth k = some κ ∧ lay st layDepth t = some υ := by
  rw [show layDepth = (layDepth-1)+1 from rfl,lay] at h
  cases key : lay st (layDepth-1) k with
  | none => rw [key] at h; contradiction
  | some κ =>
    rw [key] at h
    cases val : lay st (layDepth-1) t with
    | none => rw [val] at h; contradiction
    | some υ =>
      rw [val] at h
      cases h
      exact ⟨κ,υ,rfl,layoutMore (Nat.sub_le ..) key,layoutMore (Nat.sub_le ..) val⟩

private theorem valueSlot (c : Cx) (n : Nat) :
    c.temp s!"natValue{n}" ≠ c.temp s!"natElement{n}" := by
  intro eq
  have letter := congrArg (fun v : String => v.toList[4]?) eq
  simp only [Cx.temp,generated,String.toList_append] at letter
  cases letter

private theorem checkedParts {xs : List (Check.Ty × Check.Ty)}
    (ok : (do for (x,y) in xs do conversion cx sp k x y
              pure () : BodyLimits.Result) = .ok ()) :
    ∀ (x y : Check.Ty), (x,y) ∈ xs → conversion cx sp k x y = .ok () := by
  induction xs with
  | nil => simp
  | cons head xs ih =>
    obtain ⟨a,b⟩ := head
    rw [List.forIn_cons] at ok
    cases h : conversion cx sp k a b with
    | error _ => simp [h,Bind.bind,Except.bind] at ok
    | ok r =>
      cases r
      simp only [h,bind_pure_comp] at ok
      intro x y mem
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq; exact h
      · exact ih ok _ _ mem

private theorem buildParts {α β : Type} {xs : List α}
    {f : α → β → E (ForInStep β)} {init : β}
    (step : ∀ a ∈ xs, ∀ b, ∃ r, f a b = .ok r) :
    ∃ r, forIn xs init f = .ok r := by
  induction xs generalizing init with
  | nil => exact ⟨_,rfl⟩
  | cons a xs ih =>
    obtain ⟨r,ok⟩ := step a (by simp) init
    rw [List.forIn_cons,ok]
    cases r with
    | done => exact ⟨_,rfl⟩
    | yield b => exact ih (init := b) (fun x h => step x (List.mem_cons_of_mem _ h))

private theorem optionPart {t : Check.Ty} {τ : Ty}
    (h : lay cx.st layDepth (.option t) = some τ) :
    ∃ σ, τ = .sum .bool σ ∧ lay cx.st layDepth t = some σ := by
  rw [show layDepth = (layDepth-1)+1 from rfl,lay] at h
  cases elem : lay cx.st (layDepth-1) t with
  | none => rw [elem] at h; contradiction
  | some σ =>
    rw [elem] at h
    cases h
    exact ⟨σ,rfl,layoutMore (Nat.sub_le ..) elem⟩

private theorem finishParts {α β : Type} {xs : List α}
    {f : α → β → E (ForInStep β)} {init : β} {δ : Type} {g : β → E δ}
    (step : ∀ a ∈ xs, ∀ b, ∃ r, f a b = .ok r) (done : ∀ b, ∃ r, g b = .ok r) :
    ∃ r, (forIn xs init f >>= g) = .ok r := by
  obtain ⟨b,ok⟩ := buildParts (init := init) step
  rw [ok]
  exact done b

/-- Each recursive call consumes one level of the scan's conversion
budget. The destination layout supplies the term types, including the
tuple projection at each visited index. The scan uses its context only
for error reporting, so the translator may have extended its locals. -/
theorem natPartsTerm {base : Cx} {src dst : Check.Ty} {τ : Ty}
    (scan : conversion base sp k src dst = .ok ())
    (layout : lay cx.st layDepth dst = some τ) (v : Tm Φ Γ τ) :
    ∃ r, natParts cx k Γ src dst ⟨τ,v⟩ = .ok r := by
  induction k generalizing Γ src dst τ with
  | zero => contradiction
  | succ k ih =>
    rw [natParts.eq_def]
    rw [BodyLimits.conversion.eq_def] at scan
    dsimp only at scan ⊢
    split
    · exact ⟨_,rfl⟩
    rename_i ne
    simp only [ne] at scan
    split
    · cases layout; exact ⟨_,rfl⟩
    · cases layout; exact ⟨_,rfl⟩
    · rename_i a b
      obtain ⟨σ,rfl,inner⟩ := optionPart layout
      let x := cx.temp s!"natElement{k}"
      obtain ⟨arg,ok⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Γ.extend x σ)
        (x := x) (ξ := σ) (by simp [TyEnv.extend])
      obtain ⟨r,run⟩ := ih (src := a) scan inner arg
      dsimp only [x] at ok run
      cases r <;> simp only [ok,run,Tm.at?,Bind.bind,Except.bind,pure,Except.pure] <;> exact ⟨_,rfl⟩
    · rename_i a b
      obtain ⟨σ,rfl,inner⟩ := Picks.setLayout layout
      let x := cx.temp s!"natElement{k}"
      obtain ⟨arg,ok⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Γ.extend x σ)
        (x := x) (ξ := σ) (by simp [TyEnv.extend])
      obtain ⟨r,run⟩ := ih (src := a) scan inner arg
      dsimp only [x] at ok run
      cases r <;> simp only [ok,run,Tm.at?,Bind.bind,Except.bind,pure,Except.pure] <;> exact ⟨_,rfl⟩
    · rename_i key a key' b
      obtain ⟨κ,σ,rfl,_,inner⟩ := mapLayout layout
      let x := cx.temp s!"natElement{k}"
      let m := cx.temp s!"natValue{k}"
      let Δ := Γ.extend m (.map κ σ)
      obtain ⟨mv,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Δ.extend x κ)
        (x := m) (ξ := .map κ σ) (by simp only [Δ,TyEnv.extend,m,x,valueSlot,↓reduceIte])
      obtain ⟨keyTerm,hit⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Δ.extend x κ)
        (x := x) (ξ := κ) (by simp [TyEnv.extend])
      obtain ⟨_,base⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Δ)
        (x := m) (ξ := .map κ σ) (by simp [Δ,TyEnv.extend])
      obtain ⟨r,run⟩ := ih (src := a) scan inner (Tm.mapIdx mv keyTerm)
      dsimp only [Δ,x,m] at read hit base run
      cases r <;> simp only [read,hit,base,run,Tm.at?,Bind.bind,Except.bind,pure,Except.pure] <;> exact ⟨_,rfl⟩
    · rename_i as bs
      split
      · exact ⟨_,rfl⟩
      obtain ⟨ts,rfl,mapped,items⟩ := BodyStmt.Guard.tupleLayout layout
      let x := cx.temp s!"natTuple{k}"
      let Δ := Γ.extend x (Front.tupTy ts)
      obtain ⟨whole,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Δ)
        (x := x) (ξ := Front.tupTy ts) (by simp [Δ,TyEnv.extend])
      have checks := checkedParts (cx := base) (sp := sp) (k := k) (xs := as.zip bs) scan
      dsimp only [Δ,x] at read
      simp only [mapped,read,Bind.bind,Except.bind]
      apply finishParts
      · rintro ⟨⟨a,b⟩,i⟩ mem ps
        obtain ⟨_,bound,pair⟩ := List.mem_zipIdx mem
        have checked := checks a b (by rw [pair]; exact List.getElem_mem _)
        rw [List.getElem_zip] at pair
        have hit : bs[i]? = some b := by
          have eq := congrArg Prod.snd pair
          simp only [Nat.sub_zero] at eq
          rw [List.getElem?_eq_getElem (by simp [List.length_zip] at bound; omega)]
          exact congrArg some eq.symm
        obtain ⟨σ,index,inner⟩ := items i b hit
        obtain ⟨item,project⟩ := fieldAt index whole
        obtain ⟨r,run⟩ := ih checked inner item
        dsimp only [Δ,x] at project run
        cases r <;> simp only [project,run] <;> exact ⟨_,rfl⟩
      · intro ps; cases ps <;> exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

theorem natMeetTerm {base : Cx} {src dst : Check.Ty} {τ : Ty}
    (scan : conversion base sp 64 src dst = .ok ())
    (layout : lay cx.st layDepth dst = some τ) (a : Tm Φ Γ τ) :
    ∃ b, natMeet cx src dst ⟨τ,a⟩ = .ok ⟨τ,b⟩ := by
  let x := cx.temp "natMap"
  obtain ⟨v,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Γ.extend x τ)
    (x := x) (ξ := τ) (by simp [TyEnv.extend])
  obtain ⟨r,run⟩ := natPartsTerm scan layout v
  dsimp only [x] at read run
  cases r <;> simp only [natMeet,read,run,Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Destination
