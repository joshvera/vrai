import Pipeline.Surface.Tr.Whole.Records.BodyLayoutCollections

/-! F0019, #440. Keep one list of generated tests per constructor.
A nullary constructor or a row of unrestricted fields contributes an empty
list but still occupies its original position in the sum. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface TypedTLA
open Front (CTy lay layDepth tupTy sumTy)
open BodyStmt

variable {c : Cx} {n i d : Nat} {cs : List Check.Ctor} {pts : List Ty}
  {k : Check.Ctor} {name : String}

def row (c : Cx) (n : Nat) (k : Check.Ctor) : E (List Test) := do
  let ts ← k.fields.mapM (c.lay ·.ty)
  let fs ← k.fields.zipIdx.mapM fun (f,j) =>
    tyOk c c.unit n f.ty (fieldS ts j (fun _ => Tm.var (generated "typePayload" (toString n))))
  pure (fs.filterMap id)

def Row (pts : List Ty) (n i : Nat) (ps : List Test) : Prop :=
  ∀ τ, pts[i]? = some τ → ∀ Γ : TyEnv, ∀ p ∈ ps,
    Runs p (Γ.extend (generated "typePayload" (toString n)) τ)

theorem buildRows (le : d ≤ layDepth) (ok : Front.layCtors c.st d cs = some pts)
    (children : ∀ k ∈ cs, ∀ f ∈ k.fields, Builds c n f.ty) :
    ∃ rows, cs.mapM (row c n) = .ok rows ∧
      (rows.all (·.isEmpty) = false → pts ≠ []) ∧
      ∀ i ps, rows[i]? = some ps → Row pts n i ps := by
  obtain ⟨_,slots⟩ := Guard.payloads (a := c) le ok
  have step : ∀ i k, cs[i]? = some k → ∃ ps, row c n k = .ok ps ∧ Row pts n i ps := by
    intro j ctor hit
    obtain ⟨ts,item,all,layout⟩ := slots j ctor hit
    obtain ⟨qs,run,ready⟩ := fields layout (children _ (List.mem_of_getElem? hit))
      (fun _ => Tm.var (generated "typePayload" (toString n)))
    refine ⟨qs.filterMap id,?_,?_⟩
    · unfold row
      simp only [all,Bind.bind,Except.bind] at run ⊢
      rw [run]
      rfl
    · intro τ found Γ
      cases item.symm.trans found
      exact ready _ (Stable.payload Γ n (tupTy ts))
  obtain ⟨rows,built,len,valid⟩ := batch step
  refine ⟨rows,built,?_,valid⟩
  intro active empty
  cases cs with
  | nil => simp at len; simp [len] at active
  | cons k ks =>
    obtain ⟨_,hit,_⟩ := slots 0 k rfl
    simp [empty] at hit

def arms (n : Nat) (rows : List (List Test)) (i : Nat) :
    (y : Var) × ((t : Ty) → (Γ : TyEnv) → E (Tm .empty (Γ.extend y t) .bool)) :=
  match rows[i]? with
  | some [] | none => ⟨generated "ignore", fun _ _ => pure (Tm.boolLit true)⟩
  | some fs => ⟨generated "typePayload" (toString n), fun t Γ =>
      andsO fs (Γ.extend (generated "typePayload" (toString n)) t)⟩

theorem branch {rows : List (List Test)}
    (valid : ∀ i ps, rows[i]? = some ps → Row pts n i ps) (i : Nat) (τ : Ty)
    (hit : pts[i]? = some τ) (Γ : TyEnv) : Guard.ArmOK (arms n rows (0+i)) τ Γ := by
  rw [Nat.zero_add,arms]
  cases found : rows[i]? with
  | none => exact ⟨_,rfl⟩
  | some ps =>
    cases ps with
    | nil => exact ⟨_,rfl⟩
    | cons p ps => exact conjunction (valid _ _ found τ hit Γ)

theorem variant (visible : c.st.opaqueTys.contains i = false)
    (decl : c.st.types[i]? = some ⟨name,.variant cs⟩)
    (le : d ≤ layDepth) (ok : Front.layCtors c.st d cs = some pts)
    (children : ∀ k ∈ cs, ∀ f ∈ k.fields, Builds c n f.ty) (v : Subject) :
    Checks (n+1) v (sumTy pts) (tyOk c c.unit (n+1) (.def_ i) v) := by
  obtain ⟨mapped,_⟩ := Guard.payloads (a := c) le ok
  have payloads : c.payloadTys (.def_ i) = .ok pts := by
    simp only [Cx.payloadTys,Cx.ctors,decl,Bind.bind,Except.bind,pure,Except.pure]
    exact mapped
  obtain ⟨rows,run,nonempty,valid⟩ := buildRows le ok children
  let checked : Test := fun Γ => do
    Tr.chain (generated "typeMatch" (toString n)) (arms n rows) pts 0 Γ
      (← (← v Γ).at (sumTy pts) "a variant")
  have eq : tyOk c c.unit (n+1) (.def_ i) v =
      .ok (if rows.all (·.isEmpty) then none else some checked) := by
    rw [tyOk]
    simp only [show natNested (.def_ i) = false from rfl,visible,decl,payloads,
      Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind]
    unfold row at run
    dsimp only [Bind.bind,Except.bind] at run
    rw [run]
    dsimp only
    split
    · rfl
    · simp only [checked,Bind.bind,Except.bind,pure,Except.pure]
      congr 2
      funext Γ
      cases v Γ with
      | error => rfl
      | ok a =>
        dsimp only
        cases a.at (sumTy pts) "a variant" <;> try rfl
        dsimp only
        congr 1
        funext j
        unfold arms
        cases rows[j]? with
        | none => rfl
        | some ps => cases ps <;> rfl
  rw [eq]
  cases active : rows.all (·.isEmpty) with
  | true => exact nothing
  | false =>
    refine ⟨some checked,rfl,?_⟩
    intro _ h Γ usable
    cases h
    obtain ⟨term,read⟩ := usable.here
    simp only [Runs,checked,read,Bind.bind,Except.bind,atSelf]
    exact Guard.chainOk _ (nonempty active) term (branch valid)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
