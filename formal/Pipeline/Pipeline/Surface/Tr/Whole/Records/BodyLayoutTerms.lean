import Pipeline.Surface.Tr.Whole.Records.BodyStmtTable
import Pipeline.Surface.Tr.Model

/-! F0019, #440. Generated checks are open terms. Building a predicate
and applying it are separate obligations, especially for map values
and variant payloads, which run under fresh binders. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface TypedTLA
open Front (CTy lay layDepth tupTy sumTy)
open BodyStmt

abbrev Test := Open .empty .bool
abbrev Subject := SOpen .empty

def Reads (v : Subject) (τ : Ty) (Γ : TyEnv) := ∃ a, v Γ = .ok ⟨τ,a⟩
def Runs (p : Test) (Γ : TyEnv) := ∃ a, p Γ = .ok a

/-- Only a map value re-reads its parent under a new binder. The remaining
generated-check depth bounds every additional key name. -/
def Below (n : Nat) (Γ Δ : TyEnv) : Prop :=
  ∀ y, (∀ j, j < n → y ≠ generated "type" (toString j)) → Δ y = Γ y

def Stable (n : Nat) (v : Subject) (τ : Ty) (Γ : TyEnv) : Prop :=
  ∀ Δ, Below n Γ Δ → Reads v τ Δ

def Checks (n : Nat) (v : Subject) (τ : Ty) (r : E (Option Test)) : Prop :=
  ∃ q, r = .ok q ∧ ∀ p, q = some p → ∀ Γ, Stable n v τ Γ → Runs p Γ

def Builds (c : Cx) (n : Nat) (t : CTy) : Prop :=
  ∀ {τ}, lay c.st layDepth t = some τ → ∀ v, Checks n v τ (tyOk c c.unit n t v)

variable {c : Cx} {n : Nat} {τ σ : Ty} {Γ : TyEnv} {v : Subject} {t : CTy}
  {ts : List Ty} {ps : List Test} {x : Var}

theorem nothing : Checks n v τ (.ok none) := ⟨_,rfl,by simp⟩

theorem Reads.variable (h : Γ x = some τ) : Reads (fun _ => Tm.var x) τ Γ := by
  unfold Reads Tm.var
  dsimp only
  split <;> rename_i eq <;> rw [h] at eq <;> cases eq
  exact ⟨_,rfl⟩

theorem Stable.here (read : Stable n v τ Γ) : Reads v τ Γ := read Γ (fun _ _ => rfl)

theorem Stable.less (read : Stable (n+1) v τ Γ) : Stable n v τ Γ :=
  fun Δ h => read Δ (fun y free => h y (fun j hj => free j (Nat.lt_succ_of_lt hj)))

theorem Below.key {Δ : TyEnv}
    (h : Below n (Γ.extend (generated "type" (toString n)) τ) Δ) :
    Δ (generated "type" (toString n)) = some τ := by
  rw [h _ (fun j lt eq => (Nat.ne_of_lt lt) (generatedDepth eq).symm)]
  simp [TyEnv.extend]

theorem Below.outer {Δ : TyEnv}
    (h : Below n (Γ.extend (generated "type" (toString n)) τ) Δ) : Below (n+1) Γ Δ := by
  intro y free
  rw [h y (fun j hj => free j (Nat.lt_succ_of_lt hj))]
  simp only [TyEnv.extend,free n (Nat.lt_succ_self n),↓reduceIte]

theorem Stable.bound (Γ : TyEnv) (n : Nat) (τ : Ty) :
    Stable n (fun _ => Tm.var (generated "type" (toString n))) τ
      (Γ.extend (generated "type" (toString n)) τ) :=
  fun _ h => .variable h.key

theorem Stable.payload (Γ : TyEnv) (n : Nat) (τ : Ty) :
    Stable n (fun _ => Tm.var (generated "typePayload" (toString n))) τ
      (Γ.extend (generated "typePayload" (toString n)) τ) := by
  intro Δ h
  apply Reads.variable
  rw [h _ (fun j _ => payload_ne_type _ j)]
  simp [TyEnv.extend]

theorem Reads.project {i : Nat} (h : Reads v (tupTy ts) Γ) (slot : ts[i]? = some τ) :
    Reads (fieldS ts i v) τ Γ := by
  obtain ⟨a,run⟩ := h
  obtain ⟨b,get⟩ := BodyExpr.fieldAt slot a
  exact ⟨b,by simp [fieldS,run,Bind.bind,Except.bind,STm.at,Tm.at?,pure,Except.pure]; exact get⟩

theorem conjunction (h : ∀ p ∈ ps, Runs p Γ) : Runs (andsO ps) Γ := by
  induction ps with
  | nil => exact ⟨_,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,run⟩ := h p (.head _)
    cases ps with
    | nil => exact ⟨a,run⟩
    | cons q qs =>
      obtain ⟨b,rest⟩ := ih (List.forall_mem_cons.mp h).2
      exact ⟨Tm.and a b,by
        rw [andsO]
        · dsimp only; rw [run,rest]; rfl
        · simp⟩

/-- Keep the index through mapM. An invariant may drop empty checks
afterward, but a variant still has one row per constructor. -/
theorem batch {α β : Type} {xs : List α} {f : α → E β} {P : Nat → β → Prop}
    (step : ∀ i a, xs[i]? = some a → ∃ b, f a = .ok b ∧ P i b) :
    ∃ ys, xs.mapM f = .ok ys ∧ ys.length = xs.length ∧
      ∀ i b, ys[i]? = some b → P i b := by
  induction xs generalizing P with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,head,ok⟩ := step 0 x rfl
    obtain ⟨ys,tail,len,each⟩ := ih (P := fun i => P (i+1)) (fun i => step (i+1))
    refine ⟨y :: ys,by rw [List.mapM_cons,head,tail]; rfl,by simp [len],?_⟩
    intro i b h
    cases i with
    | zero => cases h; exact ok
    | succ i => exact each i b h

theorem fields {α : Type} {xs : List α} {typeOf : α → CTy}
    (slots : Guard.Layouts c (xs.map typeOf) ts)
    (children : ∀ a ∈ xs, Builds c n (typeOf a)) (v : Subject) :
    ∃ qs, xs.zipIdx.mapM (fun (a,i) => tyOk c c.unit n (typeOf a) (fieldS ts i v)) = .ok qs ∧
      ∀ Γ, Stable n v (tupTy ts) Γ → ∀ p ∈ qs.filterMap id, Runs p Γ := by
  let P := fun (_ : Nat) (q : Option Test) =>
    ∀ p, q = some p → ∀ Γ, Stable n v (tupTy ts) Γ → Runs p Γ
  let f := fun (a,i) => tyOk c c.unit n (typeOf a) (fieldS ts i v)
  have step : ∀ i a, xs.zipIdx[i]? = some a → ∃ b, f a = .ok b ∧ P i b := by
    rintro i ⟨a,j⟩ h
    simp only [List.getElem?_zipIdx,Nat.zero_add] at h
    cases hit : xs[i]? <;> rw [hit] at h <;> cases h
    obtain ⟨τ,item,layout⟩ := slots i (typeOf a) (by simp [hit])
    obtain ⟨q,run,good⟩ := children a (List.mem_of_getElem? hit) layout (fieldS ts i v)
    exact ⟨q,run,fun p eq Γ read => good p eq Γ (fun Δ le => (read Δ le).project item)⟩
  obtain ⟨qs,run,_,each⟩ := batch step
  refine ⟨qs,run,?_⟩
  intro Γ read p mem
  obtain ⟨q,hq,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp hq
  exact each i q slot p eq Γ read

/-- Local structs and tuples finish their field traversal with the same
conjunction, even when no field contributed a check. -/
theorem product {cs : List CTy} {finish : List (Option Test) → E (Option Test)}
    (layout : lay c.st layDepth (.tuple cs) = some τ)
    (children : ∀ a ∈ cs, Builds c n a) (v : Subject)
    (done : ∀ ps, finish ps = match ps.filterMap id with
      | [] => pure none
      | ps => pure (some (andsO ps))) :
    Checks (n+1) v τ (do
      let ts ← cs.mapM c.lay
      let ps ← cs.zipIdx.mapM fun x => tyOk c c.unit n x.1 (fieldS ts x.2 v)
      finish ps) := by
  obtain ⟨ts,rfl,all,slots⟩ := Guard.tupleLayout (a := c) layout
  obtain ⟨qs,run,ok⟩ := fields (xs := cs) (typeOf := id) (by simpa using slots) children v
  rw [all]
  simp only [Bind.bind,Except.bind,id_eq] at run ⊢
  rw [run]
  dsimp only
  rw [done]
  cases eq : qs.filterMap id with
  | nil => exact nothing
  | cons a as =>
    rw [eq] at ok
    exact ⟨some (andsO (a::as)),rfl,by
      intro _ h Γ read
      cases h
      exact conjunction (ok Γ read.less)⟩

theorem natural (v : Subject) : Checks (n+1) v .int (tyOk c c.unit (n+1) .nat v) := by
  rw [tyOk]
  refine ⟨some (fun Γ => do
    return Tm.le (Tm.intLit 0) (← (← v Γ).at .int "an integer")),rfl,?_⟩
  intro _ h Γ usable
  obtain ⟨a,run⟩ := usable.here
  cases h
  unfold Runs
  exact ⟨Tm.le (Tm.intLit 0) a,by dsimp only; rw [run]; rfl⟩

theorem seqElements {a i : Var} (ne : a ≠ i) (s : Tm .empty Γ (.seq τ)) :
    ∃ xs, seqElems a i s = .ok xs := by
  obtain ⟨y,h⟩ := Guard.variableRead (Φ := .empty) (Γ := Γ.extend a (.seq τ))
    (x := a) (ξ := .seq τ) (by simp [TyEnv.extend])
  obtain ⟨z,k⟩ := Guard.variableRead (Φ := .empty) (Γ := (Γ.extend a (.seq τ)).extend i .int)
    (x := a) (ξ := .seq τ) (by simp [TyEnv.extend,ne])
  obtain ⟨u,l⟩ := Guard.variableRead (Φ := .empty) (Γ := (Γ.extend a (.seq τ)).extend i .int)
    (x := i) (ξ := .int) (by simp [TyEnv.extend])
  simp only [seqElems,h,k,l,Bind.bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

theorem distinctSeqNames (suffix : String) :
    generated "typeSeq" suffix ≠ generated "typeIndex" suffix := by
  intro eq
  have chars := congrArg String.toList eq
  simp only [generated,String.toList_append] at chars
  have start := List.append_cancel_right chars
  contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
