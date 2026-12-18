import Pipeline.Surface.Tr.Whole.Records.BodyRecordFlat

/-! F0019, #440. A successful probe uses only existing payload
slots. Each projection can still read the original payload after
the earlier field lets. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open BodyStmt (Ready letEnv)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {k : Nat} {p : Pattern}
  {name : String} {fields : List PatternField} {binds : List (Nat × String)}

private theorem projected {α : Type} {xs : List α}
    {f : α → E (Option (Nat × String))} {ys : List (Option (Nat × String))} {n : Nat}
    (run : xs.mapM f = .ok ys)
    (each : ∀ a ∈ xs, ∀ i x, f a = .ok (some (i,x)) → i < n) :
    ∀ b ∈ ys.filterMap id, b.1 < n := by
  induction xs generalizing ys with
  | nil => cases run; simp
  | cons a xs ih =>
    rw [List.mapM_cons] at run
    cases head : f a <;> rw [head] at run <;> try contradiction
    cases tail : xs.mapM f <;> rw [tail] at run <;> try contradiction
    cases run
    intro b h
    obtain ⟨v,mem,eq⟩ := List.mem_filterMap.mp h
    rcases List.mem_cons.mp mem with rfl | rest
    · cases eq
      exact each a (.head _) _ _ head
    exact ih tail (fun x hx => each x (List.mem_cons_of_mem _ hx)) b
      (List.mem_filterMap.mpr ⟨v,rest,eq⟩)

private theorem filtered {α : Type} {xs : List α} {f : α → E (Option (Nat × String))}
    (run : (do let ys ← xs.mapM f; pure (ys.filterMap id) : E _) = .ok binds) :
    ∃ ys, xs.mapM f = .ok ys ∧ binds = ys.filterMap id := by
  cases hit : xs.mapM f <;> rw [hit] at run <;> try contradiction
  cases run
  exact ⟨_,rfl,rfl⟩

theorem probeSlots (single : ∀ ps sp, p ≠ Pattern.mk (.or ps) sp)
    (hit : patBinds name fields k p = some (.ok binds)) :
    ∀ b ∈ binds, b.1 < fields.length := by
  cases k with
  | zero => rw [patBinds] at hit; have := Option.some.inj hit; contradiction
  | succ k =>
    obtain ⟨kind,sp⟩ := p
    cases kind <;> simp only [patBinds] at hit <;> try (have := Option.some.inj hit; contradiction)
    case wild => cases hit; simp
    case path =>
      split at hit <;> try contradiction
      cases hit; simp
    case or => exact False.elim (single _ _ rfl)
    case positional =>
      split at hit <;> try contradiction
      have run := Option.some.inj hit
      split at run <;> try contradiction
      obtain ⟨ys,ok,rfl⟩ := filtered run
      apply projected ok
      rintro ⟨⟨q,field⟩,j⟩ mem i x eq
      have index := List.mk_mem_zipIdx_iff_getElem?.mp mem
      have lt := (List.getElem?_eq_some_iff.mp index).choose
      rw [List.length_zip] at lt
      have bound := Nat.lt_of_lt_of_le lt (Nat.min_le_right _ _)
      split at eq <;> try solve | cases eq
      split at eq <;> try solve | cases eq
      cases eq
      rename_i same
      cases same
      exact bound
    case named =>
      split at hit <;> try contradiction
      have run := Option.some.inj hit
      obtain ⟨ys,ok,rfl⟩ := filtered run
      apply projected ok
      rintro ⟨key,pat⟩ mem i x eq
      split at eq <;> try solve | cases eq
      rename_i label test j found
      have mem := List.mem_of_find?_eq_some found
      have bound := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)).choose
      split at eq <;> try solve | cases eq
      all_goals split at eq <;> try solve | cases eq
      all_goals cases eq; exact bound

private theorem fieldsReady {role : String} {ts : List Ty}
    (read : Γ (generated role) = some (Front.tupTy ts))
    (slots : ∀ b ∈ binds, ∃ τ, ts[b.1]? = some τ) :
    Ready (fieldLets (Φ := Φ) c ts (generated role) binds).1 Γ := by
  induction binds generalizing Γ with
  | nil => trivial
  | cons pair binds ih =>
    obtain ⟨i,x⟩ := pair
    obtain ⟨τ,slot⟩ := slots _ (.head _)
    change ts[i]? = some τ at slot
    have get : ts.getD i .bool = τ := by simp [List.getD,slot]
    subst τ
    simp only [fieldLets,List.map_cons,Ready]
    refine ⟨BodyStmt.Guard.Reads.field BodyStmt.Guard.variableRead slot read,?_⟩
    apply ih _ (fun b h => slots b (List.mem_cons_of_mem _ h))
    have sep : generated role ≠ c.name x := generated_ne_source role "" c.fn x
    simp [TyEnv.extend,sep,read]

/-- Every requested field is present, including explicit names
and shorthand names selected out of declaration order. -/
theorem payloadReady {fs : List Check.Field} {ts : List Ty}
    (single : ∀ ps sp, p ≠ Pattern.mk (.or ps) sp)
    (hit : patBinds name (fs.map c.patternField) k p = some (.ok binds))
    (layouts : BodyStmt.Guard.Layouts c (fs.map (·.ty)) ts) (role : String) :
    Ready (fieldLets (Φ := Φ) c ts (generated role) binds).1
      (Γ.extend (generated role) (Front.payloadTy ts)) := by
  apply fieldsReady
  · cases ts <;> simp [TyEnv.extend,Front.tupTy,Front.payloadTy]
  intro b mem
  have lt := probeSlots single hit b mem
  rw [List.length_map] at lt
  have item : (fs.map (·.ty))[b.1]? = some fs[b.1].ty := by
    rw [List.getElem?_map,List.getElem?_eq_getElem lt]; rfl
  obtain ⟨τ,slot,_⟩ := layouts _ _ item
  exact ⟨τ,slot⟩

/-- Action branches install a payload variable only for nonempty
bindings. Both cases leave just the corresponding child translation. -/
theorem actionPayload {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
    {body : SExpr} {pts ts : List Ty} {fs : List Check.Field} {i fuel : Nat}
    (single : ∀ ps sp, p ≠ Pattern.mk (.or ps) sp)
    (hit : patBinds name (fs.map c.patternField) fuel p = some (.ok binds))
    (layouts : BodyStmt.Guard.Layouts c (fs.map (·.ty)) ts)
    (slot : pts[i]? = some (Front.payloadTy ts))
    (child : if binds.isEmpty then ∃ v, trA k Φ Γ c F alg out body = .ok v else
      let env := Γ.extend (generated "p") (Front.payloadTy ts)
      let pair := fieldLets (Φ := Φ) c ts (generated "p") binds
      ∃ v, trA k Φ (letEnv pair.1 env) pair.2 F alg out body = .ok v) :
    FlatBody Γ c alg out k pts i ts binds body := by
  have get : pts.getD i .bool = Front.payloadTy ts := by simp [List.getD,slot]
  rw [FlatBody,get]
  split at child <;> rename_i choice
  · simp only [choice,↓reduceIte]
    exact child
  · simp only [choice]
    exact ⟨payloadReady single hit layouts "p",child⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
