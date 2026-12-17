import Pipeline.Surface.Tr.Whole.Records.BodyLayoutPath

/-! F0019, #440. Recover a source witness for a failed generated check.
Separate the scanner's own depth limit from a missing bound recording
and an error returned by the endpoint visitor. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open Front (CTy)
open BodyLimits (ScanCx ValueVisit bounds Problem Result)

variable {c : ScanCx} {visit : ValueVisit} {s : Span} {depth n : Nat} {root t : CTy}
  {p : Problem}

private theorem failedBind {α β : Type} {x : Except Problem α} {f : α → Except Problem β}
    (h : (x >>= f) = .error p) : x = .error p ∨ ∃ a, x = .ok a ∧ f a = .error p := by
  cases x with
  | error _ => exact .inl (by cases h; rfl)
  | ok _ => exact .inr ⟨_,rfl,h⟩

private theorem failedList {α : Type} {xs : List α} {f : α → Result}
    (h : xs.forM f = .error p) : ∃ x ∈ xs, f x = .error p := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change (f x >>= fun _ => xs.forM f) = .error p at h
    rcases failedBind h with first | ⟨_,_,rest⟩
    · exact ⟨x,.head _,first⟩
    obtain ⟨y,item,bad⟩ := ih rest
    exact ⟨y,.tail _ item,bad⟩

private theorem failedLoop {α : Type} {xs : List α} {f : α → Except Problem (ForInStep PUnit.{1})}
    (h : forIn xs PUnit.unit (fun x _ => f x) = .error p) :
    ∃ x ∈ xs, f x = .error p := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    rcases failedBind h with first | ⟨a,_,rest⟩
    · exact ⟨x,.head _,first⟩
    cases a with
    | done => contradiction
    | yield u =>
      cases u
      obtain ⟨y,item,bad⟩ := ih rest
      exact ⟨y,.tail _ item,bad⟩

private theorem failedEach {α : Type} {xs : List α} {f : α → Result}
    (h : forIn xs PUnit.unit (fun x _ => do f x; pure (.yield PUnit.unit)) = .error p) :
    ∃ x ∈ xs, f x = .error p := by
  obtain ⟨x,item,bad⟩ := failedLoop h
  rcases failedBind bad with first | ⟨_,_,rest⟩
  · exact ⟨x,item,first⟩
  contradiction

/-- A zero-budget path witnesses the source limit independently of
translation. At a range the remaining obligation belongs to the checker
recording or the expression family, in the saved recording scope. -/
inductive BoundFailure (visit : ValueVisit) (c : ScanCx) (s : Span)
    (depth : Nat) (root : CTy) (p : Problem) : Prop where
  | exhausted {t : CTy} {detail : String} (path : Path c depth root 0 t)
      (failure : p = ⟨.limit .typeCheckDepth,c.unit,c.key,s,detail⟩)
  | absent {n : Nat} {detail : String} (path : Path c depth root (n+1) (.range lo hi)) (side : key ∈ [lo,hi])
      (missing : c.st.boundExprs.get? key = none)
      (failure : p = ⟨.missingRecord,c.unit,c.key,s,detail⟩)
  | expression {n : Nat} (path : Path c depth root (n+1) (.range lo hi)) (side : key ∈ [lo,hi])
      (found : c.st.boundExprs.get? key = some (e,u,adjust))
      (failure : visit (endpoint c key u) (1000-2) e = .error p)

private theorem failedRange {lo hi : String} (path : Path c depth root (n+1) (.range lo hi))
    (h : bounds visit c s (n+1) (.range lo hi) = .error p) :
    BoundFailure visit c s depth root p := by
  let probe (k : String) : Except Problem (ForInStep PUnit) := do
    let some (e,u,_) := c.st.boundExprs.get? k | BodyLimits.missing c s s!"range bound {k}"
    visit (endpoint c k u) (1000-2) e
    pure (.yield PUnit.unit)
  rw [bounds] at h
  change (forIn [lo,hi] PUnit.unit (fun k _ => probe k) >>= fun _ => pure ()) = .error p at h
  rcases failedBind h with loop | ⟨_,_,bad⟩
  · obtain ⟨key,side,bad⟩ := failedLoop loop
    unfold probe at bad
    cases eq : c.st.boundExprs.get? key with
    | none =>
      rw [eq] at bad
      exact .absent path side eq (Except.error.inj bad).symm
    | some row =>
      obtain ⟨e,u,adjust⟩ := row
      rw [eq] at bad
      refine .expression path side eq ?_
      exact (failedBind bad).resolve_right (by rintro ⟨_,_,no⟩; contradiction)
  contradiction

theorem Path.failure (path : Path c depth root n t)
    (h : bounds visit c s n t = .error p) : BoundFailure visit c s depth root p := by
  induction n generalizing t with
  | zero =>
    rw [bounds] at h
    exact .exhausted path (Except.error.inj h).symm
  | succ n ih =>
    cases active : natNested t with
    | true =>
      rw [bounds.eq_def] at h
      simp only [active,↓reduceIte] at h
      contradiction
    | false =>
      have child {u : CTy} (edge : FieldOf c t u) :=
        ih (.child path active edge)
      cases t
      case range => exact failedRange path h
      all_goals rw [bounds.eq_def] at h
      all_goals simp only [active,Bool.false_eq_true,↓reduceIte] at h
      all_goals try contradiction
      case set => exact child .set h
      case seq => exact child .seq h
      case option => exact child .option h
      case map =>
        rcases failedBind h with first | ⟨_,_,second⟩
        · exact child .key first
        · exact child .value second
      case tuple =>
        obtain ⟨a,item,bad⟩ := failedList h
        exact child (.tuple item) bad
      case def_ i =>
        cases visible : c.st.opaqueTys.contains i with
        | true => simp only [visible,↓reduceIte] at h; contradiction
        | false =>
          simp only [visible,Bool.false_eq_true,↓reduceIte] at h
          cases decl : c.st.types[i]? with
          | none => rw [decl] at h; contradiction
          | some d =>
            obtain ⟨name,kind⟩ := d
            rw [decl] at h
            cases kind with
            | abstract | atoms => contradiction
            | struct fs =>
              simp only at h
              split at h
              · rename_i localUnit
                rcases failedBind h with loop | ⟨_,_,bad⟩
                · obtain ⟨f,item,bad⟩ := failedEach (f := fun f : Check.Field =>
                    bounds visit c s n f.ty) loop
                  exact child (.field visible decl (eq_of_beq localUnit) item) bad
                contradiction
              contradiction
            | variant cs =>
              rcases failedBind h with loop | ⟨_,_,bad⟩
              · obtain ⟨k,ctor,row⟩ := failedEach (f := fun k : Check.Ctor =>
                  forIn k.fields PUnit.unit fun f _ => do
                    bounds visit c s n f.ty
                    pure (.yield PUnit.unit)) loop
                obtain ⟨f,item,bad⟩ := failedEach (f := fun f : Check.Field =>
                  bounds visit c s n f.ty) row
                exact child (.payload visible decl ctor item) bad
              contradiction

/-- A depth witness comes from the source path, without consulting the
diagnostic string or interpreting an endpoint failure as a limit. -/
theorem BoundFailure.depthPath (failed : BoundFailure visit c s depth root p)
    (tag : p.kind = .limit .typeCheckDepth)
    (child : ∀ {n lo hi key e u adjust}, Path c depth root (n+1) (.range lo hi) →
      key ∈ [lo,hi] → c.st.boundExprs.get? key = some (e,u,adjust) →
      visit (endpoint c key u) (1000-2) e = .error p →
      p.kind ≠ .limit .typeCheckDepth) :
    ∃ t, Path c depth root 0 t := by
  cases failed with
  | exhausted path => exact ⟨_,path⟩
  | absent _ _ _ eq => rw [eq] at tag; contradiction
  | expression path side found bad => exact False.elim (child path side found bad tag)

open BodyLimits (RequestRoots roots scan stateScope layout boundVisit)

/-- Separate the first two stages of the selected scan. An error past
these stages has both successful layout facts needed by the body proofs.
Selection cannot account for any of these failures. -/
theorem scanFailure {st : Check.St} {rs : RequestRoots st}
    (selected : roots st = .ok rs) (failed : scan st = .error p) :
    let a := stateScope st rs.initial.unit
    let site := rs.initial.site
    (Front.lay st Front.layDepth rs.state = none ∧ layout a site rs.state = .error p) ∨
    ((∃ S, Front.lay st Front.layDepth rs.state = some S) ∧
      (BoundFailure boundVisit a site 400 rs.state p ∨
        bounds boundVisit a site 400 rs.state = .ok ())) := by
  unfold scan at failed
  rw [selected] at failed
  rcases failedBind failed with bad | ⟨r,sel,rest⟩
  · contradiction
  cases sel
  cases shape : Front.lay st Front.layDepth rs.state with
  | none =>
    rcases failedBind rest with first | ⟨_,ok,_⟩
    · exact .inl ⟨rfl,first⟩
    change layout (stateScope st rs.initial.unit) rs.initial.site rs.state = .ok _ at ok
    unfold layout at ok
    simp only [stateScope,shape,Option.isNone_none,↓reduceIte] at ok
    obtain ⟨_,_,bad⟩ := BodyLimits.splitRun ok
    contradiction
  | some S =>
    refine .inr ⟨⟨S,rfl⟩,?_⟩
    rcases failedBind rest with first | ⟨_,_,afterLayout⟩
    · change layout (stateScope st rs.initial.unit) rs.initial.site rs.state = .error p at first
      simp only [layout,stateScope,shape,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at first
      contradiction
    rcases failedBind afterLayout with second | ⟨u,ok,_⟩
    · exact .inl (Path.failure .here second)
    · cases u
      exact .inr ok

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
