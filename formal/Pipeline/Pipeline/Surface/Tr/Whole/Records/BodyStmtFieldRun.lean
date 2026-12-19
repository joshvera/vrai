import Pipeline.Surface.Tr.Whole.Records.BodyStmtIfTerms

/-! F0019, #440. Recover the receiver and invocation scans for a field.
The checker inversion and tuple layouts live in BodyExprProjection. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Fields
open _root_.Surface
open _root_.Surface.Check (Field)

variable {d owner : Nat} {x : SExpr} {f : Ident} {s : Span} {fs : List Field}

theorem missingIndex (absent : fs.find? (·.name == f.text) = none) :
    fs.findIdx? (·.name == f.text) = none := by
  have eq : fs.zipIdx.map Prod.fst = fs := by simp
  rw [← eq,List.find?_map] at absent
  rw [List.findIdx?_eq_fst_find?_zipIdx]
  exact Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mp absent)

open BodyLimits (ScanCx typed resolved splitRun)
open BodyLimits.Failure (visit expected)
open BodyLayout (valueBudget)

private theorem memberRead {q : ScanCx} {r : Option Check.Res} {implicit : Bool}
    (hit : (do
      let other ← BodyLimits.resolution q f.span
      if other.isSome then
        if implicit then
          BodyLimits.stop q f.span .siteConflict "intrinsic or field inherited a resolution"
      return other) = .ok r) :
    Calls.Clear q f.span ∧ resolved q f.span = r ∧ (implicit = true → r = none) := by
  obtain ⟨other,check,tail⟩ := splitRun hit
  obtain ⟨read,clear⟩ := Calls.resolutionOk check
  rw [← read]
  cases other <;> cases implicit <;> cases tail <;> simp [clear]

private def storedAt (q : ScanCx) (x : SExpr) (f : Ident) :=
  match typed q x.sp with
  | some (.def_ i) => match q.st.types[i]? with
    | some { kind := .struct fields, .. } => fields.any (·.name == f.text)
    | _ => false
  | _ => false

/-- The derived branch spends the entire remaining budget on each of
the receiver and the application. Only the application enters the method. -/
theorem derivedScan {q : ScanCx} {n : Nat} {key : String}
    (ok : visit (d+1) q n (.value (.mk (.field x f) s)) = .ok ())
    (resolve : Calls.Clear q f.span → resolved q f.span = some (.fn key)) :
    resolved q f.span = some (.fn key) ∧
    visit d q (valueBudget q n s) (.value x) = .ok () ∧
    BodyLimits.Failure.inlineCall d q (valueBudget q n s) f.span key (some x) [] = .ok () := by
  obtain ⟨_,_,rest⟩ := splitRun ok
  obtain ⟨_,_,rest⟩ := splitRun rest
  obtain ⟨r,lookup,tail⟩ := splitRun rest
  obtain ⟨clear,read,_⟩ := memberRead (q := q) (f := f) (implicit := storedAt q x f) lookup
  have target := resolve clear
  rw [← read,target] at tail
  obtain ⟨⟨⟩,receiver,call⟩ := splitRun tail
  exact ⟨target,receiver,call⟩

/-- The scanner rejects an inherited resolution at a stored field
before it can divert the receiver into a method call. -/
theorem storedScan {q : ScanCx} {n : Nat} {name} {fd : Field}
    (ok : visit (d+1) q n (.value (.mk (.field x f) s)) = .ok ())
    (read : typed q x.sp = some (.def_ owner))
    (decl : q.st.types[owner]? = some ⟨name,.struct fs⟩)
    (first : fs.find? (·.name == f.text) = some fd) :
    expected d q (valueBudget q n s) x = .ok () := by
  obtain ⟨_,_,rest⟩ := splitRun ok
  obtain ⟨_,_,rest⟩ := splitRun rest
  obtain ⟨r,lookup,tail⟩ := splitRun rest
  obtain ⟨_,_,veto⟩ := memberRead (q := q) (f := f) (implicit := storedAt q x f) lookup
  have absent : r = none := by
    apply veto
    simp only [storedAt,read,decl]
    have same := List.find?_some first
    exact List.any_eq_true.mpr ⟨fd,List.mem_of_find?_eq_some first,same⟩
  rw [absent] at tail
  exact tail

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Fields
