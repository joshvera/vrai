import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks
import Pipeline.Surface.Tr.Whole.Records.BodyRecordFieldScan

/-! F0019, #440. Read a struct declaration at the point where the
checker selected it and retain it through row checks and the spread. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory.Pass (step Tables)
open Families.Records (Entries Layout)

variable {st a b m mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {d fuel id : Nat} {p : _root_.Surface.Path} {args : List TypeExpr} {s : Span}
  {gs : Entries} {fields : List Check.Field} {base : Option SExpr}

theorem RowChecks.tables (rows : RowChecks d fields a gs m) : Tables a m := by
  induction rows with
  | nil => exact .refl _
  | cons _ checked _ ih =>
    cases checked with
    | explicit run => exact (((step d).exprAt _ _).tables run).trans ih
    | shorthand path _ => exact (((step d).pathExprAt _ _).tables path).trans ih

theorem RowFinish.tables (finish : RowFinish d id fields gs m base mid) : Tables m mid := by
  cases finish with
  | whole => exact .refl _
  | update run => exact ((step d).exprAt _ _).tables run

private theorem sameDef {t : Check.Ty}
    (ok : Check.compatible (.def_ id) t = true ∨ Check.compatible t (.def_ id) = true) :
    t = .def_ id := by
  cases ok with
  | inl left =>
    rw [Check.compatible.eq_def] at left
    split at left
    · exact (eq_of_beq (by assumption : (Check.Ty.def_ id == t) = true)).symm
    cases t <;> contradiction
  | inr right =>
    rw [Check.compatible.eq_def] at right
    split at right
    · exact eq_of_beq (by assumption)
    cases t <;> contradiction

/-- Compatibility can change other type slots, but no conversion
changes a user-defined type into a different definition. -/
theorem Visit.readDef {e : SExpr}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (ty : raw.ty = .def_ id) : c.checkTy e.sp = .ok (.def_ id) := by
  obtain ⟨t,read,ok,_⟩ := BodyStmt.TypeWrite.agreement here.effective here.frame.recording
    (here.survives selected kind)
  obtain ⟨_,_,meet⟩ := here.recorded
  obtain ⟨accept,resultEq⟩ := BodyExpr.expectedResult meet
  have same : result.ty = .def_ id := by
    rw [resultEq]
    cases w with
    | none => exact ty
    | some target =>
      have compat := accept target rfl
      rw [ty] at compat
      have eq := sameDef (.inl compat)
      change (Check.coerce raw target).ty = .def_ id
      rw [eq]
      simp [Check.coerce,ty,Check.needsCoerce]
  rw [same] at ok
  rw [Cx.checkTy,read,sameDef (.inr ok)]
  rfl

private theorem declaration {i : Nat}
    (decl : a.types[i]!.kind = .struct fields) :
    ∃ name, a.types[i]? = some ⟨name,.struct fields⟩ := by
  rw [getElem!_def] at decl
  cases hit : a.types[i]? with
  | none => rw [hit] at decl; contradiction
  | some defn =>
    obtain ⟨name,k⟩ := defn
    rw [hit] at decl
    cases decl
    exact ⟨_,rfl⟩

/-- The layout needed by the record translator comes from the selected
visit, including for an empty row or a freshly allocated instance. -/
theorem Visit.structLayout
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none)
    (ty : raw.ty = .def_ id) (decl : a.types[id]!.kind = .struct fields)
    (rows : RowChecks d fields a gs m) (finish : RowFinish d id fields gs m base mid) :
    ∃ name ts, τ = Front.tupTy ts ∧ Layout c s id name fields ts ∧
      BodyStmt.Guard.Layouts c (fields.map (·.ty)) ts := by
  obtain ⟨name,row⟩ := declaration decl
  have tables := rows.tables.trans (finish.tables.trans (here.tables selected))
  have kept := (tables.rows id (Array.getElem?_eq_some_iff.mp row).1).trans row
  have layout : Front.lay c.st Front.layDepth (.def_ id) = some τ := by
    rw [here.finalState,← ty]; exact here.rawLayout
  obtain ⟨_,_,tuple⟩ := recordLayout here kept layout
  obtain ⟨ts,rfl,mapped,slots⟩ := BodyStmt.Guard.tupleLayout tuple
  exact ⟨name,ts,rfl,⟨plain,here.readDef selected trivial ty,by rw [Cx.lay,layout]; rfl,
    kept,(mappedFields fields).trans mapped⟩,slots⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
