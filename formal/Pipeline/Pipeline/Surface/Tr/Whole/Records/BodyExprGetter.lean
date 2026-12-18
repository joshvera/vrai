import Pipeline.Surface.Tr.Whole.Records.BodyExprResolution
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFields
import Pipeline.Surface.Tr.Whole.Records.BodyRecordFieldScan

/-! F0012, #440. Reconcile the field-name recording used by the
scanner with the qualified getter key computed by translation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory

variable {st a b z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d n : Nat} {x : SExpr} {w : Option Check.Ty} {y v : V} {s : Span}
  {f : Ident} {key : String} {id : Nat} {fs : List Check.Field}

/-- The lookup and its result type belong to the receiver's
post-state. The field write and the enclosing checks preserve both
the derived row and the registered callable in the selected model. -/
theorem getterKey {g model ty}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (finalState : c.st = st)
    (later : Pass.During a st)
    (lookup : (Check.derivedField id f.text).run a = .ok (some (key,ty),a)) :
    c.derivedKey (.def_ id) f.text = some key ∧
      ∃ ps, c.st.callables.get? key = some (.fn ps ty) := by
  obtain ⟨history⟩ := checkedHistory checked
  have mem := later.getters.keep (Pass.derivedFieldRow lookup)
  obtain ⟨name,slot,keyEq⟩ := BodyStmt.methodKeys history selected _ _ _ _ mem
  obtain ⟨row,decl,rfl⟩ := Option.map_eq_some_iff.mp slot
  have any : (st.derived.any fun (i,n,_) => i == id && n == f.text) = true :=
    List.any_eq_true.mpr ⟨_,mem,by simp⟩
  constructor
  · simp [Cx.derivedKey,finalState,any,decl,keyEq]
  rw [finalState]
  exact later.derivedField history (BodyLimits.roots_distinctDeclarations selected) lookup

theorem VisitPath.getter
    (path : ValuePath rs c (d+3) b (.mk (.field x f) s) w (n+1))
    (selected : BodyLimits.roots st = .ok rs) (finalState : c.st = st)
    (scan : ScanTrace rs c)
    (run : (Check.exprBodyAt (d+1) (.mk (.field x f) s) w).run b = .ok (v,z))
    (child : (Check.exprAt d x none).run b = .ok (y,a))
    (ty : y.ty = .def_ id) (kind : a.types[id]!.kind = .struct fs)
    (miss : fs.find? (·.name == f.text) = none)
    (lookup : (Check.derivedField id f.text).run a = .ok (some (key,v.ty),a))
    (note : (Check.noteRes f.span (.fn key)).run a = .ok ((),z)) :
    c.resAtRec c.unit f.span = some (.fn key) ∧
      c.derivedKey (.def_ id) f.text = some key ∧
      ∃ ps, c.st.callables.get? key = some (.fn ps v.ty) := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  have record := fieldOwner selected finalState scan path run child ty kind
  simp only [miss,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at record
  have post := ((Pass.Safe.noteRes _ _).progress (b := true) note).during
  exact ⟨record.read (path.bodyRecording selected run) note,
    getterKey checked selected finalState (post.trans (path.afterExit selected run)) lookup⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
