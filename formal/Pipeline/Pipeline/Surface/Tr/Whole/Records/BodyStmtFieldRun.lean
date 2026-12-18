import Pipeline.Surface.Tr.Whole.Records.BodyStmtIfTerms

/-! F0019, #440. Field access checks the receiver exactly once.
A stored field takes priority over any derived field of the same name. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Fields
open _root_.Surface
open _root_.Surface.Check (St V Field)
open BodyHistory (bindRun)

variable {b z : St} {d : Nat} {x : SExpr} {f : Ident} {s : Span}
  {w : Option Check.Ty} {v : V} {fs : List Field} {owner : Nat}

private theorem declaration {t : Check.Ty}
    (run : (Check.structFields t).run b = .ok (some (owner,fs),z)) :
    z = b ∧ t = .def_ owner ∧ b.types[owner]!.kind = .struct fs := by
  unfold Check.structFields at run
  split at run
  · obtain ⟨_,_,get,tail⟩ := bindRun run
    cases get
    split at tail <;> cases tail
    exact ⟨rfl,rfl,by assumption⟩
  · cases run

inductive Selection (b : St) (owner : Nat) (fs : List Field) (f : Ident) (v : V) (z : St) : Prop where
  | stored {fd : Field} (first : fs.find? (·.name == f.text) = some fd)
      (result : v.ty = fd.ty) (same : z = b)
  | derived {key : String} (absent : fs.find? (·.name == f.text) = none)
      (lookup : (Check.derivedField owner f.text).run b = .ok (some (key,v.ty),b))
      (note : (Check.noteRes f.span (.fn key)).run b = .ok ((),z))

theorem fieldRun
    (run : (Check.exprBodyAt (d+1) (.mk (.field x f) s) w).run b = .ok (v,z)) :
    ∃ base m owner fs, (Check.exprAt d x none).run b = .ok (base,m) ∧
      base.ty = .def_ owner ∧ m.types[owner]!.kind = .struct fs ∧ Selection m owner fs f v z := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨base,m,child,rest⟩ := bindRun run
  obtain ⟨_,_,decl,next⟩ := bindRun rest
  split at next
  · obtain ⟨rfl,ty,kind⟩ := declaration decl
    refine ⟨base,_,_,_,child,ty,kind,?_⟩
    split at next
    · rename_i fd hit
      cases next
      exact .stored hit rfl rfl
    · rename_i miss
      obtain ⟨_,_,lookup,last⟩ := bindRun next
      split at last
      · obtain ⟨⟨⟩,_,note,ret⟩ := bindRun last
        cases ret
        have stable {a u y i} (ok : (Check.derivedField i f.text).run a = .ok (y,u)) : a = u :=
          congrArg Prod.snd (Except.ok.inj ok)
        cases stable lookup
        exact .derived miss lookup note
      · obtain ⟨_,_,_,bad⟩ := bindRun last
        contradiction
  · obtain ⟨_,_,_,bad⟩ := bindRun next
    contradiction

/-- Both searches choose the first occurrence even with repeated labels. -/
theorem storedIndex {fd : Field} (first : fs.find? (·.name == f.text) = some fd) :
    ∃ i, fs.findIdx? (·.name == f.text) = some i ∧ fs[i]? = some fd := by
  have eq : fs.zipIdx.map Prod.fst = fs := by simp
  rw [← eq,List.find?_map] at first
  obtain ⟨⟨_,i⟩,found,rfl⟩ := Option.map_eq_some_iff.mp first
  refine ⟨i,?_,List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)⟩
  rw [List.findIdx?_eq_fst_find?_zipIdx]
  exact congrArg (Option.map Prod.snd) found

theorem missingIndex (absent : fs.find? (·.name == f.text) = none) :
    fs.findIdx? (·.name == f.text) = none := by
  have eq : fs.zipIdx.map Prod.fst = fs := by simp
  rw [← eq,List.find?_map] at absent
  rw [List.findIdx?_eq_fst_find?_zipIdx]
  exact Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mp absent)

open Front (lay layDepth)

private theorem mapFields (c : Cx) (fields : List Field) :
    (fields.map (·.ty)).mapM c.lay = fields.mapM (c.lay ·.ty) := by
  induction fields with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.mapM_cons,List.mapM_cons,ih]

private theorem tupleLayout {c : Cx} {name} {τ : TypedTLA.Ty}
    (visible : c.st.opaqueTys.contains owner = false)
    (decl : c.st.types[owner]? = some ⟨name,.struct fs⟩)
    (layout : lay c.st layDepth (.def_ owner) = some τ) :
    lay c.st layDepth (.tuple (fs.map (·.ty))) = some τ := by
  rw [← layout,show layDepth = (layDepth-1)+1 from rfl,lay,lay]
  simp only [visible,Bool.false_eq_true,↓reduceIte,decl,Option.bind_eq_bind]
  rfl

theorem derivedLayout {c : Cx} {name} {τ : TypedTLA.Ty}
    (visible : c.st.opaqueTys.contains owner = false)
    (decl : c.st.types[owner]? = some ⟨name,.struct fs⟩)
    (layout : lay c.st layDepth (.def_ owner) = some τ) :
    ∃ ts, fs.mapM (c.lay ·.ty) = .ok ts := by
  have tuple := tupleLayout (c := c) visible decl layout
  rw [← mapFields]
  generalize fs.map (·.ty) = cs at *
  cases cs with
  | nil => exact ⟨[],rfl⟩
  | cons fd rest =>
    obtain ⟨ts,_,_,mapped,_⟩ := BodyExpr.projectionLayout (c := c) (i := 0) (t := fd) tuple rfl
    exact ⟨ts,mapped⟩

/-- A visible record uses exactly the tuple layout of its field types. -/
theorem storedLayout {c : Cx} {name} {τ : TypedTLA.Ty} {fd : Field}
    (visible : c.st.opaqueTys.contains owner = false)
    (decl : c.st.types[owner]? = some ⟨name,.struct fs⟩)
    (layout : lay c.st layDepth (.def_ owner) = some τ)
    (first : fs.find? (·.name == f.text) = some fd) :
    ∃ ts i σ, τ = Front.tupTy ts ∧ fs.mapM (c.lay ·.ty) = .ok ts ∧
      fs.findIdx? (·.name == f.text) = some i ∧ ts[i]? = some σ ∧
      lay c.st layDepth fd.ty = some σ := by
  have tuple := tupleLayout (c := c) visible decl layout
  obtain ⟨i,index,atField⟩ := storedIndex first
  have item : (fs.map (·.ty))[i]? = some fd.ty := by simp [atField]
  obtain ⟨ts,σ,same,mapped,hit,field⟩ := BodyExpr.projectionLayout (c := c) tuple item
  rw [mapFields] at mapped
  exact ⟨ts,i,σ,same,mapped,index,hit,field⟩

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
