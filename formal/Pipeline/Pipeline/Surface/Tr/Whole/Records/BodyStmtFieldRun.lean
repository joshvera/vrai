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

/-- A visible record uses exactly the tuple layout of its field types. -/
theorem storedLayout {c : Cx} {name} {τ : TypedTLA.Ty} {fd : Field}
    (visible : c.st.opaqueTys.contains owner = false)
    (decl : c.st.types[owner]? = some ⟨name,.struct fs⟩)
    (layout : lay c.st layDepth (.def_ owner) = some τ)
    (first : fs.find? (·.name == f.text) = some fd) :
    ∃ ts i σ, τ = Front.tupTy ts ∧ fs.mapM (c.lay ·.ty) = .ok ts ∧
      fs.findIdx? (·.name == f.text) = some i ∧ ts[i]? = some σ ∧
      lay c.st layDepth fd.ty = some σ := by
  have tuple : lay c.st layDepth (.tuple (fs.map (·.ty))) = some τ := by
    rw [← layout,show layDepth = (layDepth-1)+1 from rfl,lay,lay]
    simp only [visible,Bool.false_eq_true,↓reduceIte,decl,Option.bind_eq_bind]
    rfl
  obtain ⟨i,index,atField⟩ := storedIndex first
  have item : (fs.map (·.ty))[i]? = some fd.ty := by simp [atField]
  obtain ⟨ts,σ,same,mapped,hit,field⟩ := BodyExpr.projectionLayout (c := c) tuple item
  rw [mapFields] at mapped
  exact ⟨ts,i,σ,same,mapped,index,hit,field⟩

open BodyLimits (ScanCx typed resolved splitRun)
open BodyLimits.Failure (visit expected)
open BodyLayout (valueBudget)

private theorem direct {q : ScanCx} {r : Option Check.Res}
    (hit : (do
      let other ← BodyLimits.resolution q f.span
      if other.isSome then
        if (match typed q x.sp with
          | some (.def_ i) => match q.st.types[i]? with
            | some { kind := .struct fields, .. } => fields.any (·.name == f.text)
            | _ => false
          | _ => false) then
          BodyLimits.stop q f.span .siteConflict "intrinsic or field inherited a resolution"
      return other) = .ok r)
    {name} {fd : Field}
    (read : typed q x.sp = some (.def_ owner))
    (decl : q.st.types[owner]? = some ⟨name,.struct fs⟩)
    (first : fs.find? (·.name == f.text) = some fd) :
    r = none := by
  obtain ⟨other,_,tail⟩ := splitRun hit
  have same := List.find?_some first
  have present : fs.any (·.name == f.text) = true :=
    List.any_eq_true.mpr ⟨fd,List.mem_of_find?_eq_some first,same⟩
  cases other <;> simp only [read,decl,present] at tail <;> cases tail
  rfl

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
  have absent := direct (x := x) (f := f) lookup read decl first
  subst r
  exact tail

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Fields
