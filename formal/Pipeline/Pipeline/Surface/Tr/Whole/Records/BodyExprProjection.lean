import Pipeline.Surface.Tr.Whole.Records.BodyExprTuple

/-! F0019, #440. Checked fields, tuple components and collection indices. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open Front (lay layAll layDepth)

variable {st b z : St} {d n i : Nat} {v y : V} {x key : SExpr} {w : Option Check.Ty}
  {sp isp : Span} {t : Check.Ty} {τ : Ty}

variable {f : Ident}

/-- The checker prefers the first stored field. Only a miss can call
derivedField and record a function at the field name. -/
inductive FieldEnd (m : St) (owner : Nat) (fs : List Check.Field) (f : Ident)
    (ty : Check.Ty) (z : St) : Prop where
  | stored {fd} (hit : fs.find? (·.name == f.text) = some fd)
      (result : ty = fd.ty) (last : z = m)
  | derived {key : String} (miss : fs.find? (·.name == f.text) = none)
      (lookup : (Check.derivedField owner f.text).run m = .ok (some (key,ty),m))
      (write : (Check.noteRes f.span (.fn key)).run m = .ok ((),z))

theorem fieldRun
    (run : (Check.exprBodyAt (d+1) (.mk (.field x f) sp) w).run b = .ok (v,z)) :
    ∃ base m owner fs, (Check.exprAt d x none).run b = .ok (base,m) ∧
      base.ty = .def_ owner ∧ m.types[owner]!.kind = .struct fs ∧
      FieldEnd m owner fs f v.ty z := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨base,m,child,fieldsRun⟩ := bindRun run
  obtain ⟨fields,u,decl,rest⟩ := bindRun fieldsRun
  clear run fieldsRun
  split at rest
  · rename_i owner fs
    have shape : base.ty = .def_ owner ∧ m.types[owner]!.kind = .struct fs ∧ u = m := by
      cases t : base.ty <;> rw [t] at decl <;> try cases decl
      rename_i id
      simp only [Check.structFields,Check.defOf,StateT.run_bind,StateT.run_get,
        StateT.run_pure,pure_bind] at decl
      cases h : m.types[id]!.kind <;> rw [h] at decl <;> cases decl
      exact ⟨rfl,h,rfl⟩
    obtain ⟨ty,kind,eq⟩ := shape
    subst u
    refine ⟨base,_,owner,fs,child,ty,kind,?_⟩
    split at rest
    · obtain ⟨_,_,get₁,last⟩ := bindRun rest
      cases get₁
      cases last
      exact .stored (by assumption) rfl rfl
    · obtain ⟨_,next,lookup,tail⟩ := bindRun rest
      split at tail
      · rename_i key t
        obtain ⟨_,_,write,last⟩ := bindRun tail
        cases last
        have same {q r} (h : (Check.derivedField owner f.text).run m = .ok (q,r)) : r = m := by
          cases h; rfl
        have eq := same lookup
        subst next
        exact .derived (key := key) (by assumption) lookup write
      · obtain ⟨_,_,_,bad⟩ := bindRun tail
        contradiction
  · obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

theorem componentRun
    (run : (Check.exprBodyAt (d+1) (.mk (.component x i isp) sp) w).run b = .ok (v,z)) :
    ∃ base cs, (Check.exprAt d x none).run b = .ok (base,z) ∧
      base.ty = .tuple cs ∧ cs[i]? = some v.ty := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨base,a,check,rest⟩ := bindRun run
  split at rest
  · rename_i cs eq
    split at rest
    · cases rest
      exact ⟨base,cs,check,by cases h : base.ty <;> rw [h] at eq <;> cases eq <;> rfl,by assumption⟩
    · obtain ⟨_,_,_,bad⟩ := bindRun rest
      contradiction
  · obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

inductive Domain (t : Check.Ty) : Check.Ty → Check.Ty → Prop where
  | seq : Domain t (.seq t) .int
  | map {k} : Domain t (.map k t) k

theorem indexRun
    (run : (Check.exprBodyAt (d+1) (.mk (.index x key) sp) w).run b = .ok (v,z)) :
    ∃ base a k arg, (Check.exprAt d x none).run b = .ok (base,a) ∧ Domain v.ty base.ty k ∧
      (Check.exprAt d key (some k)).run a = .ok (arg,z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨base,a,check,rest⟩ := bindRun run
  split at rest
  · rename_i k t eq
    obtain ⟨arg,u,argRun,last⟩ := bindRun rest
    cases last
    exact ⟨base,a,k,arg,check,eq.symm ▸ Domain.map,argRun⟩
  · rename_i t eq
    obtain ⟨arg,u,argRun,last⟩ := bindRun rest
    cases last
    exact ⟨base,a,.int,arg,check,eq.symm ▸ Domain.seq,argRun⟩
  · obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

private theorem intLay (h : Check.isInt t = true) : lay st (n+1) t = some .int := by
  cases t <;> first | rfl | contradiction

private theorem compatibleBoth (st : St) (n : Nat) :
    (∀ a b, Check.compatible a b = true → lay st n a = lay st n b) ∧
    (∀ as_ bs : List Check.Ty, as_.length = bs.length → Check.compatibleAll as_ bs = true →
      layAll st n as_ = layAll st n bs) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨single,many⟩ := ih
    constructor
    · intro a b h
      rw [Check.compatible.eq_def] at h
      split at h
      · rename_i same
        rw [eq_of_beq same]
      dsimp only at h
      split at h
      · rename_i ints
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ints
        rw [intLay ha,intLay hb]
      split at h <;> try contradiction
      · rw [lay,lay,single _ _ h]
      · rw [lay,lay,single _ _ h]
      · rw [lay,lay,single _ _ (Bool.and_eq_true_iff.mp h).1]
      · obtain ⟨keys,vals⟩ := Bool.and_eq_true_iff.mp h
        rw [lay,lay,single _ _ (Bool.and_eq_true_iff.mp keys).1,single _ _ vals]
      · obtain ⟨len,items⟩ := Bool.and_eq_true_iff.mp h
        rw [lay,lay,many _ _ (eq_of_beq len) items]
    · intro as_ bs len h
      cases as_ <;> cases bs <;> simp only [List.length_cons,List.length_nil,
        Nat.succ.injEq, Nat.succ_ne_zero] at len <;> try contradiction
      · rfl
      rw [Check.compatibleAll] at h
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      rw [layAll,layAll,single _ _ head,many _ _ len tail]

theorem compatibleLayout {a b : Check.Ty} (h : Check.compatible a b = true) :
    lay st n a = lay st n b := (compatibleBoth st n).1 _ _ h

theorem coerceLayout (same : lay st n v.ty = lay st n t) :
    lay st n (Check.coerce v t).ty = lay st n t := by
  unfold Check.coerce
  split
  · exact same
  split
  · rename_i narrow
    unfold Check.narrowsToNat at narrow
    have := eq_of_beq (Bool.and_eq_true_iff.mp narrow).2
    subst t
    split <;> first | rfl | split <;> rfl
  · simp only [Check.coerceTy]
    repeat' first | rfl | exact same | split | contradiction

theorem Trace.expectedLayout {a u : St} (trace : Trace d b x (some t) v a y u) :
    lay st n y.ty = lay st n t := by
  rw [trace.resultEq]
  exact coerceLayout (compatibleLayout (trace.accepts t rfl))

private theorem layoutList {c : Cx} {cs : List Check.Ty} {ts}
    (le : n ≤ layDepth) (h : layAll c.st n cs = some ts) :
    cs.mapM c.lay = .ok ts ∧
      ∀ (i : Nat) t, cs[i]? = some t → ∃ σ, ts[i]? = some σ ∧ lay c.st layDepth t = some σ := by
  induction cs generalizing n ts with
  | nil =>
    cases n with
    | zero => contradiction
    | succ => cases h; exact ⟨rfl,by simp⟩
  | cons t cs ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [layAll] at h
      cases head : lay c.st n t with
      | none => rw [head] at h; contradiction
      | some σ =>
        rw [head] at h
        cases tail : layAll c.st n cs with
        | none => rw [tail] at h; contradiction
        | some rest =>
          rw [tail] at h
          cases h
          obtain ⟨mapped,items⟩ := ih (by omega) tail
          have full := layoutMore (show n ≤ layDepth by omega) head
          constructor
          · have one : c.lay t = .ok σ := by unfold Cx.lay; rw [full]; rfl
            rw [List.mapM_cons,one,mapped]
            rfl
          · intro i u atIndex
            cases i with
            | zero => cases atIndex; exact ⟨_,rfl,full⟩
            | succ i => exact items i u atIndex

theorem projectionLayout {c : Cx} {cs : List Check.Ty}
    (layout : lay c.st layDepth (.tuple cs) = some τ) (item : cs[i]? = some t) :
    ∃ ts σ, τ = Front.tupTy ts ∧ cs.mapM c.lay = .ok ts ∧ ts[i]? = some σ ∧
      lay c.st layDepth t = some σ := by
  rw [show layDepth = (layDepth-1)+1 from rfl,lay] at layout
  cases h : layAll c.st (layDepth-1) cs with
  | none => rw [h] at layout; contradiction
  | some ts =>
    rw [h] at layout
    cases layout
    obtain ⟨mapped,items⟩ := layoutList (Nat.sub_le ..) h
    obtain ⟨σ,hit,lay⟩ := items i t item
    exact ⟨ts,σ,rfl,mapped,hit,lay⟩

/-- Recover the complete tuple, including zero-field records where
there is no projection to witness a field index. -/
theorem recordTuple {c : Cx} {id name fs}
    (visible : c.st.opaqueTys.contains id = false)
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩)
    (layout : lay c.st layDepth (.def_ id) = some τ) :
    ∃ ts, τ = Front.tupTy ts ∧ fs.mapM (c.lay ·.ty) = .ok ts := by
  rw [show layDepth = (layDepth-1)+1 from rfl,lay] at layout
  simp only [visible,Bool.false_eq_true,↓reduceIte,decl,Bind.bind,Option.bind] at layout
  cases h : layAll c.st (layDepth-1) (fs.map (·.ty)) with
  | none => rw [h] at layout; contradiction
  | some ts =>
    rw [h] at layout
    cases layout
    have mapped := (layoutList (Nat.sub_le ..) h).1
    rw [List.mapM_map] at mapped
    exact ⟨ts,rfl,mapped⟩

/-- A visible struct has the tuple layout of its fields in declaration
order. The index used by the translator selects the same first hit as
the checker's find?, even in a singleton record. -/
theorem storedLayout {c : Cx} {owner : Nat} {name : String} {fs : List Check.Field}
    {fd : Check.Field} {f : Ident}
    (visible : c.st.opaqueTys.contains owner = false)
    (decl : c.st.types[owner]? = some ⟨name,.struct fs⟩)
    (layout : lay c.st layDepth (.def_ owner) = some τ)
    (hit : fs.find? (·.name == f.text) = some fd) :
    ∃ ts σ i, τ = Front.tupTy ts ∧ fs.mapM (c.lay ·.ty) = .ok ts ∧
      fs.findIdx? (·.name == f.text) = some i ∧ ts[i]? = some σ ∧
      lay c.st layDepth fd.ty = some σ := by
  have tuple : lay c.st layDepth (.tuple (fs.map (·.ty))) = some τ := by
    rw [show layDepth = (layDepth-1)+1 from rfl,lay] at layout
    simp only [visible,Bool.false_eq_true,↓reduceIte,decl,Bind.bind,Option.bind] at layout
    exact layout
  rw [List.find?_eq_bind_findIdx?_getElem?] at hit
  cases index : fs.findIdx? (·.name == f.text) with
  | none => rw [index] at hit; contradiction
  | some i =>
    rw [index] at hit
    have item : (fs.map (·.ty))[i]? = some fd.ty := by
      rw [List.getElem?_map,show fs[i]? = some fd from hit]; rfl
    obtain ⟨ts,σ,rfl,mapped,slot,ty⟩ := projectionLayout tuple item
    rw [List.mapM_map] at mapped
    exact ⟨ts,σ,i,rfl,mapped,rfl,slot,ty⟩

theorem fieldAt {Φ Γ} {ts : List Ty} (item : ts[i]? = some τ)
    (term : Tm Φ Γ (Front.tupTy ts)) : ∃ a, Tm.field ts i term = .ok ⟨τ,a⟩ := by
  induction i generalizing ts with
  | zero =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      cases item
      cases ts <;> exact ⟨_,rfl⟩
  | succ i ih =>
    cases ts with
    | nil => simp at item
    | cons t ts =>
      cases ts with
      | nil => simp at item
      | cons u us => exact ih (ts := u :: us) item (Tm.snd term)

inductive Target (τ : Ty) : Ty → Ty → Prop where
  | seq : Target τ (.seq τ) .int
  | map {k} : Target τ (.map k τ) k

theorem Domain.layout {a k} {σ} (dom : Domain t a k)
    (layout : lay st layDepth a = some σ) (target : lay st layDepth t = some τ) :
    ∃ κ, lay st layDepth k = some κ ∧ Target τ σ κ := by
  cases dom with
  | seq =>
    rw [show layDepth = (layDepth-1)+1 from rfl,lay] at layout
    cases elem : lay st (layDepth-1) t with
    | none => rw [elem] at layout; contradiction
    | some u =>
      rw [elem] at layout
      cases layout
      rw [layoutMore (Nat.sub_le ..) elem] at target
      cases target
      exact ⟨.int,rfl,.seq⟩
  | @map k =>
    rw [show layDepth = (layDepth-1)+1 from rfl,lay] at layout
    cases key : lay st (layDepth-1) k with
    | none => rw [key] at layout; contradiction
    | some κ =>
      rw [key] at layout
      cases val : lay st (layDepth-1) t with
      | none => rw [val] at layout; contradiction
      | some u =>
        rw [val] at layout
        cases layout
        rw [layoutMore (Nat.sub_le ..) val] at target
        cases target
        exact ⟨κ,layoutMore (Nat.sub_le ..) key,.map⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
