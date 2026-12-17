import Pipeline.Surface.Tr.Whole.Records.BodyExprCases

/-! F0019, #440. Variant construction from the recorded owner and index.
The checked children supply individual destinations. The proofs build
the payload tuple and inject it into the enclosing sum. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open Pipeline.Surface.Front (CTy)
open Families.Records (Entries Row)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {t : CTy} {sp : Span}
  {i k : Nat} {ts pts : List Ty} {τ : Ty} {p : _root_.Surface.Path}

set_option maxHeartbeats 1500000 in
theorem injectAt (slot : pts[i]? = some τ) (v : Tm Φ Γ τ) :
    ∃ a, Tm.inject pts i ⟨τ,v⟩ = .ok a := by
  have cast : v.at? τ "a constructor's payload" = .ok v := by
    simp only [Tm.at?,dite_eq_left rfl] <;> rfl
  induction pts generalizing i with
  | nil => simp at slot
  | cons a pts ih =>
    cases pts with
    | nil =>
      cases i with
      | zero =>
        have eq : a = τ := by simpa using slot
        subst a
        exact ⟨v,cast⟩
      | succ => simp at slot
    | cons b pts =>
      cases i with
      | zero =>
        have eq : a = τ := by simpa using slot
        subst a
        let left : E (Tm Φ Γ τ) → E (Tm Φ Γ (Front.sumTy (τ::b::pts))) :=
          fun r => do return Tm.inl (Front.sumTy (b::pts)) (← r)
        exact ⟨Tm.inl (Front.sumTy (b::pts)) v,congrArg left cast⟩
      | succ j =>
        obtain ⟨u,hit⟩ := ih (i := j) (by simpa using slot)
        let right : E (Tm Φ Γ (Front.sumTy (b::pts))) →
            E (Tm Φ Γ (Front.sumTy (a::b::pts))) :=
          fun r => do return Tm.inr a (← r)
        exact ⟨Tm.inr a u,congrArg right hit⟩

private theorem mappedSlot {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    {f : α → E β} (all : xs.mapM f = .ok ys) (index : xs[i]? = some x)
    (one : f x = .ok y) : ys[i]? = some y := by
  induction xs generalizing ys i with
  | nil => simp at index
  | cons a xs ih =>
    rw [List.mapM_cons] at all
    cases h : f a with
    | error => rw [h] at all; contradiction
    | ok v =>
      rw [h] at all
      cases r : xs.mapM f with
      | error => rw [r] at all; contradiction
      | ok vs =>
        rw [r] at all
        change Except.ok (ε := String) (v::vs) = .ok ys at all
        cases all
        cases i with
        | zero =>
          have eq : a = x := by simpa using index
          subst a
          rw [one] at h
          cases h
          rfl
        | succ j => exact ih (i := j) r (by simpa using index)

/-- Recover the payload slot from the same layout computation as the
whole sum. Nullary constructors occupy a Boolean slot. -/
theorem payloadSlot {cs : List (List CTy)} {fs : List CTy}
    (types : c.payloadTys t = .ok pts) (ctors : c.ctors t = .ok cs)
    (index : cs[i]? = some fs) (fields : fs.mapM c.lay = .ok ts) :
    pts[i]? = some (Front.payloadTy ts) := by
  simp only [Cx.payloadTys,ctors,Bind.bind,Except.bind] at types
  apply mappedSlot types index
  rw [fields]
  rfl

/-- Match each source argument to its checked destination, with no
truncation of either list. The translator ignores the label. -/
inductive Arguments (k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) :
    List CTy → List Ty → List SArg → Prop where
  | nil : Arguments k Φ Γ c [] [] []
  | cons {t τ a e name cs ts args} (head : trDest k Φ Γ c t τ e = .ok a)
      (tail : Arguments k Φ Γ c cs ts args) :
      Arguments k Φ Γ c (t::cs) (τ::ts) (.mk name e::args)

variable {cs : List CTy} {args : List SArg}

private theorem Arguments.collect (h : Arguments k Φ Γ c cs ts args)
    (f : (CTy × Ty) × SArg → E (STm Φ Γ))
    (one : ∀ t τ e name a, trDest k Φ Γ c t τ e = .ok a →
      f ((t,τ),.mk name e) = .ok ⟨τ,a⟩) :
    cs.length = ts.length ∧ ts.length = args.length ∧
      ∃ xs, ((cs.zip ts).zip args).mapM f = .ok xs ∧ xs.map (·.ty) = ts := by
  induction h with
  | nil => exact ⟨rfl,rfl,[],rfl,rfl⟩
  | @cons t τ a e name cs ts args head _ ih =>
    obtain ⟨left,right,xs,hit,types⟩ := ih
    refine ⟨congrArg Nat.succ left,congrArg Nat.succ right,⟨τ,a⟩::xs,?_,?_⟩
    · rw [List.zip_cons_cons,List.zip_cons_cons,List.mapM_cons,one _ _ _ _ _ head,hit]
      rfl
    · rw [List.map_cons,types]

theorem Arguments.tuple (h : Arguments k Φ Γ c cs ts args) :
    ∃ a, trArgs (k+1) Φ Γ c cs ts args = .ok a := by
  let f : (CTy × Ty) × SArg → E (STm Φ Γ) := fun ((t,τ),.mk _ e) => do
    return ⟨τ,← trDest k Φ Γ c t τ e⟩
  obtain ⟨left,right,xs,hit,types⟩ := h.collect f (by
    intro t τ e name a child
    simp only [f,child]; rfl)
  refine ⟨Tm.tup ts xs types,?_⟩
  rw [trArgs]
  simp only [left,right,bne_self_eq_false,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  erw [hit]
  simp only [Bind.bind,Except.bind,dite_eq_left types] <;> rfl

/-- The callee can be an ordinary path or the member of a specialized
owner. Both use the resolution at the path span. -/
inductive Callee (p : _root_.Surface.Path) : SExpr → Prop where
  | path (s) : Callee p (.mk (.path p) s)
  | generic (params member s) : Callee p (.mk (.genericPath p params (some member)) s)

variable {e : SExpr}

set_option maxHeartbeats 1500000 in
theorem positional {decls : List (List CTy)}
    (plain : c.wantAtRec c.unit sp = none) (callee : Callee p e)
    (resolution : c.resAtRec c.unit p.span = some (.ctor t i))
    (types : c.payloadTys t = .ok pts) (ctors : c.ctors t = .ok decls)
    (index : decls[i]? = some cs) (fields : cs.mapM c.lay = .ok ts)
    (children : Arguments k Φ Γ c cs ts args) :
    ∃ a, tr (k+3) Φ Γ c (.mk (.call e args) sp) = .ok ⟨Front.sumTy pts,a⟩ := by
  have slot := payloadSlot types ctors index fields
  obtain ⟨v,child⟩ := children.tuple
  rw [tr,plain]
  change ∃ a, trCall (k+2) Φ Γ c e args sp = .ok ⟨_,a⟩
  cases ts with
  | nil =>
    obtain ⟨a,hit⟩ := injectAt (Φ := Φ) (Γ := Γ) (τ := .bool) slot (Tm.boolLit false)
    refine ⟨a,?_⟩
    cases callee <;> rw [trCall] <;>
      simp only [pure,Except.pure,Bind.bind,Except.bind,resolution,types,ctors,index,fields,hit] <;> rfl
  | cons a ts =>
    obtain ⟨u,hit⟩ := injectAt (τ := Front.tupTy (a::ts)) slot v
    refine ⟨u,?_⟩
    cases callee <;> rw [trCall] <;>
      simp only [pure,Except.pure,Bind.bind,Except.bind,resolution,types,ctors,index,fields,child,hit] <;> rfl

theorem inferredSome {x : SExpr} {name : Option Ident} {l : Ty} {a : Tm Φ Γ τ}
    (plain : c.wantAtRec c.unit sp = none) (callee : Callee p e)
    (unresolved : c.resAtRec c.unit p.span = none) (spelling : p.segments.map (·.text) = ["Some"])
    (layout : c.tyAt sp = .ok (.sum l τ)) (child : trAt k Φ Γ c τ x = .ok a) :
    tr (k+2) Φ Γ c (.mk (.call e [.mk name x]) sp) = .ok ⟨.sum l τ,Tm.inr l a⟩ := by
  rw [tr,plain]
  change trCall (k+1) Φ Γ c e [.mk name x] sp = _
  cases callee <;> rw [trCall] <;>
    simp only [pure,Except.pure,Bind.bind,Except.bind,unresolved,spelling,layout,child] <;> rfl

theorem genericNullary {params member}
    (plain : c.wantAtRec c.unit sp = none) (read : c.res p.span = .ok (.ctor t i))
    (types : c.payloadTys t = .ok pts) (slot : pts[i]? = some .bool) :
    ∃ a, tr (k+2) Φ Γ c (.mk (.genericPath p params (some member)) sp) = .ok ⟨Front.sumTy pts,a⟩ := by
  obtain ⟨a,hit⟩ := constructorPath (Φ := Φ) (Γ := Γ) (sp := sp) (k := k) read types slot
  exact ⟨a,by rw [tr,plain]; exact hit⟩

theorem rowPayload {xs : List (STm Φ Γ)} (types : xs.map (·.ty) = ts) :
    ∃ a, payloadOf ts xs = .ok ⟨Front.payloadTy ts,a⟩ := by
  cases ts with
  | nil => exact ⟨Tm.boolLit false,rfl⟩
  | cons t ts =>
    refine ⟨Tm.tup (t::ts) xs types,?_⟩
    simp [payloadOf,tupOf,types,Front.payloadTy,Bind.bind,Except.bind,pure,Except.pure]

private theorem fieldTypes {fs : List Check.Field}
    (h : fs.mapM (c.lay ·.ty) = .ok ts) : (fs.map (·.ty)).mapM c.lay = .ok ts := by
  have same : (fs.map (·.ty)).mapM c.lay = fs.mapM (c.lay ·.ty) := by
    clear h
    induction fs with
    | nil => rfl
    | cons f fs ih => rw [List.map_cons,List.mapM_cons,List.mapM_cons,ih]
  exact same.trans h

set_option maxHeartbeats 2000000 in
/-- Named variant fields use the declaration at the recorded index.
No last-segment name comparison is needed, even for a qualified owner. -/
theorem namedVariant {id owner ctors} {ctor : Check.Ctor} {gs : Entries}
    {xs : List (STm Φ Γ)} (params : List TypeExpr)
    (plain : c.wantAtRec c.unit sp = none) (read : c.checkTy sp = .ok (.def_ id))
    (layout : c.lay (.def_ id) = .ok (Front.sumTy pts))
    (decl : c.st.types[id]? = some ⟨owner,.variant ctors⟩)
    (recorded : c.resAtRec c.unit p.span = some (.ctor (.def_ id) i))
    (index : ctors[i]? = some ctor) (types : c.payloadTys (.def_ id) = .ok pts)
    (fields : ctor.fields.mapM (c.lay ·.ty) = .ok ts)
    (row : Row k c gs (ts := ts) none 0 ctor.fields ts xs) :
    ∃ a, tr (k+2) Φ Γ c (.mk (.struct p params gs none) sp) = .ok ⟨Front.sumTy pts,a⟩ := by
  have chosen : c.literalCtor (.def_ id) (c.resAtRec c.unit p.span) = some (i,ctor.fields) := by
    simp [Cx.literalCtor,recorded,Cx.ctorInfo,decl,List.getElem?_map,index,
      Bind.bind,pure,Except.pure,guard]
  have table : c.ctors (.def_ id) = .ok (ctors.map fun x => x.fields.map (·.ty)) := by
    rw [Cx.ctors,decl]; rfl
  have slot := payloadSlot (i := i) types table (by rw [List.getElem?_map,index]; rfl)
    (fieldTypes fields)
  obtain ⟨v,value⟩ := rowPayload row.types
  obtain ⟨a,hit⟩ := injectAt slot v
  refine ⟨a,?_⟩
  rw [tr,plain]
  simp only [read,layout,decl,chosen,fields,types,Families.Records.fields row,value,hit,
    Bind.bind,Except.bind,pure,Except.pure,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    Tm.at?,dite_eq_left rfl,Tm.cast] <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
