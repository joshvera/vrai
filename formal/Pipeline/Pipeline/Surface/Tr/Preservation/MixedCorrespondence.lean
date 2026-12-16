import Pipeline.Surface.Tr.Preservation.MixedFields

/-! Experimental #249. Compose the real translation of a construction,
a spread from a variable receiver, and field projection. The result
relates successful evaluations. It makes no assertion about errors in
choice arms or the order in which errors are observed. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.MixedLayout
open _root_.Surface TypedTLA Std.Do
open IntLayout (Keys Entries names source readField Post okOfWp variable_term)

variable {σ : Kinds} {ks : Keys} {cx : Cx} {id d k : Nat} {Δ : TyEnv} {η : ValEnv}
  {s : Schema} {ρ : Locals} {a old : Assignment σ}
  {gs : Entries} {sp b : Span} {v : Var} {e : SExpr}

structure Receiver (ks : Keys) (cx : Cx) (Δ : TyEnv) (ρ : Locals) (η : ValEnv)
    (old : Assignment σ) (b : Span) (v : Var) : Prop where
  src : ρ.lookup "self" = some (.state (rowOf ks old))
  name : cx.self = some v
  typed : Δ v = some (shape σ ks)
  run : η v = some (tuple ks old)
  plain : cx.wantAtRec cx.unit b = none

theorem at_shape {e : SExpr} {t : Tm .empty Δ (shape σ ks)}
    (h : tr k .empty Δ cx e = .ok ⟨_,t⟩) :
    trAt (k+1) .empty Δ cx (shape σ ks) e = .ok t := by
  have eq : (do let lit ← tr k .empty Δ cx e
                lit.at (shape σ ks) "an expression") = .ok t := by
    rw [h]
    simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
  rw [trAt.eq_def]
  cases ks with
  | nil => exact eq
  | cons x xs =>
    cases xs with
    | cons => exact eq
    | nil =>
      -- Only a singleton can expose a bare scalar to trAt. No scalar
      -- here is a bitvector or a set of bitvectors.
      generalize hty : shape σ [x] = τ at t eq ⊢
      change (σ x).target = τ at hty
      cases ht : σ x with
      | int | bool => rw [ht] at hty; subst τ; exact eq
      | tag o j cs =>
        rw [ht] at hty
        subst τ
        cases cs with
        | nil => exact eq
        | cons y ys => cases ys <;> exact eq

theorem self_term (r : Receiver ks cx Δ ρ η old b v) (k : Nat) :
    tr (k+1) .empty Δ cx (.mk .selfValue b) = .ok ⟨shape σ ks,⟨.var v,.var r.typed⟩⟩ := by
  rw [tr,r.plain,r.name]
  exact variable_term r.typed

private theorem cast_same {τ : Ty} (t : Tm .empty Δ τ) :
    t.at? τ "a struct" = .ok t := by
  simp [Tm.at?,Tm.cast,pure,Except.pure]

private theorem wp_ok {α : Type} {p : E α} {x : α} (eq : p = .ok x)
    (Q : PostCond α (.except String .pure)) : Triple p (Q.1 x) Q := by
  rw [eq]
  exact fun hp => hp

-- Compose the two real monadic children before the final checked cast.
set_option linter.deprecated.syntax false in
private theorem assemble {base : Option (Tm .empty Δ (shape σ ks))}
    {ts : List (STm .empty Δ)} {t : Tm .empty Δ (shape σ ks)}
    (fs : trFields (k+1) .empty Δ cx (fields σ ks) (types σ ks) gs base = .ok ts)
    (packed : tupOf (types σ ks) ts = .ok t) (Q : Post Δ) :
    Triple (do
      let xs ← trFields (k+1) .empty Δ cx (fields σ ks) (types σ ks) gs base
      let y ← tupOf (types σ ks) xs
      let z ← y.at? (shape σ ks) "a struct"
      pure (⟨shape σ ks,z⟩ : STm .empty Δ)) (Q.1 ⟨_,t⟩) Q := by
  have first := wp_ok fs
  have second := wp_ok packed
  have last := wp_ok (cast_same t)
  mvcgen [first,second,last] <;> exact fun hp => hp

theorem construct_wp (layout : Layout σ ks s cx id) (h : Written ks s d k ρ cx Δ η a gs)
    (full : ∀ x ∈ ks, x ∈ names gs)
    (ty : cx.tyAtRec cx.unit sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (p : _root_.Surface.Path) :
    ∃ t : Tm .empty Δ (shape σ ks), evalM elabCfg .empty η t.e = .ok (tuple ks a) ∧
      ∀ Q : Post Δ, Triple (tr (k+2) .empty Δ cx (.mk (.struct p [] gs none) sp))
        (Q.1 ⟨_,t⟩) Q := by
  have fill : Fallback (Δ := Δ) ks gs a η none :=
    fun x hx miss => False.elim (miss (full x hx))
  obtain ⟨ts,t,fs,packed,run⟩ := packaged h fill
  have slot := layout.slot
  have recorded : cx.checkTy sp = .ok (.def_ id) := by rw [Cx.checkTy,ty]; rfl
  refine ⟨t,run,fun Q => ?_⟩
  rw [tr,plain]
  simp only [recorded,Bind.bind,Except.bind,layout.lay,slot,layout.layout_fields]
  exact assemble fs packed Q

theorem update_wp (layout : Layout σ ks s cx id) (h : Written ks s d (k+1) ρ cx Δ η a gs)
    (r : Receiver ks cx Δ ρ η old b v)
    (kept : ∀ x ∈ ks, x ∉ names gs → a x = old x)
    (ty : cx.tyAtRec cx.unit sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (p : _root_.Surface.Path) :
    ∃ t : Tm .empty Δ (shape σ ks), evalM elabCfg .empty η t.e = .ok (tuple ks a) ∧
      ∀ Q : Post Δ, Triple (tr (k+3) .empty Δ cx
        (.mk (.struct p [] gs (some (.mk .selfValue b))) sp)) (Q.1 ⟨_,t⟩) Q := by
  let u : Tm .empty Δ (shape σ ks) := ⟨.var v,.var r.typed⟩
  have fill : Fallback ks gs a η (some u) :=
    fun x hx miss => ⟨u,old,rfl,by simp [u,evalM,r.run],(kept x hx miss).symm⟩
  obtain ⟨ts,t,fs,packed,run⟩ := packaged h fill
  have slot := layout.slot
  have recorded : cx.checkTy sp = .ok (.def_ id) := by rw [Cx.checkTy,ty]; rfl
  refine ⟨t,run,fun Q => ?_⟩
  rw [tr,plain]
  simp only [recorded,Bind.bind,Except.bind,layout.lay,slot,layout.layout_fields]
  erw [at_shape (self_term r k)]
  exact assemble fs packed Q

set_option linter.deprecated.syntax false in
theorem project_wp (layout : Layout σ ks s cx id) {e : SExpr} {x : Ident} {i : Nat}
    {t : Tm .empty Δ (shape σ ks)} {u : Tm .empty Δ (σ x.text).target}
    (ty : cx.tyAtRec cx.unit e.sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (hit : (fields σ ks).findIdx? (·.name == x.text) = some i)
    (term : tr k .empty Δ cx e = .ok ⟨_,t⟩)
    (field : Tm.field (types σ ks) i t = .ok ⟨_,u⟩) (Q : Post Δ) :
    Triple (tr (k+2) .empty Δ cx (.mk (.field e x) sp)) (Q.1 ⟨_,u⟩) Q := by
  have recorded : cx.checkTy e.sp = .ok (.def_ id) := by rw [Cx.checkTy,ty]; rfl
  have read : readsHandler cx (.def_ id) = .ok () := by rw [readsHandler,layout.clear]; rfl
  have slot := layout.slot
  have decl : cx.structFields (.def_ id) = .ok (fields σ ks) := by rw [Cx.structFields,slot]; rfl
  rw [tr,plain]
  simp only [recorded,Bind.bind,Except.bind,read,decl,layout.layout_fields,hit]
  change Triple (do
    let y ← trAt (k+1) .empty Δ cx (shape σ ks) e
    Tm.field (types σ ks) i y) (Q.1 ⟨_,u⟩) Q
  have first := wp_ok (at_shape term)
  have second := wp_ok field
  mvcgen [first,second] <;> exact fun hp => hp

def Corresponds (ks : Keys) (s : Schema) (d k : Nat) (ρ : Locals) (cx : Cx)
    (Δ : TyEnv) (η : ValEnv) (e : SExpr) (a : Assignment σ) : Prop :=
  source s d ρ e = some (.state (rowOf ks a)) ∧
  ∃ t : Tm .empty Δ (shape σ ks), tr k .empty Δ cx e = .ok ⟨_,t⟩ ∧
    evalM elabCfg .empty η t.e = .ok (tuple ks a)

theorem construct (layout : Layout σ ks s cx id) (h : Written ks s d k ρ cx Δ η a gs)
    (full : ∀ x ∈ ks, x ∈ names gs)
    (ty : cx.tyAtRec cx.unit sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (p : _root_.Surface.Path) :
    Corresponds ks s d (k+2) ρ cx Δ η (.mk (.struct p [] gs none) sp) a := by
  obtain ⟨t,run,wp⟩ := construct_wp layout h full ty plain p
  exact ⟨construct_source layout h full p sp,t,okOfWp wp,run⟩

/-- The explicit fields override the original receiver by name. Both
source lookup and the translated tuple use that same assignment. -/
theorem update (layout : Layout σ ks s cx id) (h : Written ks s (d+1) (k+1) ρ cx Δ η a gs)
    (r : Receiver ks cx Δ ρ η old b v)
    (ty : cx.tyAtRec cx.unit sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (p : _root_.Surface.Path) :
    Corresponds ks s (d+1) (k+3) ρ cx Δ η
      (.mk (.struct p [] gs (some (.mk .selfValue b))) sp) (override gs a old) := by
  have kept : ∀ x ∈ ks, x ∉ names gs → override gs a old x = old x :=
    fun _ _ miss => ite_eq_right miss
  obtain ⟨t,run,wp⟩ := update_wp layout (h.overlay old) r kept ty plain p
  exact ⟨update_source layout (h.overlay old) r.src kept p sp b,t,okOfWp wp,run⟩

theorem receiver (r : Receiver ks cx Δ ρ η old b v) (s : Schema) (d k : Nat) :
    Corresponds ks s d (k+1) ρ cx Δ η (.mk .selfValue b) old :=
  ⟨r.src,_,self_term r k,by simp [evalM,r.run]⟩

def Projects (σ : Kinds) (s : Schema) (d k : Nat) (ρ : Locals) (cx : Cx) (Δ : TyEnv) (η : ValEnv)
    (e : SExpr) (x : Ident) (sp : Span) (val : (σ x.text).Data) : Prop :=
  readField (source s d ρ e) x.text = some (.scalar ((σ x.text).scalar val)) ∧
  ∃ t : Tm .empty Δ (σ x.text).target, tr k .empty Δ cx (.mk (.field e x) sp) = .ok ⟨_,t⟩ ∧
    evalM elabCfg .empty η t.e = .ok ((σ x.text).encode val)

theorem project (layout : Layout σ ks s cx id) (h : Corresponds ks s d k ρ cx Δ η e a)
    {x : Ident} (mem : x.text ∈ ks)
    (ty : cx.tyAtRec cx.unit e.sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none) :
    Projects σ s d (k+2) ρ cx Δ η e x sp (a x.text) := by
  obtain ⟨src,t,term,run⟩ := h
  obtain ⟨i,hit,key⟩ := index σ mem
  obtain ⟨u,field,ev⟩ := field_value key run
  exact ⟨by simp [readField,src,row_lookup mem],u,
    okOfWp (project_wp layout ty plain hit term field),ev⟩

/-- If the base uses the existing evaluator, so does projection. -/
theorem ordinary_projection {x : Ident} {val : (σ x.text).Data}
    (h : Projects σ s d k ρ cx Δ η e x sp val)
    (base : source s d ρ e = value s true (d+1) ρ (some .state) e) :
    value s true (d+2) ρ (some (σ x.text).sort) (.mk (.field e x) sp) =
      some (.scalar ((σ x.text).scalar val)) := by
  have read := h.1
  rw [base] at read
  exact read

/-- Every label omitted by a spread reads its original value through
both the local source rule and the actual translated projection. -/
theorem unchanged (layout : Layout σ ks s cx id) (h : Written ks s (d+1) (k+1) ρ cx Δ η a gs)
    (r : Receiver ks cx Δ ρ η old b v)
    (ty : cx.tyAtRec cx.unit sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (p : _root_.Surface.Path) {x : Ident} (mem : x.text ∈ ks) (miss : x.text ∉ names gs)
    {out : Span} (clean : cx.wantAtRec cx.unit out = none) :
    Projects σ s (d+1) (k+5) ρ cx Δ η
      (.mk (.struct p [] gs (some (.mk .selfValue b))) sp) x out (old x.text) := by
  have proj := project layout (update layout h r ty plain p) mem ty clean
  simpa only [override,ite_eq_right miss] using proj

/-- A crossed tuple fails even when checking just the typed side. -/
theorem rejects (h : Corresponds ks s d k ρ cx Δ η e a)
    {bad : Val} (ne : tuple ks a ≠ bad) :
    ¬ ∃ t : Tm .empty Δ (shape σ ks), tr k .empty Δ cx e = .ok ⟨_,t⟩ ∧
      evalM elabCfg .empty η t.e = .ok bad := by
  obtain ⟨_,t,good,run⟩ := h
  rintro ⟨u,built,wrong⟩
  rw [good] at built
  cases built
  exact ne (EvalRes.ok.inj (run.symm.trans wrong))

end Pipeline.Surface.Tr.Fragment.Preservation.MixedLayout
