import Pipeline.Surface.Tr.Preservation.RecordFields

/-! Experimental #249. Specifications of the real expression translator.
The base is exactly a variable. No let-bound temporary or freshness
assumption is used. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.IntLayout
open _root_.Surface TypedTLA Std.Do

variable {ks : Keys} {cx : Cx} {id d k : Nat} {Δ : TyEnv} {η : ValEnv}
  {s : Schema} {ρ : Locals} {a old : Assignment}

variable {gs : Entries} {sp b : Span} {v : Var}

structure Receiver (ks : Keys) (cx : Cx) (Δ : TyEnv) (ρ : Locals) (η : ValEnv)
    (old : Assignment) (b : Span) (v : Var) : Prop where
  src : ρ.lookup "self" = some (.state (rowOf ks old))
  name : cx.self = some v
  typed : Δ v = some (shape ks)
  run : η v = some (tuple ks old)
  plain : cx.wantAtRec cx.unit b = none

abbrev Post (Δ : TyEnv) := PostCond (STm .empty Δ) (.except String .pure)

theorem at_shape {e : SExpr} {t : Tm .empty Δ (shape ks)}
    (h : tr k .empty Δ cx e = .ok ⟨_,t⟩) :
    trAt (k+1) .empty Δ cx (shape ks) e = .ok t := by
  have eq : (do let lit ← tr k .empty Δ cx e
                lit.at (shape ks) "an expression") = .ok t := by
    rw [h]
    simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
  rw [trAt.eq_def]
  cases ks with
  | nil => exact eq
  | cons x xs => cases xs <;> exact eq

theorem self_term (r : Receiver ks cx Δ ρ η old b v) (k : Nat) :
    tr (k+1) .empty Δ cx (.mk .selfValue b) = .ok ⟨shape ks,⟨.var v,.var r.typed⟩⟩ := by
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
private theorem assemble {base : Option (Tm .empty Δ (shape ks))}
    {ts : List (STm .empty Δ)} {t : Tm .empty Δ (shape ks)}
    (fs : trFields (k+1) .empty Δ cx (fields ks) (types ks) gs base = .ok ts)
    (packed : tupOf (types ks) ts = .ok t) (Q : Post Δ) :
    Triple (do
      let xs ← trFields (k+1) .empty Δ cx (fields ks) (types ks) gs base
      let y ← tupOf (types ks) xs
      let z ← y.at? (shape ks) "a struct"
      pure (⟨shape ks,z⟩ : STm .empty Δ)) (Q.1 ⟨_,t⟩) Q := by
  have first := wp_ok fs
  have second := wp_ok packed
  have last := wp_ok (cast_same t)
  mvcgen [first,second,last] <;> exact fun hp => hp

theorem construct_wp (layout : Layout ks cx id) (h : Written ks s d k ρ cx Δ η a gs)
    (full : ∀ x ∈ ks, x ∈ names gs)
    (ty : cx.tyAtRec cx.unit sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (p : _root_.Surface.Path) :
    ∃ t : Tm .empty Δ (shape ks), evalM elabCfg .empty η t.e = .ok (tuple ks a) ∧
      ∀ Q : Post Δ, Triple (tr (k+2) .empty Δ cx (.mk (.struct p [] gs none) sp))
        (Q.1 ⟨_,t⟩) Q := by
  have fill : Fallback (Δ := Δ) ks gs a η none :=
    fun x hx miss => False.elim (miss (full x hx))
  obtain ⟨ts,t,fs,packed,run⟩ := packaged h fill
  obtain ⟨owner,slot⟩ := layout.slot
  have recorded : cx.checkTy sp = .ok (.def_ id) := by rw [Cx.checkTy,ty]; rfl
  refine ⟨t,run,fun Q => ?_⟩
  rw [tr,plain]
  simp only [recorded,Bind.bind,Except.bind,layout.lay,slot,layout_fields]
  exact assemble fs packed Q

theorem update_wp (layout : Layout ks cx id) (h : Written ks s d (k+1) ρ cx Δ η a gs)
    (r : Receiver ks cx Δ ρ η old b v)
    (kept : ∀ x ∈ ks, x ∉ names gs → a x = old x)
    (ty : cx.tyAtRec cx.unit sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (p : _root_.Surface.Path) :
    ∃ t : Tm .empty Δ (shape ks), evalM elabCfg .empty η t.e = .ok (tuple ks a) ∧
      ∀ Q : Post Δ, Triple (tr (k+3) .empty Δ cx
        (.mk (.struct p [] gs (some (.mk .selfValue b))) sp)) (Q.1 ⟨_,t⟩) Q := by
  let u : Tm .empty Δ (shape ks) := ⟨.var v,.var r.typed⟩
  have fill : Fallback ks gs a η (some u) :=
    fun x hx miss => ⟨u,old,rfl,by simp [u,evalM,r.run],(kept x hx miss).symm⟩
  obtain ⟨ts,t,fs,packed,run⟩ := packaged h fill
  obtain ⟨owner,slot⟩ := layout.slot
  have recorded : cx.checkTy sp = .ok (.def_ id) := by rw [Cx.checkTy,ty]; rfl
  refine ⟨t,run,fun Q => ?_⟩
  rw [tr,plain]
  simp only [recorded,Bind.bind,Except.bind,layout.lay,slot,layout_fields]
  erw [at_shape (self_term r k)]
  exact assemble fs packed Q

set_option linter.deprecated.syntax false in
theorem project_wp (layout : Layout ks cx id) {e : SExpr} {x : Ident} {i : Nat}
    {t : Tm .empty Δ (shape ks)} {u : Tm .empty Δ .int}
    (ty : cx.tyAtRec cx.unit e.sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (hit : (fields ks).findIdx? (·.name == x.text) = some i)
    (term : tr k .empty Δ cx e = .ok ⟨_,t⟩)
    (field : Tm.field (types ks) i t = .ok ⟨_,u⟩) (Q : Post Δ) :
    Triple (tr (k+2) .empty Δ cx (.mk (.field e x) sp)) (Q.1 ⟨_,u⟩) Q := by
  have recorded : cx.checkTy e.sp = .ok (.def_ id) := by rw [Cx.checkTy,ty]; rfl
  have read : readsHandler cx (.def_ id) = .ok () := by rw [readsHandler,layout.clear]; rfl
  obtain ⟨owner,slot⟩ := layout.slot
  have decl : cx.structFields (.def_ id) = .ok (fields ks) := by rw [Cx.structFields,slot]; rfl
  rw [tr,plain]
  simp only [recorded,Bind.bind,Except.bind,read,decl,layout_fields,hit]
  change Triple (do
    let y ← trAt (k+1) .empty Δ cx (shape ks) e
    Tm.field (types ks) i y) (Q.1 ⟨_,u⟩) Q
  have first := wp_ok (at_shape term)
  have second := wp_ok field
  mvcgen [first,second] <;> exact fun hp => hp

theorem literal {x : Ident} {n : Int} (eq : a x.text = n) (fits : i64 n = true)
    (plain : cx.wantAtRec cx.unit sp = none) (int : bvAt cx sp = none) :
    Supplied s (d+1) (k+3) ρ cx Δ η a (x,some (.mk (.int n) sp)) := by
  refine .expression x _ (Tm.intLit n) ?_ ?_ ?_
  · simp [value,checked,eq,fits]
  · intro Q
    rw [trDest]
    erw [plain]
    change Triple (trAt (k+2) .empty Δ cx .int (.mk (.int n) sp)) _ _
    rw [trAt.eq_def]
    simp only [tr,plain,int]
    exact fun hp => hp
  · rw [eq]
    change (if i64 n then EvalRes.ok (.int n) else .err) = _
    simp [fits]

end Pipeline.Surface.Tr.Fragment.Preservation.IntLayout
