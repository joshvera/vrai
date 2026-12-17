import Pipeline.Surface.Tr.Preservation.MatchDispatch

/-! Experimental F0019 / #249. Recover dispatch inputs from the scrutinee's
recorded spans and a single checked variant declaration. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch
open _root_.Surface TypedTLA

structure Recorded (cx : Cx) (owner : String) (tags : List String) (id j : Nat)
    (p : Path) (sp : Span) : Prop where
  variant : cx.st.types[id]? = some ⟨owner, .variant (tags.map fun name => ⟨name, []⟩)⟩
  typed : cx.tyAtRec cx.unit sp = some (.def_ id)
  plain : cx.wantAtRec cx.unit sp = none
  resolved : cx.resAtRec cx.unit p.span = some (.ctor (.def_ id) j)

variable {Δ : TyEnv} {cx : Cx} {id j k : Nat} {owner tag : String} {tags : List String}
  {p : Path} {sp : Span}

private theorem layout (cx : Cx) (tags : List String) :
    (tags.map (fun _ => ([] : List Check.Ty))).mapM
      (fun fs => do return Front.payloadTy (← fs.mapM cx.lay)) = .ok (payloads tags) := by
  induction tags with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,ih]
    rfl

/-- A constructor path supplies the very code tested by dispatch. No
recorded arm translations, assumed scrutinee term or auxiliary tables. -/
theorem recordedMatch {s : Schema} {arms : List Arm} {P : SExpr → TypedTLA.Action → Prop}
    (rec : Recorded cx owner tags id j p sp) (idx : tags[j]? = some tag)
    (known : flatNames cx (.def_ id) arms = true)
    (hs : Arms s owner (BodyAt (inner Δ cx (payloads tags)) cx (k+2) P) tags arms) :
    ∃ a, trMatchA (k+3) .empty Δ cx _ (Alg.act .empty .int) (Out.top .int)
        (.mk (.path p) sp) arms = .ok a ∧
      ∀ η, ∃ e b, selectArm s owner tag arms = some e ∧ P e b ∧
        evalActionM elabCfg η a.a =
          evalActionM elabCfg (η.extend cx.matchVar (code tags.length j)) b := by
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp idx
  obtain ⟨t,ok,ev⟩ := inject (Δ := Δ) tags j hj
  have cs : cx.ctorInfo (.def_ id) = .ok (constructors tags) := by
    simp [Cx.ctorInfo,rec.variant,constructors,List.map_map,Function.comp_def]
    rfl
  have ts : cx.payloadTys (.def_ id) = .ok (payloads tags) := by
    simp only [Cx.payloadTys,Cx.ctors,rec.variant,List.map_map,Function.comp_def,List.map_nil]
    exact layout cx tags
  have check : cx.checkTy (_root_.Surface.Expr.mk (.path p) sp).sp = .ok (.def_ id) := by
    rw [Cx.checkTy,show (_root_.Surface.Expr.mk (.path p) sp).sp = sp from rfl,rec.typed]
    rfl
  have term : tr (k+2) .empty Δ cx (.mk (.path p) sp) = .ok ⟨_,t⟩ := by
    have res : cx.res p.span = .ok (.ctor (.def_ id) j) := by rw [Cx.res,rec.resolved]; rfl
    rw [tr,rec.plain]
    simp only [trPath,Bind.bind,Except.bind,res]
    erw [ts]
    simp only [ok]
    rfl
  have len : (payloads tags).length = tags.length := List.length_map _
  have bound : j < (payloads tags).length := len.symm ▸ hj
  have ne : payloads tags ≠ [] := by intro h; simp [h] at bound
  obtain ⟨a,hit,run⟩ := dispatch check term known cs ts ne hs
  refine ⟨a,hit,fun η => ?_⟩
  rw [len] at run
  exact run η j tag hj idx (ev η)

end Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch
