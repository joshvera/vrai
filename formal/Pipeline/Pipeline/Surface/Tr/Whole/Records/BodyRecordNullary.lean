import Pipeline.Surface.Tr.Whole.Records.BodyRecordConstructors
import Pipeline.Surface.Tr.Whole.Records.BodyRecordReceiver
import Pipeline.Surface.Tr.Whole.Records.BodyRecordFlat

/-! F0019, #440. Recover a nullary constructor's slot from the
checker lookup and carry it past subsequent specializations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyHistory.Pass (Progress Tables Safe step)
open BodyLimits (Scanned)
open BodyStmt (scanCx)
open BodyStmt.Guard (variants variantRun rows)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {depth d n fuel : Nat} {p : _root_.Surface.Path} {s : Span}
  {args : List TypeExpr} {member : Option Ident}

private def NullaryRun (b mid : St) (pos : Span) (t : Check.Ty) : Prop :=
  ∃ a cs i name, Progress true b a ∧ variants a t = some cs ∧
    cs[i]? = some (⟨name,[]⟩ : Check.Ctor) ∧
    (Check.noteRes pos (.ctor t i)).run a = .ok ((),mid)

set_option maxHeartbeats 1200000 in
private theorem genericRun
    (run : (Check.exprBodyAt (d+1) (.mk (.genericPath p args member) s) w).run b = .ok (raw,mid)) :
    (∃ x, member = some x) ∧ NullaryRun b mid p.span raw.ty := by
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  obtain ⟨key,u,path,rest⟩ := bindRun run
  cases member with
  | none => contradiction
  | some x =>
    refine ⟨⟨x,rfl⟩,?_⟩
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at rest
    split at rest
    case isFalse => contradiction
    obtain ⟨t,a,inst,lookup⟩ := bindRun rest
    clear run rest
    rw [StateT.run_bind,variantRun,BodyHistory.okBind] at lookup
    split at lookup <;> try contradiction
    rename_i cs decl
    split at lookup <;> try contradiction
    rename_i i index
    split at lookup <;> try contradiction
    rename_i empty
    obtain ⟨_,_,note,finish⟩ := bindRun lookup
    rw [StateT.run_pure] at finish
    cases finish
    have pre : Progress true b a :=
      ((Safe.qualify _).progress path).trans (((step d).instGenericAt _ _ _).progress inst)
    rw [List.findIdx?_eq_fst_find?_zipIdx] at index
    obtain ⟨⟨k,j⟩,found,rfl⟩ := Option.map_eq_some_iff.mp index
    have hit : cs[j]? = some k := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    obtain ⟨name,fs⟩ := k
    simp [getElem!_def,hit] at empty
    subst fs
    exact ⟨a,cs,j,name,pre,decl,hit,note⟩

private theorem laterVariants {a z : St} {t : Check.Ty} {cs : List Check.Ctor}
    (later : Tables a z) (decl : variants a t = some cs) :
    variants z t = some cs := by
  cases t <;> try exact decl
  case def_ id =>
    unfold variants at decl ⊢
    by_cases h : id < a.types.size
    · have hz := Nat.lt_of_lt_of_le h later.size
      have eq := later.rows id h
      rw [Array.getElem?_eq_getElem hz,Array.getElem?_eq_getElem h] at eq
      rw [getElem!_pos z.types id hz,Option.some.inj eq,← getElem!_pos a.types id h]
      exact decl
    rw [getElem!_neg a.types id h] at decl
    contradiction

private theorem nullarySlot {t : Check.Ty} {cs : List Check.Ctor} {i : Nat} {name : String}
    (clear : c.st.opaqueTys = []) (decl : variants c.st t = some cs)
    (slot : cs[i]? = some (⟨name,[]⟩ : Check.Ctor))
    (layout : Front.lay c.st Front.layDepth t = some τ) :
    ∃ pts, τ = Front.sumTy pts ∧ c.payloadTys t = .ok pts ∧ pts[i]? = some .bool := by
  have table : c.ctorInfo t = .ok (rows cs) := by rw [BodyStmt.Guard.ctorInfo,decl]
  obtain ⟨pts,eq,types,all⟩ := flatLayouts clear table layout
  have found : (rows cs)[i]? = some (name,[]) := by rw [rows,List.getElem?_map,slot]; rfl
  obtain ⟨ts,fields,atTag,_⟩ := all _ i (List.mk_mem_zipIdx_iff_getElem?.mpr found)
  cases fields
  exact ⟨pts,eq,types,atTag⟩

private theorem scannedNullary {kind : ExprKind}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b (.mk kind s) w raw mid result after fuel Γ c τ)
    (callee : Callee p (.mk kind s))
    (run : NullaryRun b mid p.span raw.ty)
    (scan : Scanned depth (scanCx c) n (.value (.mk kind s)))
    (plain : c.wantAtRec c.unit s = none) :
    BodyExpr.Ready n Φ Γ c (.mk kind s) τ := by
  obtain ⟨a,cs,i,name,pre,decl,slot,note⟩ := run
  have form : BodyLayout.PathVisit.Form kind p.span := by
    cases callee
    · exact .plain
    · exact .generic
  obtain ⟨room,hit⟩ := here.finalPathWrite selected form scan pre note
  have read : c.res p.span = .ok (.ctor raw.ty i) := by rw [Cx.res,hit]; rfl
  have later := ((Safe.noteRes _ _).progress (b := true) note).tables rfl
  have clear : c.st.opaqueTys = [] := by
    obtain ⟨_,_,hc⟩ := here.checked
    obtain ⟨history⟩ := BodyHistory.checkedHistory hc
    rw [here.finalState]
    exact BodyHistory.Pass.noOpaque history
  obtain ⟨pts,rfl,types,index⟩ := nullarySlot (τ := τ) clear
    (laterVariants (later.trans (here.tables selected)) decl) slot
    (by rw [here.finalState,here.rawLayout])
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  obtain ⟨v,term⟩ := constructorPath (Φ := Φ) (Γ := Γ) (k := k) (sp := s) read types index
  apply BodyExpr.readyOfValue (by cases callee <;> rintro ⟨_,bad⟩ <;> contradiction)
  exact ⟨v,by cases callee <;> rw [tr,plain] <;> exact term⟩

/-- A checked generic value always names a variant member with no fields.
The lookup index and target injection both come from this visit. -/
theorem scannedGeneric
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.genericPath p args member) s) w raw mid result after fuel Γ c τ)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.genericPath p args member) s)))
    (plain : c.wantAtRec c.unit s = none) :
    BodyExpr.Ready n Φ Γ c (.mk (.genericPath p args member) s) τ := by
  obtain ⟨⟨x,rfl⟩,run⟩ := genericRun here.body
  exact scannedNullary selected here (.generic args x s) run scan plain

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
