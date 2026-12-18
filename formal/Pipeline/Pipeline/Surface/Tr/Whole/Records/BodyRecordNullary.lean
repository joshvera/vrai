import Pipeline.Surface.Tr.Whole.Records.BodyRecordConstructors
import Pipeline.Surface.Tr.Whole.Records.BodyRecordReceiver
import Pipeline.Surface.Tr.Whole.Records.BodyRecordResolution
import Pipeline.Surface.Tr.Whole.Records.BodyRecordFlat

/-! F0019, #440. Recover a nullary constructor's slot from the
checker lookup and carry it past subsequent specializations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyHistory.Pass (Progress Tables Safe step)
open BodyLimits (Scanned)
open ValueScan (scanCx)
open BodyStmt.Guard (variants variantRun rows)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {depth d n fuel : Nat} {p : _root_.Surface.Path} {s : Span}
  {args : List _root_.Surface.TypeExpr} {member : Option Ident}

def NullaryRun (b mid : St) (pos : Span) (t : Check.Ty) : Prop :=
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
    obtain ⟨k,hit⟩ := BodyStmt.Guard.foundIndex index
    obtain ⟨name,fs⟩ := k
    simp [getElem!_def,hit] at empty
    subst fs
    exact ⟨a,cs,i,name,pre,decl,hit,note⟩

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

/-- Earlier field expressions may allocate types. The registered
constructors still point to the same declarations and indices. -/
theorem registryLater {a : St} (registered : BodyStmt.Guard.Registry b)
    (later : Tables b a) : BodyStmt.Guard.Registry a := by
  intro key id i hit
  obtain ⟨cs,k,decl,slot⟩ := registered key id i (by rwa [later.globals] at hit)
  exact ⟨cs,k,laterVariants later decl,slot⟩

theorem nullarySlot {a : St} {t : Check.Ty} {cs : List Check.Ctor} {i : Nat} {name : String}
    (clear : c.st.opaqueTys = []) (later : Tables a c.st) (decl : variants a t = some cs)
    (slot : cs[i]? = some (⟨name,[]⟩ : Check.Ctor))
    (layout : Front.lay c.st Front.layDepth t = some τ) :
    ∃ pts, τ = Front.sumTy pts ∧ c.payloadTys t = .ok pts ∧ pts[i]? = some .bool := by
  have table : c.ctorInfo t = .ok (rows cs) := by rw [BodyStmt.Guard.ctorInfo,laterVariants later decl]
  obtain ⟨pts,eq,types,all⟩ := flatLayouts clear table layout
  have found : (rows cs)[i]? = some (name,[]) := by rw [rows,List.getElem?_map,slot]; rfl
  obtain ⟨ts,fields,atTag,_⟩ := all _ i (List.mk_mem_zipIdx_iff_getElem?.mpr found)
  cases fields
  exact ⟨pts,eq,types,atTag⟩

/-- The path lookup and injection use the fuel remaining after any
conversion. Both kinds of constructor path use the same resolution. -/
theorem scannedNullary {kind : ExprKind} {mark fee}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b (.mk kind s) w raw mid result after fuel Γ c τ)
    (callee : Callee p (.mk kind s))
    (run : NullaryRun b mid p.span raw.ty)
    (scan : Scanned depth (scanCx c) (n+fee) (.value (.mk kind s)))
    (entry : ValueEntry c s mark fee) :
    BodyExpr.Ready n Φ Γ {c with met := mark} (.mk kind s) τ := by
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
    (later.trans (here.tables selected)) decl slot
    (by rw [here.finalState,here.rawLayout])
  rw [entry.charge] at room
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  obtain ⟨v,term⟩ := constructorPath (Φ := Φ) (Γ := Γ) (k := k) (sp := s)
    (cx := {c with met := mark}) read types index
  apply BodyExpr.readyOfValue (by cases callee <;> rintro ⟨_,bad⟩ <;> contradiction)
  refine ⟨v,?_⟩
  cases entry with
  | plain h => cases callee <;> rw [tr,h] <;> exact term
  | marked h =>
    let cx := {c with met := some (c.unit,s.lo,s.hi)}
    have own : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx]
    change cx.wantAtRec cx.unit s = _ at h
    change tr _ _ _ cx _ = _
    cases callee <;> rw [tr,h] <;> simp only [own,Bool.false_eq_true,↓reduceIte] <;> exact term

/-- A checked generic value always names a variant member with no fields.
The lookup index and target injection both come from this visit. -/
theorem scannedGeneric {mark fee}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.genericPath p args member) s) w raw mid result after fuel Γ c τ)
    (scan : Scanned depth (scanCx c) (n+fee) (.value (.mk (.genericPath p args member) s)))
    (entry : ValueEntry c s mark fee) :
    BodyExpr.Ready n Φ Γ {c with met := mark} (.mk (.genericPath p args member) s) τ := by
  obtain ⟨⟨x,rfl⟩,run⟩ := genericRun here.body
  exact scannedNullary selected here (.generic args x s) run scan entry

/-- Nonlocal reads left for the constant and atom cases. Both record
a name in the input state. Only a constant checks a definition next. -/
def OtherRun (d : Nat) (b : St) (p : _root_.Surface.Path) (raw : V) (mid : St) : Prop :=
  (∃ key u pos, (Check.noteRes p.span (.const key)).run b = .ok ((),u) ∧
    (Check.constTyAt d key pos).run u = .ok (raw.ty,mid)) ∨
  (∃ id i, raw.ty = .def_ id ∧ (Check.noteRes p.span (.atom id i)).run b = .ok ((),mid))

set_option maxHeartbeats 2500000 in
theorem pathAlternatives (registered : BodyStmt.Guard.Registry b)
    (h : (Check.pathExprAt (d+1) p w).run b = .ok (raw,mid)) :
    LocalPath b p ∨ OtherRun d b p raw mid ∨ NullaryRun b mid p.span raw.ty := by
  rw [Check.pathExprAt.eq_def] at h
  dsimp only at h
  split at h
  case' h_1 x seg =>
    simp only [Check.lookup,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at h
    split at h
    case h_1 t info visible => exact .inl ⟨x,t,info,seg,visible⟩
  all_goals
    right
    have scope : (Check.scopedPath p).run b = .ok (Check.scopedPath.go b b.cur p.segments,b) := rfl
    simp only [StateT.run_bind,scope,BodyHistory.okBind] at h
    generalize Check.scopedPath.go b b.cur p.segments = pair at h
    obtain ⟨j,xs⟩ := pair
    dsimp only at h
    split at h
    case' h_1 x =>
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at h
      split at h
      case isTrue =>
        obtain ⟨_,_,note,tail⟩ := bindRun h
        obtain ⟨_,_,checked,last⟩ := bindRun tail
        cases last
        exact .inl (.inl ⟨_,_,_,note,checked⟩)
    all_goals
      try
        simp only [StateT.run_bind,StateT.run_get,pure_bind] at h
        split at h
        case' isTrue =>
          simp only [StateT.run_bind,StateT.run_get,pure_bind] at h
          split at h
          case' h_1 =>
            split at h
            case h_1 =>
              obtain ⟨_,_,note,last⟩ := bindRun h
              cases last
              exact .inl (.inr ⟨_,_,rfl,note⟩)
      all_goals
        obtain ⟨res,a,lookup,tail⟩ := bindRun h
        clear h
        split at tail
        · rename_i vt i
          obtain ⟨cs,k,decl,slot⟩ := registryIndex registered lookup
          rw [StateT.run_bind,variantRun,BodyHistory.okBind,decl] at tail
          split at tail <;> try contradiction
          rename_i empty
          obtain ⟨_,_,note,last⟩ := bindRun tail
          cases last
          obtain ⟨name,fs⟩ := k
          simp [getElem!_def,slot] at empty
          subst fs
          exact .inr ⟨_,_,_,_,((step d).resolveCtorAt _ _).progress lookup,decl,slot,note⟩
        · rw [StateT.run_bind,StateT.run_get,pure_bind] at tail
          obtain ⟨_,_,_,fail⟩ := bindRun tail
          split at fail <;> try contradiction
          rw [StateT.run_bind,StateT.run_get,pure_bind] at fail
          split at fail <;> try contradiction
          obtain ⟨_,_,_,last⟩ := bindRun fail
          split at last <;> contradiction

def PendingPath (c : Cx) (p : _root_.Surface.Path) : Prop :=
  (∃ key, c.resAtRec c.unit p.span = some (.const key)) ∨
  (∃ id i, c.resAtRec c.unit p.span = some (.atom id i))

/-- The fallback only handles recorded constants and atoms. The
constructor case takes no resolution, tag, or layout assumption. -/
theorem scannedPath {mark fee}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.path p) s) w raw mid result after fuel Γ c τ)
    (scan : Scanned depth (scanCx c) (n+fee) (.value (.mk (.path p) s)))
    (entry : ValueEntry c s mark fee)
    (other : ¬ LocalPath b p → PendingPath c p → ∀ {i}, d = i+1 → OtherRun i b p raw mid →
      BodyExpr.Ready n Φ Γ {c with met := mark} (.mk (.path p) s) τ) :
    BodyExpr.Ready n Φ Γ {c with met := mark} (.mk (.path p) s) τ := by
  by_cases localHit : LocalPath b p
  · exact scannedLocal selected here localHit scan entry
  cases d with
  | zero =>
    have run := here.body
    rw [Check.exprBodyAt.eq_def] at run
    dsimp only [Expr.k] at run
    rw [Check.pathExprAt] at run
    contradiction
  | succ d =>
    have run := here.body
    rw [Check.exprBodyAt.eq_def] at run
    dsimp only [Expr.k] at run
    rcases pathAlternatives (here.registry selected) run with seen | reads | ctor
    · exact False.elim (localHit seen)
    · refine other localHit ?_ rfl reads
      rcases reads with ⟨key,u,pos,note,checked⟩ | ⟨id,i,_,note⟩
      · exact .inl ⟨key,(here.constantWrite selected scan note checked).2⟩
      exact .inr ⟨id,i,(here.finalPathWrite selected .plain scan (.refl _) note).2⟩
    exact scannedNullary selected here (.path s) ctor scan entry

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
