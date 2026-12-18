import Pipeline.Surface.Tr.Whole.Records.BodyPathWrite
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocalScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueTables

/-! F0019, #440. Select a stored row from the base check, transport
it to the final model and project the checked component. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyLimits (Scanned)
open BodyStmt (scanCx)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {depth d n fuel : Nat} {s : Span} {e : SExpr} {f : Ident}

private theorem structRead {t : Check.Ty} {id : Nat} {fs : List Check.Field}
    (query : (Check.structFields t).run b = .ok (some (id,fs),mid)) :
    mid = b ∧ t = .def_ id ∧ ∃ name, b.types[id]? = some ⟨name,.struct fs⟩ := by
  cases t <;> try cases query
  case def_ j =>
    simp only [Check.structFields,Check.defOf,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at query
    rw [getElem!_def] at query
    cases row : b.types[j]? with
    | none => rw [row] at query; cases query
    | some r =>
      obtain ⟨name,k⟩ := r
      rw [row] at query
      cases k <;> cases query
      exact ⟨rfl,rfl,_,row⟩

/-- In the stored case the checker performs no further writes after
the base. A derived field records a function resolution instead. -/
theorem fieldRun
    (run : (Check.exprBodyAt (d+1) (.mk (.field e f) s) w).run b = .ok (raw,mid)) :
    ∃ v u id name fs, (Check.exprAt d e none).run b = .ok (v,u) ∧
      v.ty = .def_ id ∧ u.types[id]? = some ⟨name,.struct fs⟩ ∧
      ((∃ fd, fs.find? (·.name == f.text) = some fd ∧ fd.ty = raw.ty ∧ u = mid) ∨
       (fs.find? (·.name == f.text) = none ∧ ∃ key,
          (Check.derivedField id f.text).run u = .ok (some (key,raw.ty),u) ∧
          (Check.noteRes f.span (.fn key)).run u = .ok ((),mid))) := by
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  obtain ⟨v,u,expr,rest⟩ := bindRun run
  obtain ⟨opt,m,read,body⟩ := bindRun rest
  cases opt with
  | none => obtain ⟨_,_,_,bad⟩ := bindRun body; contradiction
  | some pair =>
    obtain ⟨id,fs⟩ := pair
    obtain ⟨same,ty,name,row⟩ := structRead read
    subst m
    refine ⟨_,_,_,_,_,expr,ty,row,?_⟩
    dsimp only at body
    split at body
    · rename_i fd hit
      cases body
      exact .inl ⟨fd,hit,rfl,rfl⟩
    · rename_i miss
      obtain ⟨o,z,derived,last⟩ := bindRun body
      cases o with
      | none => obtain ⟨_,_,_,bad⟩ := bindRun last; contradiction
      | some pair =>
        obtain ⟨key,t⟩ := pair
        have unchanged : z = u := by
          have eq := derived
          simp only [Check.derivedField,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at eq
          exact (congrArg Prod.snd (Except.ok.inj eq)).symm
        subst z
        obtain ⟨_,_,note,done⟩ := bindRun last
        cases done
        exact .inr ⟨miss,key,derived,note⟩

private theorem storedIndex {fs : List Check.Field} {fd : Check.Field}
    (found : fs.find? (·.name == f.text) = some fd) :
    ∃ i, fs.findIdx? (·.name == f.text) = some i ∧ (fs.map (·.ty))[i]? = some fd.ty := by
  have read : (fs.zipIdx.map Prod.fst).find? (·.name == f.text) = some fd := by simpa using found
  rw [List.find?_map] at read
  obtain ⟨⟨a,j⟩,hit,eq⟩ := Option.map_eq_some_iff.mp read
  dsimp only at eq
  subst a
  have indexed : fs[j]? = some fd := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
  refine ⟨j,?_,by simp [indexed]⟩
  rw [List.findIdx?_eq_fst_find?_zipIdx]
  exact Option.map_eq_some_iff.mpr ⟨(fd,j),hit,rfl⟩

theorem mappedFields (fs : List Check.Field) :
    fs.mapM (c.lay ·.ty) = (fs.map (·.ty)).mapM c.lay := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.mapM_cons,ih]

/-- A successful field call scans both the base expression and the
inline call in the caller's context at the same remaining budget. -/
def FieldCall (depth : Nat) (c : Cx) (k : Nat) (e : SExpr) (f : Ident) (key : String) : Prop :=
  Scanned depth (scanCx c) k (.value e) ∧
  ∃ a : BodyLimits.ScanCx, a.toCx = scanCx c ∧
    BodyLimits.Failure.visit depth a k (.value e) = .ok () ∧
    BodyLimits.Failure.inlineCall depth a k f.span key (some e) [] = .ok ()

private theorem fallthrough {p : Prop} [Decidable p] {α : Type} {x r : α} {err : BodyLimits.Problem}
    (ok : (if p then Except.error err else .ok x) = .ok r) : x = r := by
  split at ok
  · contradiction
  exact Except.ok.inj ok

private theorem fieldResolution
    (scan : Scanned (depth+1) (scanCx c) n (.value (.mk (.field e f) s))) :
    (∃ a : BodyLimits.ScanCx, a.toCx = scanCx c ∧ BodyLimits.Failure.resolutionClash a f.span = false) ∧
    (∀ {key}, c.wantAtRec c.unit s = none → c.resAtRec c.unit f.span = some (.fn key) →
      FieldCall depth c (n-1) e f key) ∧
    ∀ {id : Nat} {name : String} {fs : List Check.Field} {fd : Check.Field},
      c.tyAtRec c.unit e.sp = some (.def_ id) →
      c.st.types[id]? = some ⟨name,.struct fs⟩ →
      fs.find? (·.name == f.text) = some fd → c.resAtRec c.unit f.span = none := by
  obtain ⟨a,same,ok,close⟩ := openScan scan
  obtain ⟨_,_,rest⟩ := BodyLimits.splitRun ok
  obtain ⟨_,_,passed⟩ := BodyLimits.splitRun rest
  obtain ⟨r,dispatch,branch⟩ := BodyLimits.splitRun passed
  obtain ⟨q,read,ret⟩ := BodyLimits.splitRun dispatch
  change BodyLimits.resolution a f.span = .ok q at read
  rw [BodyLayout.PathVisit.resolutionRun] at read
  split at read
  · contradiction
  rename_i clean
  cases read
  refine ⟨⟨a,same,Bool.eq_false_iff.mpr clean⟩,?_,?_⟩
  · intro key plain hit
    have resolved : BodyLimits.resolved a f.span = some (.fn key) := by rw [same]; exact hit
    rw [resolved] at ret
    simp only [_root_.Surface.Expr.k,Option.isSome_some,↓reduceIte] at ret
    cases fallthrough ret
    have free : a.wantAtRec a.unit s = none := by rw [same]; exact plain
    simp only [_root_.Surface.Expr.sp,free,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,Nat.sub_zero] at branch
    obtain ⟨_,child,call⟩ := BodyLimits.splitRun branch
    exact ⟨close _ _ _ child,a,same,child,call⟩
  intro id name fs fd base decl hit
  have valid := List.find?_some hit
  have any : fs.any (·.name == f.text) = true :=
    List.any_eq_true.mpr ⟨_,List.mem_of_find?_eq_some hit,valid⟩
  have eq : BodyLimits.resolved a f.span = c.resAtRec c.unit f.span := by rw [same]; rfl
  rw [← eq]
  cases q : BodyLimits.resolved a f.span with
  | none => rfl
  | some r =>
    rw [q] at ret
    have ty : BodyLimits.typed a e.sp = some (.def_ id) := by rw [same]; exact base
    have row : a.st.types[id]? = some ⟨name,.struct fs⟩ := by rw [same]; exact decl
    simp only [_root_.Surface.Expr.k,ty,row,any] at ret
    cases ret

/-- The only field case delegated to function translation. The read
misses every stored field and the checker records that exact key. -/
def DerivedRun (d : Nat) (b : St) (e : SExpr) (f : Ident) (raw : V) (mid : St) : Prop :=
  ∃ v u id name fs key, (Check.exprAt d e none).run b = .ok (v,u) ∧
    v.ty = .def_ id ∧ u.types[id]? = some ⟨name,.struct fs⟩ ∧
    fs.find? (·.name == f.text) = none ∧
    (Check.derivedField id f.text).run u = .ok (some (key,raw.ty),u) ∧
    (Check.noteRes f.span (.fn key)).run u = .ok ((),mid)

theorem recordLayout {id : Nat} {name : String} {fs : List Check.Field}
    {σ : Ty} {x : SExpr}
    (here : Visit rs d b x w raw mid result after fuel Γ c τ)
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩)
    (layout : Front.lay c.st Front.layDepth (.def_ id) = some σ) :
    readsHandler c (.def_ id) = .ok () ∧ c.structFields (.def_ id) = .ok fs ∧
    Front.lay c.st Front.layDepth (.tuple (fs.map (·.ty))) = some σ := by
  have clear : c.st.opaqueTys = [] := by
    obtain ⟨_,_,hc⟩ := here.checked
    obtain ⟨history⟩ := BodyHistory.checkedHistory hc
    rw [here.finalState]
    exact BodyHistory.Pass.noOpaque history
  refine ⟨by rw [readsHandler,clear]; rfl,by rw [Cx.structFields,decl]; rfl,?_⟩
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay.eq_def] at layout ⊢
  simp only [clear,List.contains_nil,Bool.false_eq_true,↓reduceIte,decl] at layout
  exact layout

/-- Resolve the stored or derived branch before inspecting the
conversion. A stored field retains the exact receiver run, declaration
and scan budget for the translator's recursive call. -/
theorem Visit.fieldBranch (here : Visit rs (d+1) b (.mk (.field e f) s)
    w raw mid result after fuel Γ c τ) (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.field e f) s))) :
    DerivedRun d b e f raw mid ∨
    ∃ v id name, ∃ fs : List Check.Field, ∃ fd k,
      (Check.exprAt d e none).run b = .ok (v,mid) ∧ v.ty = .def_ id ∧
      c.tyAtRec c.unit e.sp = some (.def_ id) ∧
      c.st.types[id]? = some ⟨name,.struct fs⟩ ∧
      fs.find? (·.name == f.text) = some fd ∧ fd.ty = raw.ty ∧
      c.resAtRec c.unit f.span = none ∧ n - BodyLimits.Failure.charge c s = k+2 ∧
      Scanned (depth-1) (scanCx c) k (.value e) := by
  obtain ⟨v,u,id,name,fs,run,ty,row,stored|⟨miss,key,lookup,note⟩⟩ := fieldRun here.body
  case inr => exact .inl ⟨_,_,_,_,_,_,run,ty,row,miss,lookup,note⟩
  obtain ⟨fd,hit,eq,rfl⟩ := stored
  have read := here.operandRead selected trivial run (fun slot => slot.field)
  have base := read.trans (congrArg some ty)
  have regular : BodyLimits.Failure.immediate c e = false := by
    simp only [BodyLimits.Failure.immediate,BodyLimits.typed,base]
  have decl := ((here.tables selected).rows id (Array.getElem?_eq_some_iff.mp row).1).trans row
  cases depth with
  | zero => contradiction
  | succ depth =>
    have empty := (fieldResolution scan).2.2 base decl hit
    obtain ⟨k,cost,test⟩ := fieldBudget scan empty regular
    exact .inr ⟨v,id,name,fs,fd,k,run,ty,base,decl,hit,eq,empty,cost,test⟩

/-- The same declaration index projects a plain field and the
recursive call that has already marked this conversion. Only the
receiver translation observes the marker. -/
theorem Visit.projectStored {id name} {fs : List Check.Field} {fd σ k}
    {mark : Option (Nat × Nat × Nat)}
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (base : c.tyAtRec c.unit e.sp = some (.def_ id))
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩)
    (hit : fs.find? (·.name == f.text) = some fd) (eq : fd.ty = raw.ty)
    (layout : Front.lay c.st Front.layDepth (.def_ id) = some σ)
    (child : ∃ term, trAt (k+1) Φ Γ {c with met := mark} σ e = .ok term) :
    ∃ a, tr (k+2) Φ Γ {c with met := mark} (.mk (.field e f) s) = .ok ⟨τ,a⟩ := by
  obtain ⟨safe,fields,tuple⟩ := recordLayout here decl layout
  obtain ⟨j,index,item⟩ := storedIndex hit
  obtain ⟨ts,t,rfl,mapped,slot,field⟩ := BodyExpr.projectionLayout tuple item
  rw [eq,here.finalState,here.rawLayout] at field
  cases field
  obtain ⟨term,ok⟩ := child
  obtain ⟨a,proj⟩ := BodyExpr.fieldAt slot term
  have checked : c.checkTy e.sp = .ok (.def_ id) := by rw [Cx.checkTy,base]; rfl
  have rows := (mappedFields fs).trans mapped
  refine ⟨a,?_⟩
  rcases skip with plain | rfl
  · exact storedField plain checked safe fields rows index ok proj
  let cx := {c with met := some (c.unit,s.lo,s.hi)}
  change cx.checkTy e.sp = .ok (.def_ id) at checked
  change readsHandler cx (.def_ id) = .ok () at safe
  change cx.structFields (.def_ id) = .ok fs at fields
  change fs.mapM (cx.lay ·.ty) = .ok ts at rows
  change trAt (k+1) Φ Γ cx _ e = .ok term at ok
  change tr (k+2) Φ Γ cx _ = _
  rw [tr.eq_def]
  have marked : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx]
  simp only [marked,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind,checked,safe,
    fields,rows,index,ok,proj]
  split <;> rfl

/-- At a stored field, the successful scan rules out a stray resolution.
Project the first matching declaration from the actual operand layout. -/
theorem scannedField (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.field e f) s)))
    (plain : c.wantAtRec c.unit s = none)
    (derived : DerivedRun d b e f raw mid → BodyExpr.Ready n Φ Γ c (.mk (.field e f) s) τ)
    (child : n-2 < n → ∀ {i p m v σ}, d = i+2 →
      Visit rs i b e none p m v mid (fuel-2) Γ c σ →
      Scanned (depth-1) (scanCx c) (n-2) (.value e) →
      BodyExpr.Ready (n-2) Φ Γ c e σ) :
    BodyExpr.Ready n Φ Γ c (.mk (.field e f) s) τ := by
  rcases here.fieldBranch selected scan with call |
    ⟨v,id,name,fs,fd,k,run,ty,base,decl,hit,eq,empty,cost,test⟩
  · exact derived call
  simp only [BodyLimits.Failure.charge,plain,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,Nat.sub_zero] at cost
  subst n
  have read := base.trans (congrArg some ty.symm)
  have path : ValuePath rs Γ c d b e none (fuel-2) :=
    .field (f := f) (s := s) (w := w)
      (by rw [Nat.sub_add_cancel (by omega : 2 ≤ fuel)]; exact here.path) plain empty
  obtain ⟨i,p,m,σ,dep,sub⟩ := here.operand path run (by rw [Cx.checkTy,read]; rfl) test
  have layout : Front.lay c.st Front.layDepth (.def_ id) = some σ := by
    rw [here.finalState,← ty]; exact sub.layout
  exact BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
    (here.projectStored (mark := c.met) (.inl plain) base decl hit eq layout
      (child (by omega) dep sub test).2)

/-- A projection checks its receiver without an expected type. Keep
the checked value and exact output state together with the receiver
scan, including when the parent conversion has consumed a step. -/
structure ProjectionBase (c : Cx) (d : Nat) (b : St) (e : SExpr) (v : V) (mid : St)
    (depth k : Nat) (σ : Ty) : Prop where
  run : (Check.exprAt d e none).run b = .ok (v,mid)
  read : c.tyAtRec c.unit e.sp = some v.ty
  scan : Scanned depth (scanCx c) k (.value e)
  layout : Front.lay c.st Front.layDepth v.ty = some σ

theorem projectionBase {v : V}
    (run : (Check.exprAt d e none).run b = .ok (v,mid))
    (read : c.tyAtRec c.unit e.sp = some v.ty)
    (scan : Scanned depth (scanCx c) n (.value e)) :
    ∃ σ, ProjectionBase c d b e v mid depth n σ := by
  obtain ⟨a,same,job,_⟩ := contextOf (scanCx c)
  obtain ⟨σ,layout⟩ := BodyExpr.siteLayout (scannedValueSite same ((job _ _ _).mpr scan)) read
  exact ⟨σ,run,read,scan,layout⟩

/-- The operand of a converted component may itself have a
destination. Preserve the marker and its actual smaller scan. -/
theorem Visit.markedComponent {j pos dst}
    (here : Visit rs (d+1) b (.mk (.component e j pos) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) (n+1) (.value (.mk (.component e j pos) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (child : ∀ {v σ cs}, ProjectionBase c d b e v mid (depth-1) (n-2) σ →
      v.ty = .tuple cs → cs[j]? = some raw.ty →
      ∃ term, trAt (n-2+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} σ e = .ok term) :
    ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.component e j pos) s) =
      .ok ⟨τ,a⟩ := by
  obtain ⟨v,cs,k,run,ty,item,read,cost,test⟩ := here.componentBranch selected scan
  simp [BodyLimits.Failure.charge,hit] at cost
  subst n
  obtain ⟨σ,base⟩ := projectionBase run read test
  exact here.projectComponent (.inr rfl) (read.trans (congrArg some ty)) item
    (ty ▸ base.layout) (child base ty item)

/-- A converted stored field only needs the expected-layout
translation of the smaller receiver under this exact marker. -/
theorem Visit.markedField {dst}
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) (n+1) (.value (.mk (.field e f) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (child : ∀ {v σ id}, ProjectionBase c d b e v mid (depth-1) (n-2) σ → v.ty = .def_ id →
      ∃ term, trAt (n-2+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} σ e = .ok term) :
    DerivedRun d b e f raw mid ∨
      ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.field e f) s) = .ok ⟨τ,a⟩ := by
  rcases here.fieldBranch selected scan with call |
    ⟨v,id,name,fs,fd,k,run,ty,base,decl,found,eq,_,cost,test⟩
  · exact .inl call
  simp [BodyLimits.Failure.charge,hit] at cost
  subst n
  obtain ⟨σ,receiver⟩ := projectionBase run (base.trans (congrArg some ty.symm)) test
  exact .inr (here.projectStored (.inr rfl) base decl found eq (ty ▸ receiver.layout)
    (child receiver ty))

/-- The actual receiver slot in the checked scope supplies the
variable, even when the source receiver has no corresponding local. -/
theorem scannedSelf
    (here : Visit rs d b (.mk .selfValue s) w raw mid result after fuel Γ c τ)
    (scan : Scanned depth (scanCx c) n (.value (.mk .selfValue s)))
    (plain : c.wantAtRec c.unit s = none) :
    BodyExpr.Ready n Φ Γ c (.mk .selfValue s) τ := by
  have body := here.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom scan).2)
    obtain ⟨has,ty⟩ := BodyExpr.selfRun body
    obtain ⟨x,σ,name,layout,bound⟩ := here.frame.scope.receiver has
    rw [here.finalState,← ty,here.rawLayout] at layout
    cases layout
    exact BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
      ⟨_,BodyExpr.receiver plain name bound⟩

/-- A declared field of the checked receiver cannot enter the
function case. Its earlier declaration survives the receiver check. -/
theorem DerivedRun.notStoredSelf {id : Nat} {name : String} {fs : List Check.Field} {fd}
    (run : DerivedRun d b (.mk .selfValue s) f raw mid)
    (owner : b.body.selfTy = .def_ id)
    (row : b.types[id]? = some ⟨name,.struct fs⟩)
    (stored : fs.find? (·.name == f.text) = some fd) : False := by
  obtain ⟨val,y,other,_,decls,_,expr,ty,record,miss,_⟩ := run
  obtain ⟨j,r,m,_,trace⟩ := BodyExpr.traceExpr expr
  have check := trace.body
  cases j with
  | zero => rw [Check.exprBodyAt] at check; contradiction
  | succ j =>
    have same := (BodyExpr.selfRun check).2.trans owner
    have result : val = r := trace.resultEq
    rw [result,same] at ty
    cases ty
    have tables := ((BodyHistory.Pass.step d).exprAt _ _).tables expr
    rw [tables.rows _ (Array.getElem?_eq_some_iff.mp row).1,row] at record
    cases record
    rw [stored] at miss
    contradiction

open BodyHistory.Pass (ResFrame)
open BodyLayout.PathVisit (owner expectedOwner innerOwner resOwner)

/-- Carry the function key through the continuation of this visit and
through later visits. Use the field's name span for the resolution. -/
theorem DerivedRun.committed
    (derived : DerivedRun d b e f raw mid)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) :
    ∃ v u id name fs key, (Check.exprAt d e none).run b = .ok (v,u) ∧
      v.ty = .def_ id ∧ u.types[id]? = some ⟨name,.struct fs⟩ ∧
      fs.find? (·.name == f.text) = none ∧
      (Check.derivedField id f.text).run u = .ok (some (key,raw.ty),u) ∧
      (Check.noteRes f.span (.fn key)).run u = .ok ((),mid) ∧
      ResFrame.Wrote u c.st (if u.inMono || u.synthetic then some c.key else none)
        (c.unit,f.span.lo,f.span.hi) (.fn key) ∧
      ((u.inMono || u.synthetic) = false → ∀ site, c.st.monoRes.get? (c.key,site) = none) := by
  obtain ⟨v,u,id,name,fs,key,expr,ty,row,miss,lookup,note⟩ := derived
  refine ⟨_,_,_,_,_,_,expr,ty,row,miss,lookup,note,?_⟩
  have effect := ((BodyHistory.Pass.step d).exprAt _ _).run (b := true) expr
  have active := effect.record.trans here.frame.recording
  have unit := effect.cur.trans here.frame.unit
  have later := (here.during selected).resolutions
  obtain ⟨_,inner,meet⟩ := here.recorded
  have stable : owner after = owner u :=
    (expectedOwner meet).trans ((innerOwner here.body inner).trans (resOwner note))
  have same := Prod.mk.inj stable
  refine ⟨?_,fun off => here.noShadow selected trivial (same.2.trans off)⟩
  rw [← unit]
  split
  · rename_i mono
    have within := same.1.symm.trans ((here.survives selected trivial).1 (same.2.trans mono)).1
    exact (ResFrame.specialized note active mono within).later later
  · exact (ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later later

/-- The function key read from the field name is exactly the one
recorded by this visit, including when the write was ordinary. -/
def DerivedRead (c : Cx) (d : Nat) (b : St) (e : SExpr) (f : Ident) (raw : V) (mid : St) : Prop :=
  ∃ v u id name fs key, (Check.exprAt d e none).run b = .ok (v,u) ∧ v.ty = .def_ id ∧
    u.types[id]? = some ⟨name,.struct fs⟩ ∧ fs.find? (·.name == f.text) = none ∧
    (Check.derivedField id f.text).run u = .ok (some (key,raw.ty),u) ∧
    (Check.noteRes f.span (.fn key)).run u = .ok ((),mid) ∧
    c.resAtRec c.unit f.span = some (.fn key)

theorem DerivedRun.read
    (derived : DerivedRun d b e f raw mid)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.field e f) s))) :
    DerivedRead c d b e f raw mid := by
  obtain ⟨v,u,id,name,fs,key,expr,ty,row,miss,lookup,note,wrote,free⟩ := derived.committed here selected
  refine ⟨_,_,_,_,_,_,expr,ty,row,miss,lookup,note,?_⟩
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨a,same,clean⟩ := (fieldResolution scan).1
    have actual := BodyLayout.PathVisit.selected (c := a) (sp := f.span)
      (a := u) (r := .fn key) (by rw [same]; exact wrote)
      (by rw [same]; exact fun off => free off _) clean
    rw [same] at actual
    exact actual

theorem DerivedRead.present (read : DerivedRead c d b e f raw mid) :
    c.resAtRec c.unit f.span ≠ none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hit⟩ := read
  rw [hit]
  exact nofun

/-- At an unconverted function field, both scans have exactly one
less unit than the parent. The base must have room for its own value. -/
theorem fieldCallScan {key : String}
    (scan : Scanned depth (scanCx c) n (.value (.mk (.field e f) s)))
    (plain : c.wantAtRec c.unit s = none)
    (hit : c.resAtRec c.unit f.span = some (.fn key)) :
    1 < n ∧ FieldCall (depth-1) c (n-1) e f key := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    have passed := (fieldResolution scan).2.1 plain hit
    have room := (valueRoom passed.1).2
    exact ⟨by omega,passed⟩


/-- What the selected field visit provides to the method case. The
receiver layout and call scan have the same owner and checked key. -/
structure DerivedSite (c : Cx) (d : Nat) (b : St) (e : SExpr) (f : Ident)
    (raw : V) (mid : St) (depth k id : Nat) (key : String) (σ : Ty) : Prop where
  checked : ∃ v u name fs, (Check.exprAt d e none).run b = .ok (v,u) ∧
    v.ty = .def_ id ∧ u.types[id]? = some ⟨name,.struct fs⟩ ∧
    fs.find? (·.name == f.text) = none ∧
    (Check.derivedField id f.text).run u = .ok (some (key,raw.ty),u) ∧
    (Check.noteRes f.span (.fn key)).run u = .ok ((),mid) ∧
    c.st.types[id]? = some ⟨name,.struct fs⟩
  base : c.checkTy e.sp = .ok (.def_ id)
  layout : Front.lay c.st Front.layDepth (.def_ id) = some σ
  resolved : c.resAtRec c.unit f.span = some (.fn key)
  scan : FieldCall depth c k e f key

/-- The scanner uses the resolution slot. Translation reconstructs
the key from the declaration and passes the translated receiver. -/
def DerivedCall (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k id : Nat)
    (e : SExpr) (f : Ident) (key : String) (σ τ : Ty) : Prop :=
  c.derivedKey (.def_ id) f.text = some key ∧
  ∃ base : Tm Φ Γ σ, tr k Φ Γ c e = .ok ⟨σ,base⟩ ∧
    ∃ a, inlineFn k Φ Γ c key (some ⟨σ,base⟩) (some e) [] = .ok ⟨τ,a⟩

private theorem noStoredIndex {fs : List Check.Field}
    (miss : fs.find? (·.name == f.text) = none) :
    fs.findIdx? (·.name == f.text) = none := by
  have absent : (fs.zipIdx.map Prod.fst).find? (·.name == f.text) = none := by simpa using miss
  rw [List.find?_map] at absent
  rw [List.findIdx?_eq_fst_find?_zipIdx]
  cases h : fs.zipIdx.find? (fun x => x.1.name == f.text) with
  | none => rfl
  | some p =>
    change (fs.zipIdx.find? (fun x => x.1.name == f.text)).map Prod.fst = none at absent
    rw [h] at absent
    contradiction

theorem scannedDerived
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.field e f) s)))
    (plain : c.wantAtRec c.unit s = none)
    (run : DerivedRun d b e f raw mid)
    (call : ∀ {id key σ}, 1 < n →
      DerivedSite c d b e f raw mid (depth-1) (n-1) id key σ →
      DerivedCall Φ Γ c (n-1) id e f key σ τ) :
    BodyExpr.Ready n Φ Γ c (.mk (.field e f) s) τ := by
  obtain ⟨v,u,id,name,fs,key,expr,ty,row,miss,lookup,note,hit⟩ := run.read here selected scan
  obtain ⟨room,passed⟩ := fieldCallScan scan plain hit
  have base := here.operandRead selected trivial expr (fun slot => slot.field)
  have read : c.checkTy e.sp = .ok (.def_ id) := by rw [Cx.checkTy,base,ty]; rfl
  have tables := ((BodyHistory.Pass.Safe.noteRes _ _).tables note).trans (here.tables selected)
  have decl := (tables.rows id (Array.getElem?_eq_some_iff.mp row).1).trans row
  obtain ⟨a,same,child,_⟩ := passed.2
  obtain ⟨_,σ,layout⟩ := scannedSiteLayout same child read
  obtain ⟨safe,fields,tuple⟩ := recordLayout here decl layout
  obtain ⟨ts,rfl,mapped,_⟩ := BodyStmt.Guard.tupleLayout tuple
  obtain ⟨method,tm,translated,y,done⟩ := call (id := id) (key := key) room
    ⟨⟨_,_,_,_,expr,ty,row,miss,lookup,note,decl⟩,read,layout,hit,passed⟩
  refine BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction) ⟨y,?_⟩
  cases n with
  | zero => contradiction
  | succ n =>
    rw [tr,plain]
    simp only [Nat.succ_sub_one] at translated done
    simp only [Bind.bind,Except.bind,read,safe,fields,(mappedFields fs).trans mapped,
      noStoredIndex miss,method,translated,done]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
