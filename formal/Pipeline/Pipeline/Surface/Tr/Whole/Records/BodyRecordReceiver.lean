import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogChain
import Pipeline.Surface.Tr.Whole.Records.BodyRecordFieldScan

/-! F0019, #440. Read a checked local as a direct value or as the
receiver of a derived field. Keep the path span distinct from the
expression span and from the derived field name. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory.Pass (During ResFrame)
open BodyLayout.PathVisit (owner resOwner innerOwner expectedOwner)
open BodyLimits (Scanned)
open ValueScan (scanCx)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {depth d n fuel : Nat} {p : _root_.Surface.Path} {s : Span} {e : SExpr} {f : Ident}

def LocalPath (b : St) (p : _root_.Surface.Path) : Prop :=
  ∃ x t info, p.segments = [x] ∧
    (b.body.scopes.findSome? fun sc => sc.lookup x.text) = some (t,info)

/-- Both an ordinary path and a shorthand use the single-segment
lookup before any constructor probe. -/
theorem localPathRun {x : Ident} {t info} (seg : p.segments = [x])
    (hit : (b.body.scopes.findSome? fun sc => sc.lookup x.text) = some (t,info))
    (run : (Check.pathExprAt d p w).run b = .ok (raw,mid)) :
    raw.ty = t ∧ (Check.noteRes p.span (.local_ x.text)).run b = .ok ((),mid) := by
  cases d with
  | zero => rw [Check.pathExprAt] at run; contradiction
  | succ d =>
    rw [Check.pathExprAt.eq_def] at run
    simp only [seg,Check.lookup,StateT.run_bind,StateT.run_get,StateT.run_pure,
      pure_bind,hit] at run
    cases note : (Check.noteRes p.span (.local_ x.text)).run b with
    | error diag => rw [note] at run; contradiction
    | ok pair =>
      obtain ⟨_,z⟩ := pair
      rw [note] at run
      cases run
      exact ⟨rfl,rfl⟩

private theorem localRun (seen : LocalPath b p)
    (run : (Check.exprBodyAt d (.mk (.path p) s) w).run b = .ok (raw,mid)) :
    ∃ name info, (b.body.scopes.findSome? fun sc => sc.lookup name) = some (raw.ty,info) ∧
      (Check.noteRes p.span (.local_ name)).run b = .ok ((),mid) := by
  obtain ⟨x,t,info,seg,hit⟩ := seen
  cases d with
  | zero => rw [Check.exprBodyAt] at run; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at run
    dsimp only [Expr.k] at run
    obtain ⟨ty,note⟩ := localPathRun seg hit run
    exact ⟨_,_,by rw [ty]; exact hit,note⟩

private theorem pathResolution {kind : ExprKind} {pos : Span} {r : Check.Res}
    (form : BodyLayout.PathVisit.Form kind pos)
    (recorded : BodyLimits.Failure.resolutionClash c pos = false → c.resAtRec c.unit pos = some r)
    (scan : Scanned depth (scanCx c) n (.value (.mk kind s))) :
    1 < n - BodyLimits.Failure.charge c s ∧ c.resAtRec c.unit pos = some r := by
  obtain ⟨a,same,ok,_⟩ := openScan scan
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite ok
    rw [form.run (s := s) site room,BodyLayout.PathVisit.run,BodyLayout.PathVisit.resolutionRun] at ok
    obtain ⟨_,paid,rest⟩ := BodyLimits.splitRun ok
    obtain ⟨_,read,_⟩ := BodyLimits.splitRun rest
    split at read
    · contradiction
    rename_i clean
    have noClash := Bool.eq_false_iff.mpr clean
    rw [same] at noClash
    refine ⟨?_,recorded noClash⟩
    apply Nat.lt_of_not_ge
    intro short
    have empty : BodyLayout.valueBudget a n s = 0 := by
      unfold BodyLayout.valueBudget
      rw [show BodyLimits.Failure.charge a s = BodyLimits.Failure.charge c s by rw [same]; rfl]
      omega
    rw [empty] at paid
    contradiction

/-- Path values, named literals and shorthand fields can all write
a resolution. Only the enclosing checked visit owns its recording. -/
theorem Visit.writtenAt {kind : ExprKind} {pos : Span} {a u : St} {r : Check.Res}
    (here : Visit rs d b (.mk kind s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (enc : Enclosing kind)
    (pre : BodyHistory.Pass.Progress true b a)
    (note : (Check.noteRes pos r).run a = .ok ((),u))
    (later : During u c.st) (mode : owner after = owner a)
    (clean : BodyLimits.Failure.resolutionClash c pos = false) :
    c.resAtRec c.unit pos = some r := by
  have active := pre.record.trans here.frame.recording
  have unit := pre.cur.trans here.frame.unit
  have same := Prod.mk.inj mode
  have wrote : ResFrame.Wrote a c.st (if a.inMono || a.synthetic then some c.key else none)
      (c.unit,pos.lo,pos.hi) r := by
    rw [← unit]
    split
    · rename_i mono
      have within := same.1.symm.trans ((here.survives selected enc).1 (same.2.trans mono)).1
      exact (ResFrame.specialized note active mono within).later later.resolutions
    exact (ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later later.resolutions
  exact BodyLayout.PathVisit.selected (c := ⟨c,Thunk.mk fun _ => some b⟩) (sp := pos)
    (a := a) wrote (fun off => here.noShadow selected enc (same.2.trans off) _) clean

private theorem Visit.pathWrite {kind : ExprKind} {pos : Span} {a u : St} {r : Check.Res}
    (here : Visit rs d b (.mk kind s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (form : BodyLayout.PathVisit.Form kind pos)
    (scan : Scanned depth (scanCx c) n (.value (.mk kind s)))
    (pre : BodyHistory.Pass.Progress true b a)
    (note : (Check.noteRes pos r).run a = .ok ((),u))
    (later : During u c.st) (mode : owner after = owner a) :
    1 < n - BodyLimits.Failure.charge c s ∧ c.resAtRec c.unit pos = some r := by
  have enc : Enclosing kind := by cases form <;> trivial
  exact pathResolution form (here.writtenAt selected enc pre note later mode) scan

/-- Specialize to a path whose last checker action writes its resolution. -/
theorem Visit.finalPathWrite {kind : ExprKind} {pos : Span} {a : St} {r : Check.Res}
    (here : Visit rs d b (.mk kind s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (form : BodyLayout.PathVisit.Form kind pos)
    (scan : Scanned depth (scanCx c) n (.value (.mk kind s)))
    (pre : BodyHistory.Pass.Progress true b a)
    (note : (Check.noteRes pos r).run a = .ok ((),mid)) :
    1 < n - BodyLimits.Failure.charge c s ∧ c.resAtRec c.unit pos = some r := by
  obtain ⟨_,inner,meet⟩ := here.recorded
  exact here.pathWrite selected form scan pre note (here.during selected)
    ((expectedOwner meet).trans ((innerOwner here.body inner).trans (resOwner note)))

/-- For a constant, the checker can visit the definition after writing
the name resolution. The owner is restored before the enclosing visit. -/
theorem Visit.constantWrite {key : String} {u : St} {j : Nat} {pos : Span}
    (here : Visit rs d b (.mk (.path p) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.path p) s)))
    (note : (Check.noteRes p.span (.const key)).run b = .ok ((),u))
    (checked : (Check.constTyAt j key pos).run u = .ok (raw.ty,mid)) :
    1 < n ∧ c.resAtRec c.unit p.span = some (.const key) := by
  obtain ⟨_,inner,meet⟩ := here.recorded
  have mode := (expectedOwner meet).trans (innerOwner here.body inner)
  have later := ((BodyHistory.Pass.step j).constTyAt _ _).progress (b := true) checked
  obtain ⟨paid,hit⟩ := here.pathWrite selected .plain scan (.refl _) note
    (later.during.trans (here.during selected))
    (mode.trans ((BodyLayout.PathVisit.constOwner checked).trans (resOwner note)))
  exact ⟨by omega,hit⟩

/-- A selected path reads the resolution written during this check,
including any work before the write and the expected-value check after it. -/
theorem Visit.pathRead {kind : ExprKind} {pos : Span}
    (here : Visit rs d b (.mk kind s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (form : BodyLayout.PathVisit.Form kind pos)
    (scan : Scanned depth (scanCx c) n (.value (.mk kind s))) :
    1 < n ∧ ∃ a r u, BodyHistory.Pass.Progress true b a ∧ (∀ key, r ≠ Check.Res.fn key) ∧
      BodyLayout.PathVisit.Present c.st r ∧ (Check.noteRes pos r).run a = .ok ((),u) ∧
      BodyHistory.Pass.Progress true u after ∧ c.resAtRec c.unit pos = some r := by
  obtain ⟨a,r,u,pre,val,defined,note,post,mode⟩ := form.writes here.effective
  have later := post.during.trans (here.following selected)
  obtain ⟨room,hit⟩ := here.pathWrite selected form scan pre note later mode
  refine ⟨by omega,a,r,u,pre,val,?_,note,post,hit⟩
  unfold BodyLayout.PathVisit.Present
  rw [later.constants,((BodyHistory.Pass.Safe.noteRes _ _).progress (b := true) note).constants]
  exact defined

private theorem localResolution {name : String}
    (frame : BodyStmt.Frame b Γ c)
    (note : (Check.noteRes p.span (.local_ name)).run b = .ok ((),mid))
    (later : During mid c.st)
    (free : (b.inMono || b.synthetic) = false → ∀ site, c.st.monoRes.get? (c.key,site) = none)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.path p) s))) :
    1 < n - BodyLimits.Failure.charge c s ∧ c.resAtRec c.unit p.span = some (.local_ name) := by
  have wrote : ResFrame.Wrote b c.st (if b.inMono || b.synthetic then some c.key else none)
      (c.unit,p.span.lo,p.span.hi) (.local_ name) := by
    rw [← frame.unit]
    split
    · exact (ResFrame.specialized note frame.recording (by assumption) frame.owner).later later.resolutions
    exact (ResFrame.ordinary note frame.recording (Bool.eq_false_iff.mpr (by assumption))).later
      later.resolutions
  refine pathResolution .plain ?_ scan
  exact BodyLayout.PathVisit.selected (c := ⟨c,Thunk.mk fun _ => some b⟩) (sp := p.span)
    (a := b) wrote (fun off => free off _)

private theorem localValue (mark : Option (Nat × Nat × Nat))
    (frame : BodyStmt.Frame b Γ c) (seen : LocalPath b p)
    (body : (Check.exprBodyAt d (.mk (.path p) s) w).run b = .ok (raw,mid))
    (layout : Front.lay c.st Front.layDepth raw.ty = some τ)
    (later : During mid c.st)
    (ordinary : (owner mid).2 = false → ∀ site, c.st.monoRes.get? (c.key,site) = none)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.path p) s)))
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi)) :
    BodyExpr.Ready (n - BodyLimits.Failure.charge c s) Φ Γ {c with met := mark} (.mk (.path p) s) τ := by
  obtain ⟨name,info,visible,note⟩ := localRun seen body
  obtain ⟨room,res⟩ := localResolution frame note later
    (fun off => ordinary ((Prod.mk.inj (resOwner note)).2.trans off)) scan
  obtain ⟨x,σ,read,lay,bound⟩ := frame.scope.visible name _ info visible
  rw [layout] at lay
  cases lay
  obtain ⟨k,budget⟩ : ∃ k, n - BodyLimits.Failure.charge c s = k+2 :=
    ⟨n - BodyLimits.Failure.charge c s - 2,by omega⟩
  rw [budget]
  refine BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction) ⟨⟨.var x,.var bound⟩,?_⟩
  let cx := {c with met := mark}
  have path : tr (k+2) Φ Γ cx (.mk (.path p) s) = trPath (k+1) Φ Γ cx p.span s := by
    rw [tr]
    rcases skip with plain | marked
    · change cx.wantAtRec cx.unit s = none at plain
      rw [plain]
    have same : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx,marked]
    simp only [same,Bool.false_eq_true,↓reduceIte]
    split <;> rfl
  change cx.resAtRec cx.unit p.span = some (.local_ name) at res
  change tr (k+2) Φ Γ cx _ = _
  rw [path,trPath]
  simp only [Cx.res,res,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have varRead : Tm.var (Φ := Φ) (Γ := Γ) x = .ok ⟨τ,⟨.var x,.var bound⟩⟩ := by
    unfold Tm.var
    split
    · rename_i t hit
      cases bound.symm.trans hit
      rfl
    · rename_i hit
      rw [bound] at hit
      contradiction
  rcases read with found | ⟨miss,rfl,self⟩
  · change cx.locals.lookup name = some x at found
    rw [found]; exact varRead
  change cx.locals.lookup "self" = none at miss
  change cx.self = some x at self
  simp only [miss,Cx.receiverFor,beq_self_eq_true,↓reduceIte,self]
  exact varRead

private theorem Visit.midFree
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (off : (owner mid).2 = false) : ∀ site, c.st.monoRes.get? (c.key,site) = none := by
  obtain ⟨_,inner,meet⟩ := here.recorded
  have same := (expectedOwner meet).trans (innerOwner here.body inner)
  exact here.noShadow selected kind ((Prod.mk.inj same).2.trans off)

/-- A local scrutinee uses the name and type found by the checker,
including the receiver fallback for a path spelled self. -/
theorem scannedLocal {mark fee}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b (.mk (.path p) s) w raw mid result after fuel Γ c τ)
    (seen : LocalPath b p)
    (scan : Scanned depth (scanCx c) (n+fee) (.value (.mk (.path p) s)))
    (entry : ValueEntry c s mark fee) :
    BodyExpr.Ready n Φ Γ {c with met := mark} (.mk (.path p) s) τ := by
  have read := localValue (Φ := Φ) mark here.frame seen here.body
    (by rw [here.finalState,here.rawLayout]) (here.during selected)
    (here.midFree selected trivial) scan
  rw [entry.charge,Nat.add_sub_cancel] at read
  apply read
  cases entry with
  | plain miss => exact .inl miss
  | marked => exact .inr rfl

/-- Read an arm-local path at its checked input, after the pattern
scope has been installed. The suffix begins at the child expression's
actual exit, including its expected-type check. -/
theorem localArmReady {v : V} {mark fee}
    (frame : BodyStmt.Frame b Γ c) (seen : LocalPath b p)
    (run : (Check.exprAt d (.mk (.path p) s) w).run b = .ok (v,after))
    (target : Front.lay c.st Front.layDepth v.ty = some τ)
    (later : During after c.st)
    (ordinary : (owner after).2 = false → ∀ site, c.st.monoRes.get? (c.key,site) = none)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.path p) s)))
    (entry : ValueEntry c s mark fee) :
    BodyExpr.Ready (n-fee) Φ Γ {c with met := mark} (.mk (.path p) s) τ := by
  obtain ⟨i,r,m,_,trace⟩ := BodyExpr.traceExpr run
  have layout := trace.intrinsicLayout.trans target
  have post := (bodyInterval trace).trans later
  have free : (owner m).2 = false → ∀ site, c.st.monoRes.get? (c.key,site) = none := by
    intro off
    obtain ⟨_,inner,meet,_⟩ := trace.continuation
    have same := (expectedOwner meet).trans (innerOwner trace.body inner)
    exact ordinary ((Prod.mk.inj same).2.trans off)
  have read := localValue (Φ := Φ) mark frame seen trace.body layout post free scan
  cases entry with
  | plain miss => simpa [BodyLimits.Failure.charge,miss] using read (.inl miss)
  | marked hit => simpa [BodyLimits.Failure.charge,hit] using read (.inr rfl)

theorem localArmValue {v : V}
    (frame : BodyStmt.Frame b Γ c) (seen : LocalPath b p)
    (run : (Check.exprAt d (.mk (.path p) s) w).run b = .ok (v,after))
    (target : Front.lay c.st Front.layDepth v.ty = some τ)
    (later : During after c.st)
    (ordinary : (owner after).2 = false → ∀ site, c.st.monoRes.get? (c.key,site) = none)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.path p) s)))
    (plain : c.wantAtRec c.unit s = none) :
    ∃ term, trAt (n+1) Φ Γ c τ (.mk (.path p) s) = .ok term := by
  exact (localArmReady frame seen run target later ordinary scan (.plain plain)).2

/-- The marked projection's smaller local receiver reads the
resolution at its own path span, before the parent's recording. -/
theorem Visit.localBase {x v σ k mark parent}
    (here : Visit rs (d+1) b (.mk parent s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (edge : (∃ f, parent = .field (.mk (.path p) x) f) ∨
      ∃ j pos, parent = .component (.mk (.path p) x) j pos)
    (base : ProjectionBase c d b (.mk (.path p) x) v mid depth k σ)
    (seen : LocalPath b p) (skip : c.wantAtRec c.unit x = none ∨ mark = some (c.unit,x.lo,x.hi)) :
    BodyExpr.Ready (k - BodyLimits.Failure.charge c x) Φ Γ {c with met := mark} (.mk (.path p) x) σ := by
  obtain ⟨i,r,m,eq,trace⟩ := BodyExpr.traceExpr base.run
  have same : r = v := trace.resultEq.symm
  have later := (bodyInterval trace).trans (here.during selected)
  refine localValue mark here.frame seen trace.body (same.symm ▸ base.layout) later ?_ base.scan skip
  intro off
  obtain ⟨_,inner,meet,_⟩ := trace.continuation
  have mode := (expectedOwner meet).trans (innerOwner trace.body inner)
  have kind : Enclosing parent := by rcases edge with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> trivial
  exact here.midFree selected kind ((Prod.mk.inj mode).2.trans off)

/-- These receivers can be read directly from the parent frame. -/
inductive DirectReceiver (b : St) (c : Cx) : SExpr → Prop where
  | self {s : Span} (plain : c.wantAtRec c.unit s = none) : DirectReceiver b c (.mk .selfValue s)
  | path {p : _root_.Surface.Path} {s : Span} (seen : LocalPath b p) (plain : c.wantAtRec c.unit s = none) :
      DirectReceiver b c (.mk (.path p) s)

/-- A local or self operand is identified by the checker scope.
A destination at this address does not change the binding. -/
inductive DirectOperand (b : St) : SExpr → Prop where
  | self {s : Span} : DirectOperand b (.mk .selfValue s)
  | path {p : _root_.Surface.Path} {s : Span} (seen : LocalPath b p) :
      DirectOperand b (.mk (.path p) s)

theorem DirectOperand.receiver (direct : DirectOperand b e)
    (free : c.wantAtRec c.unit e.sp = none) : DirectReceiver b c e := by
  cases direct with
  | self => exact .self free
  | path seen => exact .path seen free

theorem DerivedSite.receiver {k j id : Nat} {key : String} {σ : Ty}
    {mark : Option (Nat × Nat × Nat)}
    (site : DerivedSite c d b e f raw mid j k id key σ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (direct : DirectReceiver b c e) :
    ∃ a, tr k Φ Γ {c with met := mark} e = .ok ⟨σ,a⟩ := by
  obtain ⟨v,u,_,_,run,ty,_,_,_,note,_⟩ := site.checked
  obtain ⟨i,r,m,eq,trace⟩ := BodyExpr.traceExpr run
  have rawTy : r = v := trace.resultEq.symm
  have layout : Front.lay c.st Front.layDepth r.ty = some σ := by
    rw [rawTy,ty]
    exact site.layout
  cases direct with
  | self plain =>
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨has,base⟩ := BodyExpr.selfRun body
      obtain ⟨x,t,read,lay,bound⟩ := here.frame.scope.receiver has
      rw [base] at layout
      cases layout.symm.trans lay
      obtain ⟨_,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom site.scan.1).2)
      exact ⟨_,BodyExpr.receiver (cx := {c with met := mark}) plain read bound⟩
  | path seen plain =>
    have later := (bodyInterval trace).trans
      (((BodyHistory.Pass.Safe.noteRes _ _).progress (b := true) note).during.trans
        (here.during selected))
    rename_i path pos
    have free : k - BodyLimits.Failure.charge c pos = k := by
      simp [BodyLimits.Failure.charge,plain]
    rw [← free]
    refine (localValue mark here.frame seen trace.body layout later ?_ site.scan.1 (.inl plain)).1
    intro off
    obtain ⟨_,inner,meet,_⟩ := trace.continuation
    have same := (resOwner note).trans ((expectedOwner meet).trans (innerOwner trace.body inner))
    exact here.midFree selected trivial ((Prod.mk.inj same).2.trans off)

/-- The retained getter row determines both the reconstructed key
and the function result recorded at this particular field visit. -/
theorem DerivedSite.dispatch {k j id : Nat} {key : String} {σ : Ty}
    (site : DerivedSite c d b e f raw mid j k id key σ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ) :
    c.derivedKey (.def_ id) f.text = some key ∧
      ∃ ps, c.st.callables.get? key = some (.fn ps raw.ty) := by
  obtain ⟨_,_,name,_,_,_,_,_,lookup,note,decl⟩ := site.checked
  obtain ⟨_,_,checked⟩ := here.checked
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  have later := ((BodyHistory.Pass.Safe.noteRes _ _).progress (b := true) note).during.trans
    (here.during selected)
  have mem := later.getters.keep (BodyHistory.Pass.derivedFieldRow lookup)
  constructor
  · have saved := mem
    rw [here.finalState] at saved
    obtain ⟨owner,hit,eq⟩ := BodyStmt.Log.registeredFields history _ _ _ _ saved
    have slot := (BodyHistory.Pass.registry history selected).names _ _ hit
    rw [← here.finalState,decl] at slot
    cases slot
    have any : (c.st.derived.any fun (i,n,_) => i == id && n == f.text) = true :=
      List.any_eq_true.mpr ⟨_,mem,by simp⟩
    simp [Cx.derivedKey,any,decl,eq]
  rw [here.finalState] at later ⊢
  exact later.derivedField history (BodyLimits.roots_distinctDeclarations selected) lookup

/-- Remaining obligations never request the translation of a direct
receiver. Inlining uses the very term returned by the receiver run. -/
structure PendingCall (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (b : St) (k : Nat)
    (e : SExpr) (key : String) (σ τ : Ty) : Prop where
  receiver : ¬ DirectOperand b e → ∃ base, tr k Φ Γ c e = .ok ⟨σ,base⟩
  invoke : ∀ base : Tm Φ Γ σ, tr k Φ Γ c e = .ok ⟨σ,base⟩ →
    ∃ a, inlineFn k Φ Γ c key (some ⟨σ,base⟩) (some e) [] = .ok ⟨τ,a⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
