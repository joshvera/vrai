import Pipeline.Surface.Tr.Whole.Records.BodyStmtCommitted
import Pipeline.Surface.Tr.Whole.Records.BodyCases
import Pipeline.Surface.Tr.Whole.Records.BodyStmtAction
import Pipeline.Surface.Tr.Whole.Records.BodyStmtNames
import Pipeline.Surface.Tr.Whole.Records.BodyStmtBindArgs
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardCheck
import Pipeline.Surface.Tr.Whole.Records.BodyStmtTuple
import Pipeline.Surface.Tr.Whole.Records.BodyStmtChoices

/-! F0019, #440. Supply the two statement inductions with children of
the actual checker calls. Each child gets the scan at its own fuel.
The statement proof owns the suffix, including after a bound action. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (RequestRoots RhsScan Scanned AtTypeScan PicksScan)
open BodySound (ValueCases ActionCases Children)

variable {st : St} {rs : RequestRoots st} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {step : Bool} {b z u m : St} {p : Pattern} {ann : Ann} {e tail : SExpr} {s : Span}
  {xs : List SStmt} {d j n : Nat} {w : Option Check.Ty} {v : V}

open BodyHistory

theorem rhsEffect (start : BeforeRhs (p := p) step d b ann e w z)
    (expr : (Check.exprAt d e w).run z = .ok (v,u)) : Pass.Effect true b u := by
  exact start.effect.trans (((Pass.step d).exprAt e w).run expr)

theorem Frame.afterCheck (frame : Frame b Γ c) (effect : Pass.Effect true b u)
    (owner : u.within = b.within) (scope : BodyEntry.Scope u Γ c) : Frame u Γ c :=
  ⟨effect.cur.trans frame.unit,owner.trans frame.owner,frame.active,
    effect.record.trans frame.recording,scope⟩

/-- A successful pattern changes only locals and temporary depth.
The caller provides the final state, even when no name was bound. -/
theorem patternPost {c' : Cx} {Δ : TyEnv}
    (finalState : c.st = st) (same : caller c' = caller c.deeper)
    (frame : Frame b Γ c) (effect : Pass.Effect true b m)
    (owner : m.within = b.within) (scope : BodyEntry.Scope m Δ c') : Post st m Δ c' := by
  have unit := congrArg Cx.unit same
  have key := congrArg Cx.key same
  have active := congrArg Cx.active same
  exact ⟨(congrArg Cx.st same).trans finalState,(effect.cur.trans frame.unit).trans unit.symm,
    (owner.trans frame.owner).trans (congrArg some key.symm),
    (active.trans frame.active).trans (congrArg List.singleton key.symm),
    effect.record.trans frame.recording,scope⟩

/-- A wildcard is a write to the source name "_". A path receiving an
action result also writes just its source name, even if it spells a slot.
Both plans read the result temporary after any live-preserving extension. -/
theorem Frame.singleBinding {bound : Bool} {name : String} {t raw : Check.Ty} {o σ}
    (frame : Frame u Γ c) (sep : Separate c) (spare : Spare c)
    (shape : (bound = false ∧ ∃ sp, p = .mk .wild sp ∧ name = "_") ∨
      ∃ q sp, p = .mk (.path q) sp ∧ name = Check.pathText q)
    (layout : Front.lay c.st Front.layDepth t = some σ) :
    ∃ r, PatternChild Φ c (j+1) p raw σ r bound ∧
      ∀ Δ, Preserves c Γ Δ → Ready r.lets (Δ.extend (c.temp "l") σ) ∧
        Frame (BodyBindings.push u ⟨.source name,t,o⟩)
          (letEnv r.lets (Δ.extend (c.temp "l") σ)) r.cx := by
  refine ⟨⟨trueO,true,[⟨c.name name,σ,fun _ => varAt (c.temp "l") σ⟩],c.deeper.bind name⟩,
    ⟨?_,rfl⟩,?_⟩
  · rcases shape with ⟨rfl,sp,rfl,rfl⟩ | ⟨q,sp,rfl,rfl⟩
    · rfl
    · cases bound <;> rfl
  · intro Δ ext
    exact ⟨⟨Guard.variableRead (by simp [TyEnv.extend]),True.intro⟩,
      ((frame.preserve ext).temp spare (.inl rfl)).installName sep (fun _ _ => rfl) rfl layout⟩

/-- Non-path action results introduce the step alias before checking
the pattern. No extra let is needed to read that slot in the suffix. -/
theorem Frame.aliasResult {t σ} {origin : BindingOrigin}
    (frame : Frame u Γ c) (sep : Separate c) (spare : Spare c)
    (layout : Front.lay c.st Front.layDepth t = some σ) :
    Frame (BodyBindings.push u ⟨origin,t,.none⟩) (Γ.extend (c.temp "l") σ)
      (c.deeper.bindVar origin.name (c.temp "l")) ∧
    Separate (c.deeper.bindVar origin.name (c.temp "l")) := by
  have tmp := frame.temp (σ := σ) spare (.inl rfl)
  refine ⟨⟨tmp.unit,tmp.owner,tmp.active,tmp.recording,?_⟩,sep.1,?_⟩
  · exact writeScope tmp.scope rfl layout (by simp [TyEnv.extend])
      (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  · intro y x hit
    rcases List.mem_cons.mp hit with eq | old
    · exact False.elim (c.temp_ne_name c _ x (congrArg Prod.snd eq).symm)
    · exact sep.2 y x old

theorem Frame.boundWildcard {t σ} (frame : Frame u Γ c) (sep : Separate c) (spare : Spare c)
    (layout : Front.lay c.st Front.layDepth t = some σ) :
    ∃ r, PatternChild Φ c (j+1) (.mk .wild s) t σ r true ∧
      ∀ Δ, Preserves c Γ Δ → Ready r.lets (Δ.extend (c.temp "l") σ) ∧
        Frame (BodyBindings.push (BodyBindings.push u ⟨.step,t,.none⟩) ⟨.source "_",t,.none⟩)
          (letEnv r.lets (Δ.extend (c.temp "l") σ)) r.cx := by
  refine ⟨⟨trueO,true,[⟨c.name "_",σ,fun _ => varAt (c.temp "l") σ⟩],
    (c.deeper.bindVar "(step)" (c.temp "l")).bind "_"⟩,⟨rfl,rfl⟩,?_⟩
  intro Δ ext
  obtain ⟨alias,sep'⟩ := (frame.preserve ext).aliasResult (origin := .step) sep spare layout
  exact ⟨⟨Guard.variableRead (by simp [TyEnv.extend]),True.intro⟩,
    alias.installName sep' (fun _ _ => rfl) rfl layout⟩

/-- Invert the actual checker run. Only tuples can require multiple
writes after the special case for a single identifier. -/
theorem complexBinding {t o} (off : u.structLets = false)
    (pat : (Check.letPatternAt d p t o).run u = .ok ((),m)) (complex : ¬ Simple p) :
    (∃ sp, p = .mk .wild sp ∧ m = BodyBindings.push u ⟨.source "_",t,.none⟩) ∨
      ∃ ps sp, p = .mk (.tuple ps) sp := by
  cases d with
  | zero => rw [Check.letPatternAt] at pat; contradiction
  | succ d =>
    obtain ⟨k,sp⟩ := p
    cases k <;> rw [Check.letPatternAt.eq_def] at pat <;> dsimp only at pat <;> try contradiction
    case named =>
      rw [StateT.run_bind,StateT.run_get,pure_bind] at pat
      simp only [off,Bool.false_eq_true,↓reduceIte] at pat
      contradiction
    case wild => cases pat; exact .inl ⟨sp,rfl,rfl⟩
    case tuple ps => exact .inr ⟨ps,sp,rfl⟩
    case path q =>
      split at pat <;> try contradiction
      rename_i one
      obtain ⟨xs,pos⟩ := q
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (eq_of_beq one : xs.length = 1)
      exact False.elim (complex ⟨x,pos,sp,rfl⟩)

/-- The RHS starts after the annotation and any negative action probe.
The checker run at this child supplies the input to tuple destructuring. -/
structure RhsChildren (rs : RequestRoots st) (Φ : FnTyEnv) : Prop where
  term : ∀ {step d b p ann e s xs tail j Γ c w z v u},
    StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs)
      tail (if step then j+2 else j+1) Γ c →
    BeforeRhs (p := p) step d b ann e w z →
    (Check.exprAt d e w).run z = .ok (v,u) → RhsScan (scanCx c) j e w →
    ∃ σ, Front.lay st Front.layDepth v.ty = some σ ∧ RhsTerm Φ Γ c j e σ w ∧
      BodyEntry.Scope u Γ c

theorem RhsChildren.translate (selected : BodyLimits.roots st = .ok rs)
    (ih : RhsChildren rs Φ)
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs)
      tail (if step then j+2 else j+1) Γ c)
    (start : BeforeRhs (p := p) step d b ann e w z)
    (expr : (Check.exprAt d e w).run z = .ok (v,u))
    (pat : (Check.letPatternAt d p v.ty v.plain).run u = .ok ((),m)) :
    ∃ σ, LetChild Φ Γ c (j+1) e w v.ty σ ∧
      (∀ x path pos, p = .mk (.path ⟨[x],path⟩) pos →
        Frame m (Γ.extend (c.name x.text) σ) (c.bind x.text)) ∧
      (¬ Simple p → ∀ raw, c.checkTy e.sp = .ok raw →
        ∃ r, PatternChild Φ c (j+1) p raw σ r ∧ Ready r.lets (Γ.extend (c.temp "l") σ) ∧
          Post st m (letEnv r.lets (Γ.extend (c.temp "l") σ)) r.cx) := by
  obtain ⟨_,scan,pattern⟩ := (letLookups selected).ordinary selected here start
  obtain ⟨σ,layout,term,scope⟩ := ih.term here start expr scan
  have frame := here.frame.afterCheck (rhsEffect start expr) ((exprOwner expr).trans start.owner) scope
  rw [← here.finalState] at layout
  refine ⟨σ,⟨layout,j,rfl,term⟩,?_,?_⟩
  · rintro x path pos rfl
    exact frame.afterName here.path.separate pat layout
  · intro complex raw read
    obtain ⟨t,found,seen⟩ := pattern complex
    have same := Except.ok.inj (found.symm.trans read)
    subst t
    have compat := here.rawCompatible selected start expr found
    have lay := (BodyExpr.compatibleLayout compat).trans layout
    rcases complexBinding ((rhsEffect start expr).structLets.trans (here.plain selected)) pat complex with ⟨sp,rfl,rfl⟩ | tuple
    · obtain ⟨r,ok,resume⟩ := frame.singleBinding (Φ := Φ) (j := j) (raw := raw)
        (o := .none) (p := .mk .wild sp) (bound := false) (name := "_")
        here.path.separate here.path.spare (.inl ⟨rfl,sp,rfl,rfl⟩) layout
      obtain ⟨ready,post⟩ := resume Γ (fun _ _ => rfl)
      exact ⟨r,ok,ready,(congrArg Cx.st (bindingCaller ok.matched)).trans here.finalState,post⟩
    · obtain ⟨ps,sp,rfl⟩ := tuple
      obtain ⟨r,ok,resume⟩ := TupleLet.binding (Φ := Φ) (bound := false) frame
        here.path.separate here.path.spare here.path.tupleTargets pat compat lay seen
      obtain ⟨ready,post⟩ := resume Γ (fun _ _ => rfl)
      exact ⟨r,ok,ready,(congrArg Cx.st (bindingCaller ok.matched)).trans here.finalState,post⟩

/-- The wrapper's read is needed only for the particular predicate
being translated. Its empty suffix belongs to the expression induction. -/
def ResultRead (rs : RequestRoots st) (d : Nat) (want : Option Check.Ty)
    (tail : SExpr) (v : V) (z : St) (τ : Ty) : Prop :=
  ∀ {b p ann e s xs n Γ c},
    ValueReached rs d want b (.let_ p ann e s :: xs) tail v z n Γ c τ →
    ¬ Simple p → ∃ raw, c.tyAtRec c.unit tail.sp = some raw ∧
      Front.lay st Front.layDepth raw = Front.lay st Front.layDepth v.ty

def ResultStorage (rs : RequestRoots st) (d : Nat) (want : Option Check.Ty)
    (tail : SExpr) (v : V) (z : St) (τ : Ty) : Prop :=
  ∀ {b p ann e s xs n Γ c},
    ValueReached rs d want b (.let_ p ann e s :: xs) tail v z n Γ c τ →
    ¬ Simple p → TypeWrite.Survives c z tail.sp

theorem resultStorage {want τ} (selected : BodyLimits.roots st = .ok rs) :
    ResultStorage rs d want tail v z τ := by
  intro b p ann e s xs n Γ c here _
  have run := here.run
  rw [here.expected] at run
  exact here.site.survives selected (.returned run)

/-- Follow the actual bindings to the final expression. This includes
the pattern writes on the way to its input state. -/
theorem tailRecording {want}
    (record : b.record = true) (run : (values d want xs tail).run b = .ok (v,z)) :
    ∃ a : St, a.record = true ∧ (Check.exprAt d tail want).run a = .ok (v,z) := by
  induction xs generalizing b with
  | nil => exact ⟨b,record,run⟩
  | cons stmt xs ih =>
    obtain ⟨a,head,rest⟩ := valuesCons run
    exact ih ((bindingEffect head).record.trans record) rest

theorem ResultStorage.read {want τ} (keep : ResultStorage rs d want tail v z τ) :
    ResultRead rs d want tail v z τ := by
  intro b p ann e s xs n Γ c here complex
  obtain ⟨a,active,expr⟩ := tailRecording here.site.frame.recording here.run
  obtain ⟨t,found,ty,_⟩ := TypeWrite.agreement expr active (keep here complex)
  exact ⟨t,found,BodyExpr.compatibleLayout ty⟩

structure ValueChildren (rs : RequestRoots st) (Φ : FnTyEnv) : Prop where
  term : ∀ {d want b e v z n Γ c τ},
    ValueReached rs d want b [] e v z n Γ c τ →
    (Check.exprAt d e want).run b = .ok (v,z) → Scanned 1000 (scanCx c) n (.value e) →
    ∃ t, tr n Φ Γ c e = .ok ⟨τ,t⟩

theorem valueBindings {want τ} (selected : BodyLimits.roots st = .ok rs)
    (rhs : RhsChildren rs Φ) :
    BodySound.ValueBindings rs d want tail v z Φ τ where
  reads _ _ _ _ _ _ _ _ _ _ _ _ here source :=
    (letLookups selected).valueReads selected here source (ResultStorage.read (resultStorage selected) here)
  rhsIH := by
    rintro b m p ann e s rest n Δ c w t here source
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.zero_lt_of_lt here.site.budget))
    obtain ⟨a,v,u,start,expr,rfl,pat⟩ := source.checked
    obtain ⟨σ,child,name,pattern⟩ :=
      rhs.translate (d := d) (j := j) selected here.site start expr pat
    refine ⟨σ,child,name,?_⟩
    intro complex raw read
    obtain ⟨i,eq,room⟩ := here.site.letRoom selected complex
    obtain ⟨r,matched,ready,post⟩ := pattern complex raw read
    exact ⟨i,r,eq,room,matched,ready,post⟩

theorem valueCases {want τ} (selected : BodyLimits.roots st = .ok rs)
    (rhs : RhsChildren rs Φ) (value : ValueChildren rs Φ) :
    ValueCases rs d want tail v z Φ τ where
  toValueBindings := valueBindings selected rhs
  tailIH _ _ _ _ here run := value.term here run (here.site.scannedTail selected)

theorem Frame.afterStep {key} (frame : Frame z Γ c)
    (edge : (Check.addStep key).run z = .ok ((),u)) : Frame u Γ c := by
  simp only [Check.addStep,Check.addRef,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    frame.owner] at edge
  cases edge
  exact ⟨frame.unit,rfl,frame.active,frame.recording,⟨frame.scope.receiver,frame.scope.visible⟩⟩

structure ActionLetChildren (rs : RequestRoots st) (alg : Alg Φ F) : Prop where
  invoke : ∀ {d b p ann e s xs tail j Γ c w call z recv args},
    StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail (j+2) Γ c →
    ¬ Draw p e → Probe d b ann e w (some call) z →
    calledAction c e = some (call.key,recv,args) →
    InlineScan c 999 j call recv args →
    ∀ {σ f home pts}, Front.lay st Front.layDepth call.state = some σ →
    c.st.fnDefs.get? call.key = some (f,home) → call.params.mapM c.lay = .ok pts →
    BodyEntry.Scope z Γ c ∧ InlineTerms Γ c j alg σ call recv args f home pts
  draw : ∀ {d b ann s xs tail n Γ c w z v u t} {x one : Ident} {path pat pos fn arg sp},
    StmtReached rs true (d+1) b (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
      (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none arg]) sp) s :: xs) tail n Γ c →
    one.text = "one_of" → (ann.mapM (Check.tyAt d)).run b = .ok (w,z) →
    (Check.exprAt d arg (w.map Check.Ty.set)).run z = .ok (v,u) → v.ty = .set t →
    ∃ σ, Front.lay st Front.layDepth t = some σ ∧ BodyEntry.Scope u Γ c ∧
      ((¬ ∃ keys vals, Maps arg keys vals) → Scanned 1000 (scanCx c) n (.value arg) →
        ∃ t, tr n Φ Γ c arg = .ok ⟨.set σ,t⟩) ∧
      (∀ keys vals, Maps arg keys vals → PicksScan (scanCx c) n keys vals →
        Picks.Terms Φ Γ c n keys vals σ)

/-- The recursive call child needs only the argument and body translations.
The caller's environment is restored by the action probe itself. -/
def Invocations (rs : RequestRoots st) (alg : Alg Φ F) : Prop :=
  ∀ {d b p ann e s xs tail j Γ c w call z recv args},
    StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail (j+2) Γ c →
    ¬ Draw p e → Probe d b ann e w (some call) z →
    calledAction c e = some (call.key,recv,args) →
    InlineScan c 999 j call recv args →
    ∀ {σ f home pts}, Front.lay st Front.layDepth call.state = some σ →
    c.st.fnDefs.get? call.key = some (f,home) → call.params.mapM c.lay = .ok pts →
    InlineTerms Γ c j alg σ call recv args f home pts

theorem invocations (selected : BodyLimits.roots st = .ok rs)
    (children : Invoke.Cases rs alg) : Invocations rs alg := by
  intro d b p ann e s xs tail j Γ c w call z recv args here plain probe called seen σ f home pts
    layout item mapped
  obtain ⟨_,_,sig,_⟩ := here.positive selected plain probe
  obtain ⟨_,read,run⟩ := probe
  have source := Invoke.Source.bound here plain read run called
  have count := (seen.arity selected here.checked here.finalState run called item sig).2
  have frame := here.frame.restore (annotationPreserves read)
  obtain ⟨_,_,_,input⟩ := Invoke.inputs frame here.path.receiverFresh run called seen item sig count
  exact Invoke.inline input (children source input layout) mapped

private theorem sameOperands {l r k t : SExpr} (a : Maps e l r) (b : Maps e k t) :
    l = k ∧ r = t := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,eq⟩ := b
  cases eq
  exact ⟨rfl,rfl⟩

theorem actionLetChildren (selected : BodyLimits.roots st = .ok rs)
    (calls : Invocations rs alg) (expr : Picks.Expressions rs Φ) (observe : Picks.KeyObservations rs Φ) :
    ActionLetChildren rs alg where
  invoke := by
    intro d b p ann e s xs tail j Γ c w call z recv args here plain probe found seen σ f home pts
      layout defn params
    refine ⟨?_,calls here plain probe found seen layout defn params⟩
    obtain ⟨a,read,run⟩ := probe
    exact ((here.frame.restore (annotationPreserves read)).restore (BodyExpr.probePreserves run)).scope
  draw := by
    intro d b ann s xs tail n Γ c w z v u t x one path pat pos fn arg sp here name read run set
    have source := Picks.DrawRun.checked here name read run set
    obtain ⟨frame,σ,layout,inputs⟩ := Picks.checkedDraw selected here name read run set
    refine ⟨σ,layout,frame.scope,?_⟩
    rcases inputs with ⟨plain,operand⟩ | ⟨keys,vals,i,p,m,q,a,κ,υ,shape,seen,rfl,rfl,left,right⟩
    · exact ⟨fun _ _ => (expr (.plain source plain) operand).1,
        fun k r pair _ => False.elim (plain ⟨k,r,pair⟩)⟩
    · refine ⟨fun plain => False.elim (plain ⟨keys,vals,shape⟩),?_⟩
      intro k r pair _
      obtain ⟨rfl,rfl⟩ := sameOperands pair shape
      exact Picks.terms expr observe source pair seen left right

theorem actionLet (selected : BodyLimits.roots st = .ok rs)
    (rhs : RhsChildren rs Φ) (ih : ActionLetChildren rs alg)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m)) :
    StepChild st d b m Γ c alg ann xs p e n := by
  refine here.letCases (P := StepChild st d b m Γ c alg ann xs) selected head ?_ ?_ ?_
  · rintro j w t rfl room plain source
    obtain ⟨a,v,u,probe,expr,rfl,pat⟩ := source
    have start : BeforeRhs (p := p) true d b ann e w a := ⟨plain,probe⟩
    obtain ⟨σ,child,name,pattern⟩ := rhs.translate (j := j) selected here start expr pat
    exact .value plain ⟨a,v,u,probe,expr,rfl,pat⟩ room child name pattern
  · rintro j w call z rfl room plain source
    obtain ⟨key,regular,sig,recv,args,f,home,called,item⟩ := here.positive selected plain source
    obtain ⟨_,seen,_⟩ := (here.path.scanned selected here.scan).bound
      (here.notChoice selected plain) key sig
    have layouts := here.boundLayouts selected plain source
    obtain ⟨σ,lay⟩ := layouts call.state (.head _)
    have scan := here.boundScan selected plain source called
    obtain ⟨arity,count⟩ := here.boundArity selected plain source called item
    obtain ⟨pts,mapped,len⟩ := parameterLayouts (c := c) (ps := call.params)
      (fun t h => by rw [here.finalState]; exact layouts t (.tail _ h))
    obtain ⟨scope,terms⟩ := ih.invoke here plain source called scan lay item mapped
    have invoke := inlineTerms item sig regular scan arity count (by rw [here.finalState]; exact lay)
      mapped len terms
    have frame := here.frame.afterCheck (probeEffect source) (probeOwner source) scope
    obtain ⟨a,u,ws,read,edge,writes,rfl⟩ := here.boundWrites selected head plain source
    have after := frame.afterStep edge
    have plan : ∃ r, PatternChild Φ c (j+1) p call.state σ r true ∧
        ∀ Δ, Preserves c Γ Δ → Ready r.lets (Δ.extend (c.temp "l") σ) ∧
          (ws.foldl BodyBindings.push u).within = b.within ∧
          BodyEntry.Scope (ws.foldl BodyBindings.push u) (letEnv r.lets (Δ.extend (c.temp "l") σ)) r.cx := by
      have before := (probeEffect source).structLets.trans (here.plain selected)
      obtain ⟨_,check,found⟩ := source
      rw [read] at check
      cases check
      cases writes with
      | destruct probe _ miss _ _ =>
        rw [found] at probe
        cases probe
        have run := destructRun (here.path.scanned selected here.scan) head plain miss read found edge
        have complex : ¬ Simple p := by
          rintro ⟨x,pos,sp,eq⟩
          exact miss _ _ eq
        have off := ((Pass.Safe.addStep _).run (b := true) edge).structLets.trans before
        rcases complexBinding (u := BodyBindings.push u ⟨.step,call.state,.none⟩) off run complex with ⟨sp,eq,post⟩ | tuple
        · subst p
          rw [post]
          rw [← here.finalState] at lay
          obtain ⟨r,ok,resume⟩ := after.boundWildcard (Φ := Φ) (j := j) (s := sp)
            here.path.separate here.path.spare lay
          refine ⟨r,ok,?_⟩
          intro Δ ext
          obtain ⟨ready,done⟩ := resume Δ ext
          exact ⟨ready,after.owner.trans here.frame.owner.symm,done.scope⟩
        · obtain ⟨ps,sp,rfl⟩ := tuple
          rw [← here.finalState] at lay
          obtain ⟨r,ok,resume⟩ := TupleLet.binding (Φ := Φ) (bound := true) after
            here.path.separate here.path.spare here.path.tupleTargets run
            (TupleLet.reflexive call.state) lay seen
          refine ⟨r,ok,?_⟩
          intro Δ ext
          obtain ⟨ready,post⟩ := resume Δ ext
          have key := congrArg Cx.key (bindingCaller ok.matched)
          change r.cx.key = c.key at key
          exact ⟨ready,(post.owner.trans (congrArg some key)).trans here.frame.owner.symm,post.scope⟩
      | @action other a' _ q pos probe _ eq =>
        rw [found] at probe
        cases probe
        subst p
        rw [← here.finalState] at lay
        obtain ⟨r,ok,resume⟩ := after.singleBinding (Φ := Φ) (j := j) (raw := call.state)
          (o := u.plainReturns.getD call.key .none) (p := .mk (.path q) pos)
          (bound := true) (name := Check.pathText q) here.path.separate here.path.spare
          (.inr ⟨q,pos,rfl,rfl⟩) lay
        refine ⟨r,ok,?_⟩
        intro Δ ext
        obtain ⟨ready,post⟩ := resume Δ ext
        exact ⟨ready,after.owner.trans here.frame.owner.symm,post.scope⟩
    obtain ⟨r,pat,resume⟩ := plan
    refine .bound plain source room ?_ pat ?_ ?_
    · rw [Cx.lay,here.finalState,lay]; rfl
    · intro recv' args' hit
      rw [called] at hit
      cases hit
      exact invoke
    · intro Δ ext
      obtain ⟨ready,owner',scope'⟩ := resume Δ ext
      exact ⟨ready,patternPost here.finalState (bindingCaller pat.matched) here.frame
        (((Pass.step (d+1)).stepStmtAt _).run head) owner' scope'⟩
  · rintro j x one path pat pos fn arg sp w z v u t rfl _ name rfl rfl read expr set write
    obtain ⟨σ,lay,scope,term,maps⟩ := ih.draw here name read expr set
    have frame := here.frame.afterCheck ((annotationEffect read).trans
      (((Pass.step d).exprAt _ _).run expr)) ((exprOwner expr).trans (annotationOwner read)) scope
    have key : Check.pathText ⟨[one],pos⟩ = "one_of" := by simp [Check.pathText,name]
    have seen := (here.path.scanned selected here.scan).draw key
    refine .draw name ⟨w,z,v,u,read,expr,set,write⟩ lay ?_ ?_ ?_
    · intro other
      rcases seen with ⟨_,scan⟩ | ⟨k,r,eq,_⟩
      · exact term other scan
      · exact False.elim (other ⟨k,r,eq⟩)
    · intro keys vals pair
      rcases seen with ⟨other,_⟩ | ⟨k,r,eq,scan⟩
      · exact False.elim (other ⟨keys,vals,pair⟩)
      · refine Picks.mapsChild here.path.pickFresh (maps keys vals pair ?_)
        obtain ⟨_,_,_,_,_,_,rfl⟩ := pair
        obtain ⟨_,_,_,_,_,_,h⟩ := eq
        cases h
        exact scan
    · intro Δ ext
      exact frame.afterChoice here.path.separate ext write (by rw [here.finalState]; exact lay)

def GuardTypeAt (rs : RequestRoots st) : Prop :=
  ∀ {d b p e s xs tail n Γ c v u raw},
    StmtReached rs true (d+1) b (.requireLet p e s :: xs) tail n Γ c →
    (Check.exprAt d e none).run b = .ok (v,u) → c.checkTy e.sp = .ok raw → raw = v.ty

def GuardStorage (rs : RequestRoots st) : Prop :=
  ∀ {d b p e s xs tail n Γ c v u},
    StmtReached rs true (d+1) b (.requireLet p e s :: xs) tail n Γ c →
    (Check.exprAt d e none).run b = .ok (v,u) → TypeWrite.Survives c u e.sp

theorem guardStorage (selected : BodyLimits.roots st = .ok rs) : GuardStorage rs := by
  intro d b p e s xs tail n Γ c v u here expr
  exact here.survives selected (.matching expr)

theorem GuardStorage.read (keep : GuardStorage rs) : GuardTypeAt rs := by
  intro d b p e s xs tail n Γ c v u raw here expr found
  exact (TypeWrite.read expr here.frame.recording (keep here expr) found).2 rfl

/-- The scanner starts well below the checker. A suffix spends target
fuel while the checker loop keeps its depth. -/
theorem StmtPath.guardDepth (path : StmtPath rs tail step d b xs n Γ c) : n+1 < d := by
  induction path with
  | root => cases step <;> decide
  | suffix _ _ _ ih => omega

def ConstructorsAt (rs : RequestRoots st) : Prop :=
  ∀ {d b p e s xs tail n Γ c v u pat a},
    StmtReached rs true (d+1) b (.requireLet p e s :: xs) tail n Γ c →
    (Check.exprAt d e none).run b = .ok (v,u) →
    (Check.patternAt d p v.ty none).run u = .ok (pat,a) →
    Guard.Lookups (scanCx c) d u p v.ty

theorem constructorReads (selected : BodyLimits.roots st = .ok rs) : ConstructorsAt rs := by
  intro d b p e s xs tail n Γ c v u pat a here expr checked
  obtain ⟨unit,clear,facts⟩ := constructorFacts selected here expr checked
  obtain ⟨_,raw,hit,scan⟩ := here.matchRead selected
  rw [GuardStorage.read (guardStorage selected) here expr hit] at scan
  exact facts.lookups unit clear (Nat.lt_of_succ_lt_succ here.path.guardDepth) scan

/-- Two expression sites, constructor lookups and the children of
the checked action tail. In a matching guard the scrutinee has no
expected type, so the lookup law uses its exact type. -/
structure ActionChildren (rs : RequestRoots st) (alg : Alg Φ F) (out : Out Φ F) : Prop where
  guard : ∀ {d b e s xs tail n Γ c v m},
    StmtReached rs true (d+1) b (.require e s :: xs) tail n Γ c →
    (Check.exprAt d e (some .bool)).run b = .ok (v,m) → v.ty = .bool →
    AtTypeScan 1000 (scanCx c) n e →
    BodyEntry.Scope m Γ c ∧ ∃ t, trAt n Φ Γ c .bool e = .ok t
  scrutinee : ∀ {d b p e s xs tail n Γ c v u},
    StmtReached rs true (d+1) b (.requireLet p e s :: xs) tail n Γ c →
    (Check.exprAt d e none).run b = .ok (v,u) → Scanned 1000 (scanCx c) n (.value e) →
    ∃ σ t, Front.lay st Front.layDepth v.ty = some σ ∧ tr n Φ Γ c e = .ok ⟨σ,t⟩ ∧
      BodyEntry.Scope u Γ c
  tail : ∀ {d state b e z n Γ c σ},
    ActionReached rs (d+1) state b [] e z n Γ c alg out →
    Front.lay st Front.layDepth state = some σ → TailChildren Γ c alg out state σ d n b z e

theorem actionLets {state} (selected : BodyLimits.roots st = .ok rs)
    (rhs : RhsChildren rs Φ)
    (binding : ActionLetChildren rs alg) : BodySound.ActionLets rs d state tail z alg out where
  reads _ _ _ _ _ _ _ _ _ _ here _ := (letLookups selected).stepReads selected here.site
  letIH _ _ _ _ _ _ _ _ _ _ here head := actionLet selected rhs binding here.site head

theorem actionCases {state} (selected : BodyLimits.roots st = .ok rs)
    (rhs : RhsChildren rs Φ)
    (binding : ActionLetChildren rs alg) (ih : ActionChildren rs alg out) :
    ActionCases rs d state tail z alg out where
  tailIH _ _ _ _ here _ := here.translateTail selected (fun _ layout => ih.tail here layout)
  toActionLets := actionLets selected rhs binding
  guardIH := by
    intro b m e s rest n Δ c w here expr
    have ty := guardBoolean expr
    have scan := (here.site.path.scanned selected here.site.scan).guard
    obtain ⟨scope,term⟩ := ih.guard here.site expr ty scan
    exact ⟨ty,here.site.frame.afterCheck (((Pass.step d).exprAt _ _).run expr) (exprOwner expr) scope,term⟩
  matchRead := by
    intro b p e s rest n Δ c w u here expr
    obtain ⟨_,raw,read,_⟩ := here.site.matchRead selected
    rw [← GuardStorage.read (guardStorage selected) here.site expr read]
    exact read
  matchIH := by
    intro b m p e s rest n Δ c here head
    cases actionHead (here.site.plain selected) head with
    | matching expr pat miss =>
      obtain ⟨scan,raw,read,seen⟩ := here.site.matchRead selected
      rw [GuardStorage.read (guardStorage selected) here.site expr read] at seen
      obtain ⟨σ,t,lay,term,scope⟩ := ih.scrutinee here.site expr scan
      have owner := exprOwner expr
      have frame := here.site.frame.afterCheck (((Pass.step d).exprAt _ _).run expr) owner scope
      have layout := lay
      rw [← here.site.finalState] at layout
      obtain ⟨r,run,test,ready,owner',scope'⟩ := Guard.matching (Φ := Φ) (a := scanCx c)
        frame here.site.path.separate here.site.path.spare rfl rfl
        (constructorReads selected here.site expr pat) pat miss layout seen
      exact ⟨_,_,σ,t,r,expr,lay,term,run,test,ready,patternPost here.site.finalState
        ((patternCaller Φ n).1 _ _ _ _ _ _ run) here.site.frame
        (((Pass.step (d+1)).stepStmtAt _).run head) (owner'.trans owner) scope'⟩

/-- The request-level statement obligations, conditional only on
the mutual children at actual checker occurrences. -/
theorem children {S : Ty} (selected : BodyLimits.roots st = .ok rs)
    (rhs : RhsChildren rs .empty) (value : ValueChildren rs .empty)
    (binding : ActionLetChildren rs (Alg.act .empty S))
    (action : ActionChildren rs (Alg.act .empty S) (Out.top S)) : Children rs S :=
  ⟨fun _ _ _ => valueCases selected rhs value,
    fun _ _ => actionCases selected rhs binding action⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
