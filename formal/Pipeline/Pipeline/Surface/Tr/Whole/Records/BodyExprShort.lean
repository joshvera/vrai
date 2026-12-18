import Pipeline.Surface.Tr.Whole.Records.BodyExprResolution
import Pipeline.Surface.Tr.Whole.Records.BodyRecordShortSlot

/-! F0019, #440. Shorthand fields are checked in source order, then
read in declaration order. Only the enclosing literal is an expression
visit, and that visit can end at the inner check. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V Res)
open BodyHistory.Pass (Progress step ResFrame)
open BodyLayout.PathVisit (owner exprOwner resOwner inactiveOwner constOwner)
open BodyRecords (RowChecks FieldRoute)
open Families.Records (Entries)

variable {st b mid z a m u v : St} {rs : BodyLimits.RequestRoots st}
  {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty} {w : Option Check.Ty}
  {raw result : V} {d n k depth id : Nat} {s : Span} {p : _root_.Surface.Path}
  {args : List _root_.Surface.TypeExpr} {gs : Entries} {base : Option SExpr} {fs : List Check.Field}

/-- The body endpoint suffices for nested writes, independently of
whether the enclosing visit goes on to apply expectedV. -/
theorem BodyUse.nameWrite {e : SExpr} {pos : Span} {r : Res}
    (here : BodyUse rs d b e w raw mid result z n Φ Γ c τ)
    (pre : Progress true b u) (note : (Check.noteRes pos r).run u = .ok ((),v))
    (post : Progress true v mid) (mode : owner mid = owner u)
    (clean : BodyLimits.Failure.resolutionClash c pos = false) :
    c.resAtRec c.unit pos = some r := by
  have body := here.finish.body
  have later := here.path.afterExit here.selected body
  rw [← here.finalState] at later
  have same := Prod.mk.inj mode
  have own := ((Lexical.step d).exprBodyAt _ _).run body
  have key := same.1.symm.trans (own.2.trans here.owner)
  have active := pre.record.trans here.recording
  have unit := pre.cur.trans here.unit
  refine BodyLayout.PathVisit.selected (c := ⟨c,Thunk.mk fun _ => some b⟩)
    (sp := pos) (a := u) ?_ (fun off =>
      here.path.anchored.noShadow here.path here.selected body (same.2.trans off) _) clean
  rw [← unit]
  have rest := post.resolutions.trans later.resolutions
  split
  · exact (ResFrame.specialized note active (by assumption) key).later rest
  · exact (ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later rest

/-- Constant paths write their resolution before the possibly lazy
declaration check. Carry the write through that lookup using its
actual mode and the clash check at the name span. -/
theorem BodyUse.constantRead {pos : Span} {key : String}
    (here : BodyUse rs d b (.mk (.path p) s) w raw mid result z n Φ Γ c τ)
    (scan : ScanTrace rs c)
    (note : (Check.noteRes p.span (.const key)).run b = .ok ((),a))
    (lookup : (Check.constTyAt depth key pos).run a = .ok (raw.ty,mid)) :
    c.resAtRec c.unit p.span = some (.const key) :=
  here.nameWrite (.refl _) note (((step depth).constTyAt _ _).progress lookup)
    ((constOwner lookup).trans (resOwner note)) (scan.pathClean .simple here.path)

open BodyLayout.PathVisit (Edge Issue home)

/-- The only recursive call made by a resolved constant. The scanner
keeps the caller key and pushes the constant, while the translator
also drops lexical bindings and the receiver. -/
def ConstantDestination (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (s : Span)
    (key : String) (τ : Ty) (k : Nat) (mark : Option (Nat × Nat × Nat)) : Prop :=
  ∀ {q : BodyLimits.ScanCx} {j item x t}, q.toCx = c →
    c.consts.contains key = false → c.st.consts.get? key = some item →
    item.value = some x → c.tyAtRec c.unit s = some t →
    Front.lay c.st Front.layDepth t = some τ →
    BodyLimits.Failure.destination j (home q key item) k t x = .ok () →
    ∃ term, trDest k Φ Γ (BodyStmt.Picks.constantCx {c with met := mark} key item.valueUnit)
      t τ x = .ok term

/-- A path inside an assignment keeps the scanner's source context
but translates with cleared bindings. A suppressed conversion can
leave the translator more fuel than the scan allocated to the child. -/
theorem constantAtVisit {j key mark locals self fuel} {q : BodyLimits.ScanCx}
    (scan : BodyLimits.Failure.visit j q n (.value (.mk (.path p) s)) = .ok ())
    (paid : n - BodyLimits.Failure.charge q s = k+2)
    (hit : q.resAtRec q.unit p.span = some (.const key))
    (read : RecordedLayout q s τ)
    (child : ∀ {i item x t}, q.consts.contains key = false → q.st.consts.get? key = some item →
      item.value = some x → q.tyAtRec q.unit s = some t →
      Front.lay q.st Front.layDepth t = some τ →
      BodyLimits.Failure.destination i (home q key item) k t x = .ok () →
      ∃ term, trDest fuel Φ Γ (BodyStmt.Picks.constantCx {q.toCx with met := mark} key item.valueUnit)
        t τ x = .ok term) :
    ∃ term, trPath (fuel+1) Φ Γ {q.toCx with met := mark, locals, self} p.span s = .ok ⟨τ,term⟩ := by
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    have found : BodyLimits.resolved q p.span = some (.const key) := hit
    have free : q.consts.contains key = false :=
      Bool.eq_false_iff.mpr fun h => (Issue.cycle found h).rejects .plain scan
    cases defn : q.st.consts.get? key with
    | none => exact ((Issue.absent found defn).rejects .plain scan).elim
    | some item =>
      cases body : item.value with
      | none => exact ((Issue.unassigned found defn body).rejects .plain scan).elim
      | some x =>
        obtain ⟨t,slot,layout⟩ := Option.bind_eq_some_iff.mp read
        have ty : BodyLimits.typed q s = some t := slot
        have pass := (Edge.constant found defn body ty).passes .plain scan
        change BodyLimits.Failure.destination j (home q key item)
          (n - BodyLimits.Failure.charge q s - 1 - 1) t x = .ok () at pass
        have budget : n - BodyLimits.Failure.charge q s - 1 - 1 = k := by rw [paid]; omega
        rw [budget] at pass
        obtain ⟨tm,dest⟩ := child free defn body slot layout pass
        let a := {q.toCx with met := mark, locals, self}
        have res : a.res p.span = .ok (.const key) := by
          change q.toCx.res p.span = _
          rw [Cx.res,hit]; rfl
        have check : a.checkTy s = .ok t := by
          change q.toCx.checkTy s = _
          rw [Cx.checkTy,slot]; rfl
        have final : a.tyAt s = .ok τ := collectionRead read
        refine ⟨tm,?_⟩
        rw [trPath,res]
        unfold a at check final
        unfold BodyStmt.Picks.constantCx at dest
        simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,defn,body,free,
          Bool.false_eq_true,↓reduceIte,final,check,dest]
        <;> rfl

/-- Both marked and ordinary reads spend one step on the expression
and one on the path after paying the outer conversion charge. -/
theorem constantAtPath {j key mark}
    (scan : BodyLimits.Scanned j c n (.value (.mk (.path p) s)))
    (paid : n - BodyLimits.Failure.charge c s = k+2)
    (hit : c.resAtRec c.unit p.span = some (.const key))
    (read : RecordedLayout c s τ)
    (child : ConstantDestination Φ Γ c s key τ k mark) :
    ∃ term, trPath (k+1) Φ Γ {c with met := mark} p.span s = .ok ⟨τ,term⟩ := by
  obtain ⟨q,eq,ok,_⟩ := BodyRecords.openScan scan
  subst c
  exact constantAtVisit (mark := mark) (locals := q.locals) (self := q.self)
    ok paid hit read (fun free defn body slot layout pass => child rfl free defn body slot layout pass)

/-- Only the suffix following the shorthand and the optional spread
or constructor tag must preserve its owner. -/
theorem rowSuffix {rest : Entries}
    (later : RowChecks d fs v rest m)
    (route : FieldRoute d b p args gs w id base fs a m mid) :
    Progress true v mid ∧ owner mid = owner v := by
  have unchanged : owner m = owner v := by
    clear route
    induction later with
    | nil => rfl
    | cons _ checked _ ih =>
      cases checked with
      | explicit run => exact ih.trans (exprOwner run)
      | shorthand run _ =>
        exact ih.trans (inactiveOwner fun {focus} _ h =>
          (((BodyHistory.Slots.step d).pathExprAt (k := focus) _ _ trivial) h run).1)
  cases route with
  | record _ _ finish =>
    cases finish with
    | whole => exact ⟨later.progress,unchanged⟩
    | update run =>
      exact ⟨later.progress.trans (((step d).exprAt _ _).progress run),
        (exprOwner run).trans unchanged⟩
  | named _ _ _ _ note =>
    exact ⟨later.progress.trans ((BodyHistory.Pass.Safe.noteRes _ _).progress note),
      (resOwner note).trans unchanged⟩

/-- Follow a field-name write past a possible constant lookup, all
later field checks, and the final action of the chosen route. -/
theorem BodyUse.shortWrite {pre rest : Entries} {x : Ident} {start stop : St} {r : Res}
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result z n Φ Γ c τ)
    (scan : BodyRecords.RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (position : gs = pre ++ (x,none)::rest)
    (earlier : RowChecks d fs a pre u) (later : RowChecks d fs v rest m)
    (before : Progress true u start)
    (note : (Check.noteRes x.span r).run start = .ok ((),stop))
    (post : Progress true stop v) (mode : owner v = owner start) :
    c.resAtRec c.unit x.span = some r := by
  have mem : (x,none) ∈ gs := by rw [position]; simp
  obtain ⟨suffix,same⟩ := rowSuffix later route
  exact here.nameWrite (route.before.1.trans (earlier.progress.trans before)) note
    (post.trans suffix) (same.trans mode) (scan.shortResolution mem).1

/-- Global names point into the prefix already allocated on entry.
Later specializations cannot supply a missing constructor there. -/
theorem BodyUse.entryRegistry {e : SExpr}
    (here : BodyUse rs d b e w raw mid result z n Φ Γ c τ) :
    BodyStmt.Guard.Registry b := by
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  have ready := (here.path.facts here.selected).toGlobalCtors
  intro key idx j hit
  rw [ready.globals] at hit
  obtain ⟨cs,item,row,slot⟩ := BodyStmt.Guard.registered h here.selected key idx j hit
  have same := (ready.listed idx (.inr ⟨key,_,j,hit,by simp⟩)).2
  refine ⟨cs,item,?_,slot⟩
  simpa only [BodyStmt.Guard.variants,getElem!_def,same] using row

/-- Classify the source at the checked field position. No receiver
exception is needed here. The declaration-order reader uses the
visible local first and handles the receiver in the same branch. -/
theorem BodyUse.shortSources
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result z n Φ Γ c τ)
    (scan : BodyRecords.RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m)
    (free : BodyRecords.ReflectsLocals b c) :
    BodyRecords.ShortSources b c fs gs := by
  intro f x σ first found layout
  have test := List.find?_some found
  have name : x.text = f.name := eq_of_beq test
  have mem := List.mem_of_find?_eq_some found
  have allowed := (scan.shortResolution mem).2
  obtain ⟨pre,rest,pos⟩ := List.mem_iff_append.mp mem
  rw [pos] at rows
  obtain ⟨u,g,v,earlier,decl,checked,later⟩ := rows.atField
  rw [name,first] at decl
  cases decl
  have body := (earlier.scope (BodyRecords.fieldScopes d pre)).1.trans route.before.2.1
  cases checked with
  | @shorthand val _ path accepted =>
    cases visible : BodyBindings.visible b f.name with
    | some pair =>
      obtain ⟨t,info⟩ := pair
      have read : BodyBindings.visible u x.text = some (t,info) := by
        rw [name,BodyBindings.visible,body]; exact visible
      obtain ⟨ty,note⟩ := BodyRecords.localPathRun (x := x) rfl read path
      have hit := here.shortWrite scan route pos earlier later (.refl _) note (.refl _) (resOwner note)
      rw [name] at hit
      rw [ty] at accepted
      exact .inl ⟨_,_,visible,accepted,hit⟩
    | none =>
      have registry := BodyRecords.registryLater here.entryRegistry
        ((route.before.1.tables rfl).trans earlier.tables)
      cases d with
      | zero => rw [Check.pathExprAt] at path; contradiction
      | succ d =>
        rcases BodyRecords.pathAlternatives registry path with localHit | other | ctor
        · obtain ⟨_,_,_,seg,seen⟩ := localHit
          cases List.cons.inj seg |>.1
          rw [body,name] at seen
          exact nomatch visible.symm.trans seen
        · rcases other with ⟨_,_,_,note,run⟩ | ⟨_,_,_,note⟩
          · have hit := here.shortWrite scan route pos earlier later (.refl _) note
              (((step d).constTyAt _ _).progress run) ((constOwner run).trans (resOwner note))
            simp [hit] at allowed
          have hit := here.shortWrite scan route pos earlier later (.refl _) note (.refl _) (resOwner note)
          simp [hit] at allowed
        obtain ⟨_,_,_,_,before,row,index,note⟩ := ctor
        have hit := here.shortWrite scan route pos earlier later before note (.refl _) (resOwner note)
        have tail := (BodyHistory.Pass.Safe.noteRes _ _).progress (b := true) note
        have final := here.path.afterExit here.selected here.finish.body
        have clear := here.path.noOpaque
        rw [← here.finalState] at final clear
        have tables := (tail.trans (rowSuffix later route).1).tables rfl
        have lay : Front.lay c.st Front.layDepth val.ty = some σ := by
          rw [compatibleLayout accepted]
          rw [Cx.lay] at layout
          split at layout <;> cases layout
          assumption
        obtain ⟨pts,types⟩ := BodyRecords.nullarySlot clear (tables.trans final.toTables) row index lay
        exact .inr ⟨_,_,pts,free _ visible,hit,types⟩

/-- Use the records lane's declaration-order reader in either target
scope. The source checker positions are identical for both scopes. -/
theorem BodyUse.orderedFields {Δ : TyEnv} {cx : Cx} {ts : List Ty}
    {term : Option (Tm Φ Δ (Front.tupTy ts))}
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result z n Φ Γ c τ)
    (scan : BodyRecords.RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m)
    (free : BodyRecords.ReflectsLocals b c)
    (scope : (cx = c ∧ Δ = Γ) ∨
      (∃ x, base = some x ∧ cx = c.deeper ∧ Δ = Γ.extend (c.temp "base") τ))
    (mapped : fs.mapM (c.lay ·.ty) = .ok ts) (names : (fs.map (·.name)).Nodup)
    (spread : term.isSome = base.isSome)
    (children : BodyRecords.FieldValues d depth k Φ Δ cx a m fs gs) :
    ∃ xs, trFields (k+1) Φ Δ cx fs ts gs term = .ok xs ∧ xs.map (·.ty) = ts := by
  have shorts : BodyRecords.ShortSources b c fs gs := here.shortSources scan route rows free
  have finish : ∃ last, BodyRecords.RowFinish d id fs gs m base last := by
    cases route with
    | record _ _ done => exact ⟨_,done⟩
    | named _ _ _ complete _ => exact ⟨_,.whole complete⟩
  obtain ⟨_,done⟩ := finish
  rcases scope with ⟨rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩
  · exact scan.orderedRow mapped here.scope rows done spread children names shorts
  have deeper : BodyRecords.RecordScan depth k c.deeper fs gs base := scan
  exact deeper.orderedRow mapped (here.toFrame.temporary here.path.baseSpace).scope
    rows done spread children names (fun first found lay => (shorts first found lay).deeper)

open BodyRecords (ReflectsLocals)

/-- Follow the actual statement prefix, including a require-let
scrutinee. Any action move that could introduce a target-only name
would be a local conflict at this prefix. -/
theorem statementLocals {g model act tail ss}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ())
    (path : BodyStmt.StmtPath rs tail act d b ss n Γ c) :
    b.structLets = false ∧ ReflectsLocals b c := by
  induction path with
  | root entry _ =>
    refine ⟨?_,.root hc selected entry⟩
    obtain ⟨_,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,_,visit,_,_,_,_,_,_,enter⟩ := BodyRecords.committedVisit hc selected entry hit
    cases enter
    exact BodyStmt.plainAt visit
  | @suffix d b z stmt rest j cost Γ c Δ next parent head move ih =>
    refine ⟨(BodyStmt.headEffect head).structLets.trans ih.1,?_⟩
    cases act with
    | false => exact ih.2.valueMove ih.1 head move
    | true =>
      change (Check.stepStmtAt d stmt).run b = .ok ((),z) at head
      cases d with
      | zero => rw [Check.stepStmtAt] at head; contradiction
      | succ d =>
        intro name absent
        apply Classical.byContradiction
        intro hit
        apply BodyRecords.noLocalConflict hc selected passed (name := name)
        refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,parent,head,move,ih.2 name,absent,hit,?_⟩
        cases stmt with
        | requireLet => trivial
        | require =>
          cases move
          obtain ⟨_,run⟩ := BodyStmt.guardRun head
          exact hit (ih.2.restore (exprPreserves run).1 name absent)
        | let_ =>
          obtain ⟨old,same | alias⟩ := BodyRecords.actionLetLocal ih.1 head move absent
          · exact (hit (same.trans (ih.2 name old))).elim
          exact alias

theorem Boundary.locals {g model e} (root : Boundary rs c d b e w)
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    b.structLets = false ∧ ReflectsLocals b c := by
  cases root with
  | predicate path | binding path | matching path => exact statementLocals hc selected passed path
  | action site =>
    cases site with
    | guard path => exact statementLocals hc selected passed path
    | returned path _ probe =>
      obtain ⟨plain,prev⟩ := statementLocals hc selected passed path
      exact ⟨(((step d).actionCallAt _).progress (b := true) probe).structLets.trans plain,
        prev.restore (probePreserves probe).1⟩

/-- A later initializer sees the preceding targets. Its own name
is added only after its annotation and RHS have been checked. -/
theorem NameVisit.locals {tail ss cx e t}
    (pos : NameVisit d tail w c b ss n cx u e t k)
    (plain : b.structLets = false) (prev : ReflectsLocals b c) :
    u.structLets = false ∧ ReflectsLocals u cx := by
  induction pos with
  | tailValue => exact ⟨plain,prev⟩
  | rhs _ read =>
    exact ⟨(BodyBindings.annotationPass read).structLets.trans plain,prev.annotation read⟩
  | @later c b n x q p ann e s ss m cx a y hint k head _ ih =>
    apply ih ((BodyStmt.headEffect (step := false) (d := d)
      (stmt := .let_ (.mk (.path ⟨[x],q⟩) p) ann e s) (b := b) (u := m) head).structLets.trans plain)
    obtain ⟨_,_,⟨_,_,_,read,rhs,_,pat⟩⟩ := BodyStmt.rhsRun head
    have start := (prev.annotation read).restore (exprPreserves rhs).1
    have mode := (((step d).exprAt _ _).run (b := true) rhs).structLets.trans
      ((BodyBindings.annotationPass read).structLets.trans plain)
    intro name absent
    rw [BodyBindings.patternVisible mode pat] at absent
    cases d with
    | zero => rw [Check.letPatternAt] at pat; contradiction
    | succ =>
      by_cases same : name = x.text
      · simp [BodyBindings.writes,BindingOrigin.name,Check.pathText,same] at absent
      simp [BodyBindings.writes,BindingOrigin.name,Check.pathText,Ne.symm same] at absent
      simp only [Cx.bind,Cx.bindVar,List.lookup_cons,beq_eq_false_iff_ne.mpr same]
      exact start _ absent

/-- Record a first disagreement at an arm, with its original
checker row and the target scope chosen for the same expression. -/
def ArmLocalConflict (rs : BodyLimits.RequestRoots st) : Prop :=
  ∃ c i b w n x arms s y a v z t σ original e u m hint cx k,
    ValuePath rs c (i+3) b (.mk (.match_ x arms) s) w (n+1) ∧
    (Check.exprAt i x none).run b = .ok (y,a) ∧ ArmSchedule i arms y.ty s a w v z ∧
    c.checkTy x.sp = .ok t ∧ Front.lay c.st Front.layDepth t = some σ ∧
    RowAt i arms y.ty v.ty a w original e u m hint ∧
    ArmContext c t σ arms original e (k+1) cx ∧
    ValuePath rs cx i m e hint k ∧ ReflectsLocals b c ∧ ¬ ReflectsLocals m cx

private theorem entryLocals (prev : ReflectsLocals b c) (enter : Check.enter.run b = .ok ((),a)) :
    ReflectsLocals a c := by
  cases enter
  exact prev

private theorem restoreLocals (prev : ReflectsLocals b c) (eq : lexicalState a = lexicalState b) :
    ReflectsLocals a c := prev.restore (Prod.mk.inj eq).1

private theorem namedLocals {tail ss cx e t}
    (pos : NameVisit d tail w c b ss n cx u e t k) (prev : ReflectsLocals b c)
    (plain : u.structLets = false) : ReflectsLocals u cx :=
  (pos.locals (pos.progress.structLets.symm.trans plain) prev).2

/-- All expression edges except pattern binding preserve absence
directly. A failure must include a transition at a checked arm. -/
theorem VisitPath.localsOrArm {actual e} (path : VisitPath rs c actual d b e w n)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ReflectsLocals b c ∨ ArmLocalConflict rs := by
  by_cases noConflict : ArmLocalConflict rs
  · exact .inr noConflict
  left
  have plain : ∀ {cx actual i u y t k}, VisitPath rs cx actual i u y t k → u.structLets = false :=
    fun p => congrArg (fun bits => bits.2.2) (p.facts selected).modes
  induction path with
  | root hc entry pos => exact ((pos.boundary hc entry).locals hc selected passed).2
  | predicate site | guard site | guardLet site =>
    obtain ⟨_,_,hc⟩ := site.checked
    exact (statementLocals hc selected passed site.path).2
  | returned site _ probe =>
    obtain ⟨_,_,hc⟩ := site.checked
    exact (statementLocals hc selected passed site.path).2.restore (probePreserves probe).1
  | seqFilter _ _ enter ih => exact entryLocals ih enter
  | seqValue _ _ enter guard _ _ _ ih =>
    have start := entryLocals ih enter
    cases guard with
    | absent => exact start
    | present checked => exact start.restore (exprPreserves checked).1
  | ifGuard _ _ start _ ih => exact ih.restore start.preserves.1
  | ifElseTail _ _ _ first pos ih => exact ih.restore (pos.preserves first).1
  | ifThen parent direct depth first enter pos ih =>
    exact namedLocals pos (entryLocals (ih.restore first.preserves.1) enter)
      (plain (.ifThen parent direct depth first enter pos))
  | blockChild parent direct enter pos ih =>
    exact namedLocals pos (entryLocals ih enter) (plain (.blockChild parent direct enter pos))
  | item _ _ pos ih => exact restoreLocals ih pos.lexicalEq
  | argument _ _ pos _ _ _ ih => exact restoreLocals ih pos.lexicalEq
  | heldField _ _ _ _ _ ih | guarded _ _ _ _ _ _ ih => exact ih
  | indexKey _ _ run _ _ _ ih => exact ih.restore (exprPreserves run).1
  | endpoint _ _ child ih =>
    rcases child with ⟨_,rfl⟩ | ⟨_,_,run⟩
    · exact ih
    · exact ih.restore (exprPreserves run).1
  | operand _ _ _ _ pos ih | compared _ _ _ _ pos ih
  | subset _ _ _ pos _ _ ih | typedOrder _ _ _ _ _ _ pos ih => exact restoreLocals ih pos.lexicalEq
  | probe _ _ order ih => exact restoreLocals ih order.lexicalStates.1
  | container _ _ order _ _ ih => exact restoreLocals ih order.lexicalStates.2
  | memberBound _ _ order pos ih =>
    have start := restoreLocals ih order.lexicalStates.2
    rcases pos with ⟨_,rfl⟩ | ⟨_,_,run⟩
    · exact start
    · exact start.restore (exprPreserves run).1
  | typedRight _ _ _ _ prev ih =>
    rcases prev with ⟨_,run⟩ | tree
    · exact ih.restore (exprPreserves run).1
    · exact restoreLocals ih tree.lexicalEq
  | typedSibling _ _ _ prev ih =>
    cases prev with
    | head _ _ _ run => exact ih.restore (exprPreserves run).1
    | later _ tree => exact restoreLocals ih tree.lexicalEq
  | arithRight _ _ _ _ tree ih | logicRight _ _ _ _ tree ih => exact restoreLocals ih tree.lexicalEq
  | arm parent direct child schedule recorded input row scope scan run layout visit ih =>
    apply Classical.byContradiction
    intro bad
    exact noConflict ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      parent,child,schedule,recorded,input,row,scope,
      .arm parent direct child schedule recorded input row scope scan run layout visit,ih,bad⟩
  | _ => assumption

/-- No arm check can erase a name that was visible after the
scrutinee. The pattern writes only into the new head scope. -/
theorem RowAt.absentBefore {arms input target pat e hint name}
    (row : RowAt d arms input target b w pat e a u hint)
    (absent : BodyBindings.visible u name = none) :
    BodyBindings.visible b name = none := by
  obtain ⟨_,_,_,start,_,_,before,_,entered⟩ := row.start
  obtain ⟨_,run⟩ := row.pattern
  cases entered
  obtain ⟨added,changed,_⟩ := BodyRecords.patternBindings run (sc := [])
    (rest := start.body.scopes) rfl
  unfold BodyBindings.visible at absent ⊢
  rw [changed] at absent
  simp only [List.findSome?_cons,List.append_nil] at absent
  rw [← before.restore.1]
  cases h : added.lookup name <;> rw [h] at absent
  · exact absent
  · contradiction

/-- A flat target can disagree only at a name in the selected
constructor's binding list, regardless of duplicate spellings. -/
theorem flatLocalLoss {arms input target pat e hint} {binds : List (Nat × String)}
    (row : RowAt d arms input target b w pat e a u hint)
    (prev : ReflectsLocals b c)
    (lost : ¬ ReflectsLocals u (binds.foldl (fun scope item => scope.bind item.2) c)) :
    ∃ item ∈ binds, BodyBindings.visible u item.2 = none := by
  apply Classical.byContradiction
  intro none
  apply lost
  intro name absent
  have old := prev name (row.absentBefore absent)
  clear row lost prev
  induction binds generalizing c with
  | nil => exact old
  | cons item rest ih =>
    have ne : name ≠ item.2 := by
      rintro rfl
      exact none ⟨_,.head _,absent⟩
    apply ih (c := c.bind item.2)
    · exact fun ⟨y,mem,miss⟩ => none ⟨y,.tail _ mem,miss⟩
    · simp only [Cx.bind,Cx.bindVar,List.lookup_cons,beq_eq_false_iff_ne.mpr ne,old]

theorem FieldWrites.boundNames {binds : List (Nat × String)}
    (writes : FieldWrites fs binds a z) :
    ∀ item ∈ binds, BodyBindings.visible z item.2 ≠ none := by
  suffices ∀ name, BodyBindings.visible z name = none →
      BodyBindings.visible a name = none ∧ ∀ item ∈ binds, name ≠ item.2 from
    fun item mem absent => (this item.2 absent).2 item mem rfl
  induction writes with
  | nil => exact fun _ absent => ⟨absent,by simp⟩
  | @cons i x f s u binds hit tail ih =>
    intro name absent
    obtain ⟨old,later⟩ := ih name absent
    rw [BodyBindings.visiblePush] at old
    split at old
    · contradiction
    rename_i ne
    refine ⟨old,?_⟩
    intro item mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ne
    exact later item rest

/-- When the selected payload and checker row have the same visible
names, shadowing in either order does not affect absence. -/
theorem FieldWrites.reflects {start : St} {binds : List (Nat × String)} {arms input target pat e hint}
    (writes : FieldWrites fs binds start z) (row : RowAt d arms input target b w pat e a u hint)
    (prev : ReflectsLocals b c) (back : ∀ name, BodyBindings.visible u name = none →
      BodyBindings.visible z name = none) :
    ReflectsLocals u (binds.foldl (fun scope item => scope.bind item.2) c) := by
  apply Classical.byContradiction
  intro lost
  obtain ⟨item,mem,absent⟩ := flatLocalLoss row prev lost
  exact writes.boundNames item mem (back _ absent)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
