import Pipeline.Surface.Tr.Whole.Records.BodyStmtShort

/-! F0019, #440. A brace initializer spends an expression step and
a field-list step, including when the field list is empty. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Braces
open _root_.Surface TypedTLA
open BodyLimits (Scanned)
open BodyLimits.Failure (charge)
open Front (lay layDepth)

variable {c : Cx} {s : Span} {n : Nat} {p : _root_.Surface.Path}
  {args : List _root_.Surface.TypeExpr} {gs : Families.Records.Entries} {base : Option SExpr}
  {σ : Ty}

theorem room (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs base) s))) :
    2 ≤ n - charge c s := by
  have visit : ∃ q : BodyLimits.ScanCx, q.toCx = scanCx c ∧
      BodyLimits.Failure.visit (999+1) q n (.value (.mk (.struct p args gs base) s)) = .ok () :=
    ⟨_,rfl,seen⟩
  obtain ⟨q,same,ok⟩ := visit
  apply Classical.byContradiction
  intro short
  refine BodyLayout.RecordVisit.Issue.rejects (.spent ?_) ok
  unfold BodyLayout.valueBudget
  rw [same]
  change n - charge c s - 1 = 0
  omega

/-- Use the recorded owner for both the lookup and the result layout. -/
theorem shape (visible : c.st.opaqueTys = [])
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (read : BodyExpr.NumericRead c s σ) :
    ∃ id name, c.checkTy s = .ok (.def_ id) ∧ c.lay (.def_ id) = .ok σ ∧
      ((∃ fs ts, c.st.types[id]? = some ⟨name,.struct fs⟩ ∧ σ = Front.tupTy ts ∧
        fs.mapM (c.lay ·.ty) = .ok ts) ∨ ∃ cs, c.st.types[id]? = some ⟨name,.variant cs⟩) := by
  obtain ⟨_,id,name,hit,kind⟩ := BodyExpr.ScanTrace.recordRoom (d := 999) seen
  change c.tyAtRec c.unit s = some (.def_ id) at hit
  unfold BodyExpr.NumericRead at read
  rw [hit] at read
  change lay c.st layDepth (.def_ id) = some σ at read
  refine ⟨id,name,by rw [Cx.checkTy,hit]; rfl,by rw [Cx.lay,read]; rfl,?_⟩
  rcases kind with ⟨fs,decl,_⟩ | variant
  · obtain ⟨ts,layout,types⟩ := BodyExpr.recordTuple (c := c) (id := id)
      (by simp [visible]) decl read
    exact .inl ⟨fs,ts,decl,layout,types⟩
  · exact .inr variant

open Families.Records (Entries)
variable {Γ : TyEnv} {k id : Nat} {name : String} {fs : List Check.Field} {ts : List Ty}

/-- Keep the actual field translation at its own fuel. Checking the full
list of layouts rules out a successful but truncated zip. -/
def Written (Γ : TyEnv) (c : Cx) (fuel : Nat) (fs : List Check.Field) (ts : List Ty)
    (gs : Entries) (base : Option (Tm .empty Γ (Front.tupTy ts))) : Prop :=
  ∃ xs, trFields fuel .empty Γ c fs ts gs base = .ok xs ∧ xs.map (·.ty) = ts

theorem writtenEmpty {baseTm : Option (Tm .empty Γ (Front.tupTy []))} : Written Γ c (k+1) [] [] gs baseTm := by
  exact ⟨[],by rw [trFields]; rfl,rfl⟩

theorem writtenExplicit (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (kids : BodyExpr.FieldChildren .empty Γ c k fs gs false) :
    Written Γ c (k+1) fs ts gs none := by
  obtain ⟨xs,row⟩ := BodyExpr.orderedFields
    (base := (none : Option (Tm .empty Γ (Front.tupTy ts)))) (j := 0) mapped rfl kids
  exact ⟨xs,Families.Records.fields row,row.types⟩

theorem construct
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (read : c.checkTy s = .ok (.def_ id)) (layout : c.lay (.def_ id) = .ok (Front.tupTy ts))
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩) (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (fields : Written Γ c (k+1) fs ts gs none) :
    ∃ a, tr (k+2) .empty Γ c (.mk (.struct p args gs none) s) = .ok ⟨Front.tupTy ts,a⟩ := by
  obtain ⟨xs,run,types⟩ := fields
  have bypass : c.wantAtRec c.unit s = none ∨
      ∃ dst, c.wantAtRec c.unit s = some dst ∧ (c.met != some (c.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  refine ⟨Tm.tup ts xs types,?_⟩
  rw [tr]
  rcases bypass with eq | ⟨_,eq,off⟩
  all_goals
    rw [eq]
    try simp only [off,Bool.false_eq_true,↓reduceIte]
    simp only [read,Bind.bind,Except.bind,layout,decl,mapped,run,tupOf,
      dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
    rfl

/-- The translated term decides whether fields read the base directly
or through a single generated binding. Only the chosen row is required. -/
def Spread (Γ : TyEnv) (c : Cx) (k : Nat) (fs : List Check.Field) (ts : List Ty)
    (gs : Entries) (x : SExpr) : Prop :=
  ∃ a, trAt (k+1) .empty Γ c (Front.tupTy ts) x = .ok a ∧
    ((∃ v, a.e = .var v) → Written Γ c (k+1) fs ts gs (some a)) ∧
    ((∀ v, a.e ≠ .var v) → ∀ bv, varAt (c.temp "base") (Front.tupTy ts) = .ok bv →
      Written (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper (k+1) fs ts gs (some bv))

theorem update {x : SExpr}
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (read : c.checkTy s = .ok (.def_ id)) (layout : c.lay (.def_ id) = .ok (Front.tupTy ts))
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩) (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (fields : Spread Γ c k fs ts gs x) :
    ∃ a, tr (k+2) .empty Γ c (.mk (.struct p args gs (some x)) s) = .ok ⟨Front.tupTy ts,a⟩ := by
  obtain ⟨a,child,direct,computed⟩ := fields
  have bypass := skipMeeting skip
  by_cases h : ∃ v, a.e = .var v
  · obtain ⟨xs,run,types⟩ := direct h
    obtain ⟨_,var⟩ := h
    refine ⟨Tm.tup ts xs types,?_⟩
    rw [tr]
    rcases bypass with eq | ⟨_,eq,off⟩
    all_goals
      rw [eq]
      try simp only [off,Bool.false_eq_true,↓reduceIte]
      simp only [read,Bind.bind,Except.bind,layout,decl,mapped,child,var,run,tupOf,
        dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
      rfl
  · obtain ⟨bv,bound⟩ := BodyRecords.freshRead (Φ := .empty) (Γ := Γ)
      (τ := Front.tupTy ts) (c.temp "base")
    obtain ⟨xs,run,types⟩ := computed (fun v eq => h ⟨v,eq⟩) bv bound
    refine ⟨Tm.letIn (c.temp "base") a (Tm.tup ts xs types),?_⟩
    rw [tr]
    rcases bypass with eq | ⟨_,eq,off⟩
    all_goals
      rw [eq]
      try simp only [off,Bool.false_eq_true,↓reduceIte]
      simp only [read,Bind.bind,Except.bind,layout,decl,mapped,child,bound,run,tupOf,
        dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
      split
      · rename_i v eq
        exact (h ⟨v,eq⟩).elim
      · rfl

open _root_.Surface.Check (St V)
open BodyRecords (CheckedSpread)

variable {st b z : St} {v : V} {w : Option Check.Ty} {d : Nat} {x : SExpr}

open BodyRecords (RowChecks RecordScan FieldValues BooleanFields ShortSources)

variable {act : Bool}

/-- The selected occurrence includes both row segments. In particular,
a second expression with the same type cannot supply this write. -/
def FieldSlots (c : Cx) (i : Nat) (a m : St) (fs : List Check.Field) (gs : Entries) : Prop :=
  ∀ {pre rest u z val f x e}, gs = pre ++ (x,some e)::rest →
    RowChecks i fs a pre u → fs.find? (·.name == x.text) = some f →
    (Check.exprAt i e (some f.ty)).run u = .ok (val,z) →
    RowChecks i fs z rest m → ∀ {y t}, BodyLayout.InsideValue u z e y t →
      TypeWrite.Survives c t y.sp

theorem fieldSlots {rs : BodyLimits.RequestRoots st} {pat ann sp xs tail u j a m mid}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then d+4+1 else d+4) u
      (.let_ pat ann (.mk (.struct p args gs base) s) sp :: xs) tail j Γ c)
    (start : BeforeRhs (p := pat) act (d+4) u ann (.mk (.struct p args gs base) s) w b)
    (run : (Check.exprAt (d+4) (.mk (.struct p args gs base) s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt (d+2) (.mk (.struct p args gs base) s) w).run b =
      .ok ({ty := .def_ id},mid))
    (route : BodyRecords.FieldRoute d b p args gs w id base fs a m mid) :
    FieldSlots c d a m fs gs := by
  intro pre rest before after val f x e pos earlier lookup expr later
  have field : BodyRecords.WrittenField d b p args gs base s w before x e f :=
    .atEntry body rfl route pos earlier lookup expr later
  intro y t nested
  have pin := (nestedSlot expr nested).written field
  apply here.rhsSlots selected start run trivial
  refine ⟨nested.later.trans (later.progress.during.trans ?_),pin.cost,
    fun h active room => pin.protect h active room run⟩
  obtain ⟨_,_,check,post⟩ := BodyLayout.expressionInterval run
  rw [body] at check
  cases check
  cases route with
  | record _ _ finish =>
    cases finish with
    | whole => exact post
    | update child => exact (((BodyHistory.Pass.step d).exprAt _ _).progress
        (b := true) child).during.trans post
  | named _ _ _ _ note =>
    exact ((BodyHistory.Pass.Safe.noteRes _ _).progress (b := true) note).during.trans post

/-- A predicate initializer is a records value visit at the original
statement budget. Action probes have a different checker prefix. -/
def RowSources (c : Cx) (d : Nat) (b : St) (e : SExpr)
    (w : Option Check.Ty) : Prop :=
  ∀ {i p args gs base s id a m mid fs k}, d = i+4 →
    e = .mk (.struct p args gs base) s →
    (Check.exprBodyAt (i+2) e w).run b = .ok ({ty := .def_ id},mid) →
    BodyRecords.FieldRoute i b p args gs w id base fs a m mid →
    RowChecks i fs a gs m → RecordScan 999 k c fs gs base →
    ShortSources b c fs gs ∧ FieldSlots c i a m fs gs ∧ RhsTables c b m

theorem rowSources {rs : BodyLimits.RequestRoots st} {pat ann sp xs tail u j} {e : SExpr}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then d+1 else d) u (.let_ pat ann e sp :: xs) tail j Γ c)
    (start : BeforeRhs (p := pat) act d u ann e w b)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned 1000 (scanCx c) n (.value e))
    (layout : lay st layDepth v.ty = some σ) : RowSources c d b e w := by
  intro i p args gs base s id a m mid fs k depth eq body route rows scan
  subst d e
  have tables := (here.rhsTables selected start run).body run body
  refine ⟨?_,fieldSlots selected here start run body route,
    { tables with toRhsSuffix := Short.afterRow tables.toRhsSuffix route }⟩
  cases act
  case true =>
    have reflects := (Short.actionLocals selected here).restore start.preserves.1
    intro f x ty first found lay
    exact Short.sources tables frame reflects
      route rows scan first found lay
  cases j with
  | zero => exact False.elim (Nat.not_lt_zero _ here.budget)
  | succ j =>
    obtain ⟨q,same,job,_⟩ := BodyRecords.contextOf (scanCx c)
    rw [← BodyRecords.ValueScan.atStatement here.path] at same
    have site := BodyRecords.scannedValueSite same ((job 1000 _ _).mpr seen)
    obtain ⟨_,_,_,len,trace⟩ := BodyExpr.traceExpr run
    cases len
    have check := trace.body
    rw [body] at check
    cases check
    obtain ⟨recorded,inner,expected,_⟩ := trace.continuation
    have visit : BodyRecords.Visit rs (i+2) b (.mk (.struct p args gs base) s) w
        {ty := .def_ id} mid v z j Γ c σ :=
      ⟨here.checked,here.scan,.rhs here start,
        ⟨frame.unit,frame.owner,here.frame.active,frame.recording,frame.scope⟩,
        frame.finalState,site,body,⟨recorded,inner,expected⟩,run,layout⟩
    intro f x ty first found lay
    exact visit.shortSource selected scan route rows first found lay

private theorem compatibleBits {src dst : Check.Ty} {sign width}
    (ok : Check.compatible src dst = true) :
    src = .bv sign width ↔ dst = .bv sign width := by
  rw [Check.compatible.eq_def] at ok
  split at ok
  · rename_i eq
    rw [eq_of_beq eq]
  constructor
  · rintro rfl
    cases dst <;> contradiction
  · rintro rfl
    cases src <;> contradiction

/-- An immediate field bypasses recursive value translation. Its recorded
type, coerce result and declared destination agree on signedness and width. -/
theorem immediateField {a m : St} {x : Ident} {e : SExpr} {f : Check.Field}
    (site : BodyRecords.ExplicitSite d 999 k c a m fs gs f f x e)
    (layout : c.lay f.ty = .ok σ)
    (run : (Check.exprAt d e (some f.ty)).run b = .ok (v,z))
    (record : b.record = true) (keep : TypeWrite.Survives c z e.sp)
    (imm : BodyLimits.Failure.immediate c e = true) :
    BodyRecords.DirectBits f σ e := by
  obtain ⟨t,read,ok,_⟩ := TypeWrite.agreement run record keep
  have bits : ∃ sign width, t = .bv sign width := by
    simp only [BodyLimits.Failure.immediate,BodyLimits.typed,read] at imm
    cases t <;> first | exact ⟨_,_,rfl⟩ | contradiction
  obtain ⟨sign,width,eq⟩ := bits
  obtain ⟨_,raw,_,_,trace⟩ := BodyExpr.traceExpr run
  have accepted := trace.accepts f.ty rfl
  have result := (compatibleBits ok).mp eq
  rw [trace.resultEq] at result
  have source := (compatibleBits (TypeWrite.coerced accepted)).mpr result
  have dest := (compatibleBits accepted).mp source
  exact BodyRecords.DirectBits.ofImmediate site dest layout (by rw [dest,read,eq]) imm

/-- When no conversion is recorded, the destination translator uses
the field's source slot. The destination scan checks this exact pair. -/
theorem nestedField {a m : St} {x : Ident} {e : SExpr} {f : Check.Field} {j}
    (site : BodyRecords.ExplicitSite d 999 (j+2) c a m fs gs f f x e)
    (layout : lay c.st layDepth f.ty = some σ)
    (run : (Check.exprAt d e (some f.ty)).run b = .ok (v,z))
    (record : b.record = true) (keep : TypeWrite.Survives c z e.sp)
    (nested : natNested f.ty = true) (plain : c.wantAtRec c.unit e.sp = none)
    (child : BodyExpr.Ready j .empty Γ c e σ) :
    BodyRecords.Destination .empty Γ c (j+2) f f σ e := by
  obtain ⟨src,read,_⟩ := TypeWrite.agreement run record keep
  obtain ⟨sc,same,_,passed⟩ := site.passed
  have typed : BodyLimits.typed sc e.sp = some src := by rw [same]; exact read
  have empty : (sc.wantAtRec sc.unit e.sp).isNone = true := by
    rw [same]; exact congrArg Option.isNone plain
  simp only [BodyLimits.Failure.destinationRun,nested,empty,typed,Bool.and_self,↓reduceIte] at passed
  obtain ⟨⟨⟩,checked,_⟩ := BodyLimits.splitRun passed
  exact BodyRecords.nestedDestination nested plain read child
    (BodyRecords.PartsAt.ofScan checked layout)

open BodyHistory.Index

/-- Track the nominal owner together with the row. The next explicit
field needs its declared type, while a final spread needs the owner. -/
structure RowIndices (a : St) (id : Nat) (fs : List Check.Field) : Prop where
  state : State (extent a) a
  owner : Good (extent a) (Check.Ty.def_ id)
  fields : Good (extent a) fs

theorem rowIndices {a m mid}
    (route : BodyRecords.FieldRoute d b p args gs w id base fs a m mid)
    (valid : RhsIndices b w) : RowIndices a id fs := by
  cases route with
  | @record a fs _ _ _ start decl =>
    have first := (start.index valid.1).2
    have kind := Good.kind (Good.arrayBang (i := id) first.types (by checker_index))
    rw [decl] at kind
    refine ⟨first,Nominal.single ?_,Good.records kind⟩
    by_cases allocated : id < a.types.size
    · exact allocated
    rw [getElem!_def,Array.getElem?_eq_none (Nat.le_of_not_gt allocated)] at decl
    contradiction
  | @named _ i _ cs _ _ start ctor ctors =>
    obtain ⟨le,first⟩ := start.index valid.1
    obtain ⟨_,ok,hit⟩ := (step d).resolveCtorAt _ _ (Bound.more le valid.2)
      (Extent.refl _) first ctor
    have owner : Good (extent a) (Check.Ty.def_ id) := (Good.unsome hit).1
    obtain ⟨_,_,values⟩ := Safe.variantCtors (.def_ id) owner (Extent.refl _) ok ctors
    exact ⟨ok,owner,Good.fields (Good.bang (Good.getD values Good.nil) (Good.makeCtor Good.nil))⟩

theorem RowIndices.after {a m} (valid : RowIndices a id fs)
    (rows : RowChecks d fs a gs m) : RowIndices m id fs := by
  induction rows with
  | nil => exact valid
  | @cons b _ _ f m _ _ lookup checked _ ih =>
    have want := Good.some (Good.field (valid.fields _ (List.mem_of_find?_eq_some lookup)))
    have passed : extent b ≤ extent m ∧ State (extent m) m := by
      cases checked with
      | explicit run =>
        obtain ⟨le,ok,_⟩ := (step d).exprAt _ _ want (Extent.refl _) valid.state run
        exact ⟨le,ok⟩
      | shorthand run _ =>
        obtain ⟨le,ok,_⟩ := (step d).pathExprAt _ _ want (Extent.refl _) valid.state run
        exact ⟨le,ok⟩
    exact ih ⟨passed.2,Bound.more passed.1 valid.owner,Bound.more passed.1 valid.fields⟩

/-- The selected explicit field uses its actual checker input, including
all earlier row entries. Both name lookups pick the same declaration. -/
def Overrides (Γ : TyEnv) (c : Cx) (k i : Nat) (a m : St) (fs : List Check.Field)
    (gs : Entries) : Prop :=
  ¬ BooleanFields c gs → ∀ {f x e τ pre rest u val z},
    BodyRecords.ExplicitSite i 999 k c a m fs gs f f x e →
    c.lay f.ty = .ok τ → gs = pre ++ (x,some e)::rest →
    RowChecks i fs a pre u → BodyExpr.Frame c.st u Γ c →
    (Check.exprAt i e (some f.ty)).run u = .ok (val,z) →
    RowChecks i fs z rest m → RhsSuffix c z → TypeWrite.Survives c z e.sp →
    lay c.st layDepth val.ty = some τ → ¬ DirectValue u c e → ¬ Converted u c e τ →
    BodyLimits.Failure.immediate c e = false → ¬ BodyRecords.DirectBits f τ e →
    ∀ j, k = j+2 → Scanned 999 (scanCx c) j (.value e) → FieldWork j i Γ c u e (some f.ty) τ

theorem fieldValues {a m mid : St} (space : EntrySpace c) (fresh : c.met = none)
    (ms : MatchSpace c) (support : Quantified.Support c) (depth : k+3 ≤ d) (valid : RowIndices a id fs)
    (frame : BodyExpr.Frame st b Γ c)
    (route : BodyRecords.FieldRoute d b p args gs w id base fs a m mid)
    (slots : FieldSlots c d a m fs gs) (post : RhsTables c b m)
    (names : (fs.map (·.name)).Nodup) (work : Overrides Γ c k d a m fs gs) :
    FieldValues d 999 k .empty Γ c a m fs gs := by
  by_cases bools : BooleanFields c gs
  · exact bools.children names
  rename_i f g x e τ
  intro site layout
  cases site.sameDeclaration names
  obtain ⟨pre,rest,u,z,val,pos,earlier,run,later⟩ := site.checked
  obtain ⟨scope,owner⟩ := earlier.scope (BodyRecords.fieldScopes d pre)
  obtain ⟨before,same,caller⟩ := route.before
  have effect := before.trans earlier.progress
  have child : BodyExpr.Frame c.st u Γ c := by
    rw [frame.finalState]
    exact frame.transport ⟨scope.trans same,effect.cur,owner.trans caller,effect.record,effect.staticOnly⟩
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
  have test := List.find?_some site.found
  have key : x.text = f.name := eq_of_beq test
  have saved := @slots pre rest u z val f x e pos earlier (by rw [key]; exact site.decl) run later
  have keep := saved (.here run)
  cases imm : BodyLimits.Failure.immediate c e with
  | true =>
    intro _ pending
    exact (pending (immediateField site layout run child.recording keep imm)).elim
  | false =>
    intro _ pending
    have laid : lay c.st layDepth f.ty = some τ := by
      rw [Cx.lay] at layout
      split at layout <;> cases layout
      assumption
    have actual := trace.expectedLayout.trans laid
    have suffix := Short.beforeRow post.toRhsSuffix later
    have tables : RhsTables c u z :=
      ⟨suffix,post.visible,post.methods,post.globals.later (effect.tables rfl),post.registry,
        by rw [scope,same]; exact post.ordinary,
        fun off => post.patterns (((Short.rowLog earlier).mode.trans
          (Short.beforeFields route)).symm.trans off)⟩
    have ready : ∀ j, k = j+2 → Scanned 999 (BodyRecords.ValueScan.scanCx c) j (.value e) →
        BodyExpr.Ready j .empty Γ c e τ := by
      intro j cost seen
      rw [BodyRecords.ValueScan.scanCx,← fresh] at seen
      by_cases direct : DirectValue u c e
      · exact directReady direct child suffix run keep seen actual
      by_cases converted : Converted u c e τ
      · exact convertedReady converted child suffix run keep seen actual
      have current := valid.after earlier
      have indices : RhsIndices u (some f.ty) :=
        ⟨current.state,Good.some (Good.field (current.fields _ (List.mem_of_find?_eq_some site.decl)))⟩
      exact fieldTerm space ms support (by omega) indices fresh child run keep seen actual tables (fun _ => saved)
        (work bools site layout pos earlier child run later suffix keep actual direct converted
          imm pending j cost seen)
    rw [imm,Bool.false_or]
    split
    · rename_i active
      obtain ⟨nested,plain⟩ := Bool.and_eq_true_iff.mp active
      obtain ⟨j,rfl,scan⟩ := site.value imm
      exact nestedField site laid run child.recording keep nested
        (Option.isNone_iff_eq_none.mp plain) (ready j rfl scan)
    · exact ready

theorem overrides {a m mid endRow : St} {term : Option (Tm .empty Γ (Front.tupTy ts))}
    (space : EntrySpace c) (fresh : c.met = none)
    (ms : MatchSpace c) (support : Quantified.Support c) (depth : k+3 ≤ d) (valid : RowIndices a id fs)
    (scan : RecordScan 999 k c fs gs base)
    (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (rows : RowChecks d fs a gs m)
    (finish : BodyRecords.RowFinish d id fs gs m base mid)
    (spread : term.isSome = base.isSome)
    (frame : BodyExpr.Frame st b Γ c)
    (route : BodyRecords.FieldRoute d b p args gs w id base fs a m endRow)
    (names : (fs.map (·.name)).Nodup)
    (sources : ShortSources b c fs gs ∧ FieldSlots c d a m fs gs ∧ RhsTables c b m)
    (work : Overrides Γ c k d a m fs gs) :
    Written Γ c (k+1) fs ts gs term := by
  exact scan.orderedRow mapped frame.scope rows finish spread
    (fieldValues space fresh ms support depth valid frame route sources.2.1 sources.2.2 names work)
    names sources.1

/-- Both rows start from the original checker scope. The base expression
itself runs later, after all the written entries. -/
def SpreadInputs (Γ : TyEnv) (c : Cx) (k d : Nat) (b : St) (p : _root_.Surface.Path)
    (args : List _root_.Surface.TypeExpr) (gs : Entries) (x : SExpr) (s : Span) (w : Option Check.Ty)
    (σ : Ty) : Prop :=
  ∀ {a m id name fs ts}, CheckedSpread d b p args gs s w m x id →
    BodyRecords.RowStart d p args b a → a.types[id]!.kind = .struct fs →
    RowChecks d fs a gs m → RecordScan 999 k c fs gs (some x) →
    c.st.types[id]? = some ⟨name,.struct fs⟩ → σ = Front.tupTy ts →
    fs.mapM (c.lay ·.ty) = .ok ts →
    BaseChild Γ c k d m x id ∧
    ∀ t, trAt (k+1) .empty Γ c (Front.tupTy ts) x = .ok t →
      ((∃ v, t.e = .var v) → BodyExpr.Frame c.st b Γ c → Overrides Γ c k d a m fs gs) ∧
      ((∀ v, t.e ≠ .var v) →
        BodyExpr.Frame c.st b (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper →
        Overrides (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper k d a m fs gs)

theorem rhsSpread {mark} (space : EntrySpace c) (fresh : c.met = none)
    (ms : MatchSpace c) (support : Quantified.Support c) (depth : n+5 ≤ d)
    (published : BodyRecords.PublishedRows c.st.types)
    (marker : Unmarked c mark d b (.mk (.struct p args gs (some x)) s) w v z)
    (run : (Check.exprAt d (.mk (.struct p args gs (some x)) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z) (indices : RhsIndices b w)
    (sites : Sites c d b (.mk (.struct p args gs (some x)) s) w z)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs (some x)) s)))
    (layout : lay st layDepth v.ty = some σ)
    (reads : RowSources c d b (.mk (.struct p args gs (some x)) s) w)
    (work : SpreadInputs Γ { c with met := mark } (n-charge c s-2) (d-4) b p args gs x s w σ) :
    ∃ a, tr (n-charge c s) .empty Γ { c with met := mark }
      (.mk (.struct p args gs (some x)) s) = .ok ⟨σ,a⟩ := by
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have check := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at check; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at check
    dsimp only [_root_.Surface.Expr.k] at check
    cases i with
    | zero => rw [Check.structExprAt] at check; contradiction
    | succ i =>
      cases (BodyRecords.structChecks check).1 with
      | @record a id fs m _ _ start decl rows finish =>
        cases finish with
        | @update _ y _ child =>
          obtain ⟨plain,rfl⟩ := marker rfl trace rfl
          change c.wantAtRec c.unit s = none at plain
          have cost : n-charge c s = n := by simp [charge,plain]
          rw [cost] at work ⊢
          have caller : BodyExpr.Frame c.st b Γ c := by rw [frame.finalState]; exact frame
          have body := trace.body
          have last : CheckedSpread i b p args gs s w m x id :=
            .atEnd body rfl start decl rows child
          have baseSlot := sites.spread rfl rfl last child (.here child)
          have baseSlots : RhsSlots c m mid x := fun _ => sites.spread rfl rfl last child
          have read := nominalRead trace frame.recording sites.parent rfl
          have found : c.checkTy s = .ok (.def_ id) := by
            change c.tyAtRec c.unit s = _ at read
            change c.checkTy s = _
            rw [Cx.checkTy,read]; rfl
          have tail := rows.tables.trans (((BodyHistory.Pass.step i).exprAt _ _).tables child)
          have post := tables.body run body
          obtain ⟨visible,name,kept⟩ := Fields.retained post tail decl
          have intrinsic : lay c.st layDepth (.def_ id) = some σ := by
            rw [frame.finalState]
            exact trace.intrinsicLayout.trans layout
          obtain ⟨ts,rfl,mapped⟩ := BodyExpr.recordTuple (c := c) visible kept intrinsic
          have mappedTy : c.lay (.def_ id) = .ok (Front.tupTy ts) := by
            change c.lay _ = _
            rw [Cx.lay,intrinsic]; rfl
          have typed : Families.Records.Layout c s id name fs ts :=
            ⟨plain,found,mappedTy,kept,mapped⟩
          have sameScan : BodyRecords.ValueScan.scanCx c = scanCx c := by
            unfold BodyRecords.ValueScan.scanCx
            rw [← fresh]
          rw [← sameScan] at seen
          obtain ⟨k,rfl,scan⟩ := BodyRecords.structBudget typed seen
          obtain ⟨base,fields⟩ := work last start decl rows scan kept rfl mapped
          have names := (published.record kept).names
          have route : BodyRecords.FieldRoute i b p args gs w id (some x) fs a m _ :=
            .record start decl (.update child)
          have sources := reads rfl rfl body route rows scan
          have checked := caller.transport (BodyExpr.recordPreserves body ⟨y,child⟩)
          obtain ⟨before,same,_⟩ := route.before
          have baseTables : RhsTables c m mid :=
            ⟨post.toRhsSuffix,post.visible,post.methods,
              post.globals.later ((before.trans rows.progress).tables rfl),post.registry,
              by rw [(rows.scope (BodyRecords.fieldScopes i gs)).1,same]; exact post.ordinary,
              fun off => post.patterns (((Short.rowLog rows).mode.trans
                (Short.beforeFields route)).symm.trans off)⟩
          have valid := rowIndices route indices
          have finish := valid.after rows
          have room : k+3 ≤ i := by omega
          obtain ⟨t,term⟩ := baseTerm (k := k) space ms support room
            ⟨finish.state,Good.some finish.owner⟩ fresh checked baseTables child
            baseSlot (by rw [← sameScan]; exact scan.2 _ rfl) intrinsic baseSlots base
          obtain ⟨direct,bound⟩ := fields t term
          refine update (c := c) (.inl plain) found mappedTy kept mapped ⟨t,term,?_,?_⟩
          · exact fun var => overrides space fresh ms support room valid scan mapped rows (.update child)
              rfl caller route names sources (direct var caller)
          · intro other bv _
            have ext := sites.extend (τ := Front.tupTy ts) caller
            have tail := sources.2.2
            have saved : RhsTables c.deeper b m :=
              ⟨⟨tail.during,⟨tail.retained.toHistory,tail.retained.fallback⟩⟩,
                tail.visible,tail.methods,tail.globals,tail.registry,tail.ordinary,tail.patterns⟩
            exact overrides (c := c.deeper) space.deeper fresh ms.deeper support.deeper room valid scan mapped
              rows (.update child) rfl ext route names
              ⟨fun first hit lay => (sources.1 first hit lay).deeper,sources.2.1,saved⟩ (bound other ext)

/-- A named payload reads the final path write, after every field.
The scan excludes a resolution clash at the path's own span. -/
theorem namedRead {m mid : St} {raw : V} {cs j}
    (tables : RhsTables c b mid) (frame : BodyExpr.Frame st b Γ c)
    (body : (Check.exprBodyAt d (.mk (.struct p args gs none) s) w).run b = .ok (raw,mid))
    (note : (Check.noteRes p.span (.ctor (.def_ id) j)).run m = .ok ((),mid))
    (hit : c.checkTy s = .ok (.def_ id))
    (decl : c.st.types[id]? = some ⟨name,.variant cs⟩)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs none) s))) :
    c.resAtRec c.unit p.span = some (.ctor (.def_ id) j) := by
  obtain ⟨q,same,job,_⟩ := BodyRecords.contextOf (scanCx c)
  have ok := (job (999+1) _ _).mpr seen
  have read : BodyLimits.typed q s = some (.def_ id) := by
    rw [BodyLimits.typed,same]
    change c.tyAtRec c.unit s = _
    rw [Cx.checkTy] at hit
    split at hit <;> cases hit
    assumption
  have other : BodyLayout.RecordVisit.direct q (.def_ id) = none := by
    simp only [BodyLayout.RecordVisit.direct,same]
    change (match c.st.types[id]? with
      | some {kind := .struct fs, ..} => some fs
      | _ => none) = none
    rw [decl]
  have clean : BodyLimits.Failure.resolutionClash q p.span = false :=
    Bool.eq_false_iff.mpr fun clash =>
      BodyLayout.RecordVisit.Issue.rejects (.lookup read (.conflict other clash)) ok
  have effect := ((BodyHistory.Pass.step d).exprBodyAt _ _).run (b := true) body
  rw [same] at clean
  exact Paths.read tables.toRhsSuffix note (effect.record.trans frame.recording)
    (effect.cur.trans frame.unit) ((exprBodyOwner body).trans frame.owner) clean

/-- The recorded index determines both the checked row and its slot
in the sum. In particular the payload of a nullary tag is Boolean. -/
theorem namedTerm {cs j}
    (published : BodyRecords.PublishedRows c.st.types)
    (visible : c.st.opaqueTys = [])
    (plain : c.wantAtRec c.unit s = none) (hit : c.checkTy s = .ok (.def_ id))
    (layout : c.lay (.def_ id) = .ok σ)
    (decl : c.st.types[id]? = some ⟨name,.variant cs⟩)
    (recorded : c.resAtRec c.unit p.span = some (.ctor (.def_ id) j))
    (lookup : c.literalCtor (.def_ id) (c.resAtRec c.unit p.span) = some (j,fs))
    (fields : ∀ {ts}, (fs.map (·.name)).Nodup → fs.mapM (c.lay ·.ty) = .ok ts →
      Written Γ c (k+1) fs ts gs none) :
    ∃ a, tr (k+2) .empty Γ c (.mk (.struct p args gs none) s) = .ok ⟨σ,a⟩ := by
  have atIndex : ∃ item, cs[j]? = some item ∧ item.fields = fs := by
    rw [recorded] at lookup
    cases index : cs[j]? with
    | none =>
      simp [Cx.literalCtor,Cx.ctorInfo,decl,guard,pure,Except.pure,List.getElem?_map,index] at lookup
    | some item =>
      refine ⟨item,rfl,?_⟩
      simpa [Cx.literalCtor,Cx.ctorInfo,decl,guard,pure,Except.pure,List.getElem?_map,index] using lookup
  obtain ⟨item,index,rfl⟩ := atIndex
  have names := published.variant decl _ (List.mem_of_getElem? index)
  have info : c.ctorInfo (.def_ id) = .ok (Guard.rows cs) := by rw [Cx.ctorInfo,decl]; rfl
  have tag : (Guard.rows cs)[j]? = some (item.name,item.fields) := by
    rw [Guard.rows,List.getElem?_map,index]; rfl
  have laid : lay c.st layDepth (.def_ id) = some σ := by
    rw [Cx.lay] at layout
    split at layout <;> cases layout
    assumption
  obtain ⟨pts,rfl,types,all⟩ := BodyRecords.flatLayouts visible info laid
  obtain ⟨ts,mapped,slot,_⟩ := all _ j (List.mk_mem_zipIdx_iff_getElem?.mpr tag)
  obtain ⟨xs,row,ordered⟩ := fields names mapped
  obtain ⟨value,payload⟩ := BodyRecords.rowPayload ordered
  obtain ⟨term,inject⟩ := BodyRecords.injectAt slot value
  refine ⟨term,?_⟩
  rw [tr,plain]
  simp only [hit,layout,decl,lookup,mapped,types,row,payload,inject,
    Bind.bind,Except.bind,pure,Except.pure,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    Tm.at?,dite_eq_left rfl,Tm.cast] <;> rfl

/-- A direct struct or named variant supplies a complete row. Keep the
actual owner, prefix and checker exit for every written occurrence. -/
def Inputs (Γ : TyEnv) (c : Cx) (k d : Nat) (b : St) (p : _root_.Surface.Path)
    (args : List _root_.Surface.TypeExpr) (gs : Entries) (s : Span) (w : Option Check.Ty) : Prop :=
  ∀ {id a m mid fs ts}, fs ≠ [] →
    (Check.exprBodyAt (d+2) (.mk (.struct p args gs none) s) w).run b = .ok ({ty := .def_ id},mid) →
    BodyRecords.FieldRoute d b p args gs w id none fs a m mid →
    RowChecks d fs a gs m → BodyRecords.CompleteRow fs gs → RecordScan 999 k c fs gs none →
    (fs.map (·.name)).Nodup → fs.mapM (c.lay ·.ty) = .ok ts →
    Overrides Γ c k d a m fs gs

theorem directFields {a m mid : St} (space : EntrySpace c) (fresh : c.met = none)
    (ms : MatchSpace c) (support : Quantified.Support c) (depth : k+3 ≤ d) (indices : RhsIndices b w)
    (body : (Check.exprBodyAt (d+2) (.mk (.struct p args gs none) s) w).run b =
      .ok ({ty := .def_ id},mid))
    (route : BodyRecords.FieldRoute d b p args gs w id none fs a m mid)
    (rows : RowChecks d fs a gs m) (full : BodyRecords.CompleteRow fs gs)
    (scan : RecordScan 999 k c fs gs none)
    (frame : BodyExpr.Frame st b Γ c)
    (reads : RowSources c (d+4) b (.mk (.struct p args gs none) s) w)
    (work : Inputs Γ c k d b p args gs s w)
    (names : (fs.map (·.name)).Nodup) (mapped : fs.mapM (c.lay ·.ty) = .ok ts) :
    Written Γ c (k+1) fs ts gs none := by
  cases fs with
  | nil => cases mapped; exact writtenEmpty
  | cons =>
    have children := work (by simp) body route rows full scan names mapped
    exact overrides (id := id) (term := none) space fresh ms support depth (rowIndices route indices)
      scan mapped rows (.whole full) rfl frame route names (reads rfl rfl body route rows scan) children

theorem rhsStruct {mark} (space : EntrySpace c) (fresh : c.met = none)
    (ms : MatchSpace c) (support : Quantified.Support c) (depth : n+5 ≤ d)
    (published : BodyRecords.PublishedRows c.st.types)
    (marker : Unmarked c mark d b (.mk (.struct p args gs none) s) w v z)
    (run : (Check.exprAt d (.mk (.struct p args gs none) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z) (indices : RhsIndices b w)
    (sites : Sites c d b (.mk (.struct p args gs none) s) w z)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (read : BodyExpr.NumericRead c s σ)
    (reads : RowSources c d b (.mk (.struct p args gs none) s) w)
    (work : Inputs Γ { c with met := mark } (n-charge c s-2) (d-4) b p args gs s w) :
    ∃ a, tr (n-charge c s) .empty Γ { c with met := mark }
      (.mk (.struct p args gs none) s) = .ok ⟨σ,a⟩ := by
  obtain ⟨id,name,hit,layout,kind⟩ := shape tables.visible seen read
  have rowScan := seen
  rw [show scanCx c = BodyRecords.ValueScan.scanCx c by
    unfold BodyRecords.ValueScan.scanCx; rw [← fresh]] at rowScan
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have ty := intrinsic trace frame.recording sites.parent hit
  obtain ⟨plain,rfl⟩ := marker rfl trace ty
  change c.wantAtRec c.unit s = none at plain
  have paid : n-charge c s = n := by simp [charge,plain]
  rw [paid] at work ⊢
  have check := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at check; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at check
    dsimp only [_root_.Surface.Expr.k] at check
    cases i with
    | zero => rw [Check.structExprAt] at check; contradiction
    | succ i =>
      have post := tables.body run trace.body
      cases (BodyRecords.structChecks check).1 with
      | @record a owner fields m _ _ start decl rows finish =>
        cases ty
        cases finish with
        | whole full =>
          obtain ⟨_,actualName,kept⟩ := Fields.retained post rows.tables decl
          rcases kind with ⟨fs,ts,table,rfl,mapped⟩ | ⟨_,table⟩
          · rw [kept] at table
            cases table
            have typed : Families.Records.Layout c s id name fields ts :=
              ⟨plain,hit,layout,kept,mapped⟩
            obtain ⟨k,rfl,scan⟩ := BodyRecords.structBudget typed rowScan
            apply construct (c := c) (.inl plain) hit layout kept mapped
            exact directFields space fresh ms support (by omega) indices trace.body (.record start decl (.whole full)) rows full scan
              frame reads work (published.record kept).names mapped
          · rw [kept] at table; cases table
      | @variant a t j u cs m _ start ctor ctors rows full note =>
        change t = .def_ id at ty
        subst t
        obtain ⟨le,valid⟩ := start.index indices.1
        have later := rows.tables.trans (((BodyHistory.Pass.Safe.noteRes _ _).tables note).trans
          post.during.toTables)
        have payload := BodyLayout.RecordVisit.payload (c := ⟨c,Thunk.mk fun _ => some b⟩)
          ctor ctors valid (BodyHistory.Index.Bound.more le indices.2) later tables.registry
        rcases kind with ⟨_,_,kept,_⟩ | ⟨_,decl⟩
        · simp [Cx.literalCtor,Cx.ctorInfo,kept] at payload
        have recorded := namedRead post frame trace.body note hit decl seen
        have lookup : c.literalCtor (.def_ id) (c.resAtRec c.unit p.span) =
            some (j,(cs.getD [])[j]!.fields) := by rw [recorded]; exact payload
        obtain ⟨k,rfl,scan⟩ := BodyRecords.namedBudget plain hit lookup rowScan
        apply namedTerm (c := c) published tables.visible plain hit layout decl recorded lookup
        exact directFields space fresh ms support (by omega) indices trace.body (.named start ctor ctors full note) rows full scan
          frame reads work


end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Braces
