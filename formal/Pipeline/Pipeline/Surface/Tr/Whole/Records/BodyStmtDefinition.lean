import Pipeline.Surface.Tr.Whole.Records.BodyStmtPaths
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocalScan
import Pipeline.Surface.Tr.Whole.Records.BodyConstantSlot
import Pipeline.Surface.Tr.Whole.Records.BodyRecordWantRun

/-! F0019, #440. A constant definition has an ordinary assignment
visit even when a specialized caller reads the constant. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyHistory
open BodyLimits (ScanCx)
open BodyLimits.Failure (expected destination)
open BodyLayout.PathVisit (home)
open Front (lay layDepth)

variable {st b : St} {d n depth : Nat} {Γ : TyEnv} {c : Cx} {σ : Ty}
  {q : ScanCx} {t src : Check.Ty} {e : SExpr} {s : Span}
  {p : _root_.Surface.Path} {mark : Option (Nat × Nat × Nat)}

theorem StmtPath.definitionCaller {rs : BodyLimits.RequestRoots st} {tail step xs g model}
    (history : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail step d b xs n Γ c) :
    ∃ i block, At history i block ∧ c.key = block.key := by
  induction path with
  | root entry _ =>
    obtain ⟨i,block,atJob,_,_,_,_,_,_,key⟩ := RhsSlots.selectedEntry history selected entry
    exact ⟨i,block,atJob,key⟩
  | suffix _ _ move ih =>
    obtain ⟨i,block,atJob,key⟩ := ih
    exact ⟨i,block,atJob,(congrArg Cx.key (moveCaller move)).trans key⟩

namespace Paths

/-- The assignment is outside specialization. A clean conversion therefore
uses a source and destination from the same table, even in a keyed caller. -/
theorem definitionTarget {g model} {h : History g model st} {phase : Phases h}
    {rs : BodyLimits.RequestRoots st} {i block key item}
    (assignment : BodyLayout.ConstantRows.Visit st phase.declared key item e)
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some e)
    (caller : At h i block) (state : c.st = st) (owner : c.key = block.key)
    (unit : c.unit = item.valueUnit) (site : BodyLimits.site c e.sp = .ok ())
    (numeric : BodyExpr.NumericRead c e.sp σ) :
    ∀ dst, c.wantAtRec c.unit e.sp = some dst → lay c.st layDepth dst = some σ := by
  intro dst want
  obtain ⟨src,slot,layout⟩ := Option.bind_eq_some_iff.mp numeric
  have read : c.checkTy e.sp = .ok src := by rw [Cx.checkTy,slot]; rfl
  have sources : BodyRecords.ConversionSources c.st := by
    rw [state]; exact BodyRecords.checkedSources h
  have pair : BodyRecords.ConversionPair src dst := by
    apply (sources.pairOrCrossed site read want).resolve_right
    rintro ⟨specific,_⟩
    obtain ⟨job,pos,hit⟩ := Option.bind_eq_some_iff.mp caller.position
    rw [state,owner,unit] at specific
    exact specific (assignment.valueLookup selected assigned
      (BodyLayout.InsideValue.here assignment.run).cost (List.mem_of_getElem? pos) hit)
  rw [← BodyExpr.compatibleLayout pair.compatible]
  exact layout

/-- The definition scan uses the path's declared destination and
the assignment's own source slot. Its at-type budget is one smaller. -/
theorem definitionDest {outer : Option (Nat × Nat × Nat)} (same : q.toCx = scanCx { c with met := outer })
    (scan : destination depth q n t e = .ok ())
    (read : c.tyAtRec c.unit e.sp = some src)
    (layout : lay c.st layDepth t = some σ)
    (child : ∀ k, n = k+2 → expected depth q (k+1) e = .ok () →
      ∃ a, trAt (k+1) .empty Γ c σ e = .ok a) :
    ∃ a, trDest n .empty Γ c t σ e = .ok a := by
  have pass := BodyRecords.destinationExpected scan
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := by
    have room : n-1 ≠ 0 := by
      intro exhausted
      obtain ⟨_,err⟩ := BodyLimits.Failure.expectedZero (d := depth) (c := q) (e := e)
      rw [exhausted,err] at pass
      contradiction
    exact ⟨n-2,by omega⟩
  obtain ⟨a,atTy⟩ := child k rfl pass
  rw [trDest]
  by_cases met : (c.wantAtRec c.unit e.sp).isSome
  · simp only [met,↓reduceIte,atTy]; exact ⟨_,rfl⟩
  have plain : c.wantAtRec c.unit e.sp = none := by
    cases h : c.wantAtRec c.unit e.sp <;> simp_all only [Option.isSome_some,not_true_eq_false]
  simp only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  by_cases nested : natNested t
  · have conversion : BodyLimits.conversion q e.sp 64 src t = .ok () := by
      rw [BodyLimits.Failure.destinationRun] at scan
      have typed : BodyLimits.typed q e.sp = some src := by rw [same]; exact read
      have noWant : q.wantAtRec q.unit e.sp = none := by rw [same]; exact plain
      simp only [nested,noWant,Option.isNone_none,Bool.and_self,typed,↓reduceIte] at scan
      exact (BodyLimits.splitRun scan).choose_spec.1
    obtain ⟨term,ok⟩ := Destination.natMeetTerm conversion layout a
    exact ⟨term,by simp [nested,read,atTy,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]⟩
  by_cases scalar : t == .nat
  · cases eq_of_beq scalar
    change some Ty.int = some σ at layout
    cases layout
    obtain ⟨term,ok⟩ := BodyExpr.toNatTerm (c.temp "n") a
    exact ⟨term,by simp [natNested,natDest,atTy,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]⟩
  exact ⟨a,by simp [nested,natDest,scalar,atTy,Bind.bind,Except.bind,pure,Except.pure]⟩

/-- Ordinary scalar definitions which need no recursive value. The
integer case excludes a fixed-width read at the assignment site. -/
inductive DirectDefinition (c : Cx) : SExpr → Ty → Prop where
  | boolean {s flag} :
      DirectDefinition c (.mk (.bool flag) s) .bool
  | integer {s i}
      (ordinary : BodyExpr.NumericRead c s .int) :
      DirectDefinition c (.mk (.int i) s) .int
  | negative {s i pos}
      (ordinary : BodyExpr.NumericRead c s .int) :
      DirectDefinition c (.mk (.unary .neg (.mk (.int i) pos)) s) .int
  | suffixed {s raw sign width}
      (digits : BodyExpr.NumericRead c s (.bv sign width)) :
      DirectDefinition c (.mk (.bitVec raw) s) (.bv sign width)

/-- The ordinary Boolean case needs only its syntax. Recover the
source layout from the actual assignment before using the conversion. -/
theorem DirectDefinition.source (direct : DirectDefinition c e σ)
    {w z v} (run : (Check.exprAt d e w).run b = .ok (v,z))
    (read : c.tyAtRec c.unit e.sp = some src) (ok : Check.compatible src v.ty = true) :
    BodyExpr.NumericRead c e.sp σ := by
  cases direct with
  | integer numeric | negative numeric | suffixed numeric => exact numeric
  | boolean =>
    obtain ⟨i,raw,mid,_,trace⟩ := BodyExpr.traceExpr run
    have checked := trace.body
    have layout : lay c.st layDepth src = lay c.st layDepth raw.ty :=
      (BodyExpr.compatibleLayout ok).trans trace.intrinsicLayout.symm
    cases i with
    | zero => rw [Check.exprBodyAt] at checked; contradiction
    | succ i =>
      rw [Check.exprBodyAt.eq_def] at checked
      simp only [Expr.k] at checked
      cases checked
      exact Option.bind_eq_some_iff.mpr ⟨_,read,layout⟩

theorem DirectDefinition.term (direct : DirectDefinition c e σ)
    {outer : Option (Nat × Nat × Nat)} (same : q.toCx = scanCx { c with met := outer })
    (read : c.tyAtRec c.unit e.sp = some src) (pass : expected depth q (n+1) e = .ok ())
    (target : ∀ dst, c.wantAtRec c.unit e.sp = some dst → lay c.st layDepth dst = some σ) :
    ∃ a, trAt (n+1) .empty Γ c σ e = .ok a := by
  have regular : BodyLimits.Failure.immediate q e = false := by
    rw [same]
    cases direct with
    | boolean | suffixed =>
      simp only [BodyLimits.Failure.immediate,Expr.k]; split <;> first | rfl | contradiction
    | @integer s i ordinary | @negative s i _ ordinary =>
      simp only [BodyLimits.Failure.immediate,Expr.k,Expr.sp]
      split <;> first | rfl | contradiction | skip
      · rename_i hit _
        change c.tyAtRec c.unit s = some _ at hit
        obtain ⟨t,read,ly⟩ := Option.bind_eq_some_iff.mp ordinary
        obtain ⟨_,_,impossible⟩ := BodyExpr.bitsLayout ly (Option.some.inj (read.symm.trans hit))
        contradiction
  rw [BodyLimits.Failure.expectedSucc,regular] at pass
  cases depth with
  | zero => contradiction
  | succ depth =>
    have room := (BodyLimits.Failure.valueSite pass).2
    rw [same] at room
    change BodyLimits.Failure.charge c e.sp < n at room
    apply (BodyExpr.readyOfValue ?_ ?_).2
    · cases direct <;> simp [Expr.k]
    · refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
      intro j m enough _ skip
      change n - BodyLimits.Failure.charge c e.sp ≤ j at enough
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      change c.wantAtRec c.unit e.sp = none ∨ m = some (c.unit,e.sp.lo,e.sp.hi) at skip
      let inner := { c with met := m }
      have bypass : inner.wantAtRec inner.unit e.sp = none ∨
          (∃ dst, inner.wantAtRec inner.unit e.sp = some dst ∧
            (inner.met != some (inner.unit,e.sp.lo,e.sp.hi)) = false) := by
        rcases skip with plain | rfl
        · exact .inl plain
        cases h : inner.wantAtRec inner.unit e.sp with
        | none => exact .inl rfl
        | some dst => exact .inr ⟨dst,rfl,by simp [inner]⟩
      change ∃ a, tr (i+1) .empty Γ inner e = .ok ⟨σ,a⟩
      cases direct with
      | boolean =>
        simp only [Expr.sp] at bypass
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
          simp only [tr, *, Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
      | @suffixed s raw sign width numeric =>
        have digits : bvAt inner s = some (sign,width) := by
          change bvAt c s = _
          unfold BodyExpr.NumericRead at numeric
          rw [bvAt,numeric]
        have leaf : RhsLeaf (.mk (.bitVec raw) s) := .inr ⟨_,rfl⟩
        have valid := (leaf.visited (depth := depth) same pass).2.2
        obtain ⟨_,parsed⟩ := BodyExpr.parsedMagnitude (c := inner) digits valid
        simp only [Expr.sp] at bypass
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
          simp only [tr, *, Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
      | @integer s _ ordinary | @negative s _ _ ordinary =>
        have digits : bvAt inner s = none := by
          unfold BodyExpr.NumericRead at ordinary
          change bvAt c s = none
          rw [bvAt,ordinary]
        simp only [Expr.sp] at bypass
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
          simp only [tr, *, Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩

/-- The expected-type visit can consume the last unit of fuel on
a fixed-width literal. Both the positive operand and signed result
must fit, including the minimum signed value. -/
def ImmediateDefinition (a : ScanCx) (value : SExpr) (τ : Ty) : Prop :=
  BodyLimits.Failure.immediate a value = true ∧ BodyExpr.NumericRead a value.sp τ

theorem ImmediateDefinition.term (direct : ImmediateDefinition q e σ)
    (pass : expected depth q (n+1) e = .ok ()) :
    ∃ a, trAt (n+1) .empty Γ c σ e = .ok a := by
  obtain ⟨hit,numeric⟩ := direct
  rw [BodyLimits.Failure.expectedSucc,ite_eq_left hit] at pass
  obtain ⟨_,_,check⟩ := BodyLimits.splitRun pass
  have valid : BodyLimits.validLiteral q e.sp e.k = true := by
    change BodyLimits.literalCheck q e.sp e.k = .ok () at check
    cases ok : BodyLimits.validLiteral q e.sp e.k with
    | false => rw [BodyLimits.literalCheck,ok] at check; contradiction
    | true => rfl
  obtain ⟨t,read,layout⟩ := Option.bind_eq_some_iff.mp numeric
  have bits : ∃ signed width, t = .bv signed width := by
    unfold BodyLimits.Failure.immediate at hit
    split at hit
    · rename_i site _
      exact ⟨_,_,Option.some.inj (read.symm.trans site)⟩
    · rename_i site _
      exact ⟨_,_,Option.some.inj (read.symm.trans site)⟩
    · contradiction
  obtain ⟨_,_,ty⟩ := bits
  obtain ⟨sign,width,rfl⟩ := BodyExpr.bitsLayout layout ty
  obtain ⟨kind,sp⟩ := e
  have lit : BodyExpr.BVLiteral (.bv sign width) (.mk kind sp) := by
    simp only [BodyLimits.Failure.immediate,Expr.k] at hit
    split at hit <;> first | contradiction | exact .pos | exact .neg
  apply lit.argument
  unfold BodyExpr.NumericRead at numeric
  cases lit <;> simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,
    Expr.k,numeric,Bool.and_eq_true,Bool.false_eq_true,↓reduceIte] at valid <;> exact valid

/-- Resolution belongs to the inner path. The source type is recorded at
the outer expression span in the unit of the supplying definition. -/
structure ConstantLink (c : Cx) (p : _root_.Surface.Path) (s : Span) (σ : Ty) : Prop where
  hit : ∃ key, c.resAtRec c.unit p.span = some (.const key)
  source : BodyExpr.NumericRead c s σ

theorem pathScan (pass : expected depth q (n+1) (.mk (.path p) s) = .ok ()) :
    BodyLimits.Failure.visit depth q n (.value (.mk (.path p) s)) = .ok () := by
  have off : BodyLimits.Failure.immediate q (.mk (.path p) s) = false := by
    simp only [BodyLimits.Failure.immediate,Expr.k]
    split <;> first | rfl | contradiction
  rw [BodyLimits.Failure.expectedSucc,off] at pass
  exact pass

/-- A path consumes the expected-type step, any conversion, the
expression and the name. An inherited marker can only add room. -/
theorem ConstantLink.term (link : ConstantLink c p s σ)
    (same : q.toCx = scanCx c)
    (pass : expected (depth+1) q (n+1) (.mk (.path p) s) = .ok ())
    (target : ∀ dst, c.wantAtRec c.unit s = some dst → lay c.st layDepth dst = some σ)
    (child : ConstantChild depth c Γ (valueMarker c s mark)
      (n-BodyLimits.Failure.charge c s-2) p s σ) :
    ∃ a, trAt (n+1) .empty Γ { c with met := mark } σ (.mk (.path p) s) = .ok a := by
  have seen := pathScan pass
  obtain ⟨room,_⟩ := visited .plain seen
  rw [same] at room
  change 1 < n - BodyLimits.Failure.charge c s at room
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp link.source
  apply (BodyExpr.readyOfValue (by simp [Expr.k]) ?_).2
  refine visitedValue same seen read target ?_
  intro j inner enough marker skip
  change n - BodyLimits.Failure.charge c s ≤ j at enough
  simp only [Expr.sp] at marker skip
  subst inner
  rw [show j = j-2+1+1 by omega,unwrapped .simple skip]
  obtain ⟨key,hit⟩ := link.hit
  exact constantVisit hit same seen (by omega) link.source child

/-- Follow each recorded constant edge at the smaller scan depth.
Only a terminal expression outside the literal cases needs an
expected-type translation. Keep the actual assignment recording
and visit as premises for that translation. -/
def DefinitionWork (depth : Nat) (c : Cx) (Γ : TyEnv) (mark : Option (Nat × Nat × Nat))
    (n : Nat) (p : _root_.Surface.Path) (s : Span) (σ : Ty) : Prop :=
  ∀ {q : ScanCx} {key item value t k}, q.toCx = scanCx c →
    c.resAtRec c.unit p.span = some (.const key) → c.consts.contains key = false →
    c.st.consts.get? key = some item → item.value = some value →
    c.tyAtRec c.unit s = some t → lay c.st layDepth t = some σ →
    n = k+2 → BodyLayout.ValueRecording (home q key item) value →
    expected depth (home q key item) (k+1) value = .ok () →
    let own := Picks.constantCx { c with met := mark } key item.valueUnit
    ¬ ImmediateDefinition (home q key item) value σ →
    ¬ DirectDefinition own value σ →
    let base := Picks.constantCx c key item.valueUnit
    ((¬ ∃ path sp, value = .mk (.path path) sp ∧ ConstantLink base path sp σ) →
      ∃ a, trAt (k+1) .empty Γ own σ value = .ok a) ∧
    ∀ path sp, value = .mk (.path path) sp → ConstantLink base path sp σ →
      match depth with
      | 0 => True
      | i+1 => DefinitionWork i base Γ (valueMarker base sp mark)
          (k - BodyLimits.Failure.charge base sp - 2) path sp σ
termination_by structural depth

theorem definitionChild {rs : BodyLimits.RequestRoots st} {tail step xs fuel}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs step d b xs tail fuel Γ c)
    (work : DefinitionWork depth c Γ mark n p s σ) :
    ConstantChild depth c Γ mark n p s σ := by
  obtain ⟨_,_,checked⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory checked
  obtain ⟨phase⟩ := phases history
  obtain ⟨_,block,caller,owner⟩ := here.path.definitionCaller history selected
  have state := here.finalState
  clear here
  induction depth using Nat.strongRecOn generalizing c mark n p s with
  | ind depth ih =>
    intro q key item value t same hit free found assigned slot layout scan
    have table := found
    rw [state] at table
    obtain ⟨assignment⟩ := BodyLayout.ConstantRows.committed phase table assigned
    let own := Picks.constantCx { c with met := mark } key item.valueUnit
    have eq : (home q key item).toCx = scanCx { own with met := c.met } := by
      unfold home
      simp only [same]
      rfl
    obtain ⟨src,read,ok⟩ := assignment.finalTyped selected assigned caller
      (c := own) state owner rfl
    refine definitionDest eq scan read layout ?_
    intro k length pass
    have site := expectedSite pass
    rw [eq] at site
    have target := definitionTarget (σ := σ) (c := scanCx { own with met := c.met })
      assignment selected assigned caller state owner rfl site
    by_cases bits : ImmediateDefinition (home q key item) value σ
    · exact bits.term pass
    by_cases direct : DirectDefinition own value σ
    · exact direct.term eq read pass (target (direct.source (d := checkDepth) assignment.run read ok))
    have record : BodyLayout.ValueRecording (home q key item) value := by
      apply assignment.recording selected assigned caller
      · rw [eq]; exact state
      · rw [eq]; exact owner
      · rfl
    rw [DefinitionWork] at work
    obtain ⟨terminal,next⟩ :=
      work same hit free found assigned slot layout length record pass bits direct
    let base := Picks.constantCx c key item.valueUnit
    by_cases nested : ∃ path sp, value = .mk (.path path) sp ∧ ConstantLink base path sp σ
    case neg => exact terminal nested
    obtain ⟨path,sp,rfl,link⟩ := nested
    specialize next path sp rfl link
    cases depth with
    | zero => exact nomatch pathScan pass
    | succ i =>
      exact link.term (mark := mark) eq pass (target link.source)
        (ih i (Nat.lt_succ_self i) (c := base) next owner state)

end Paths
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
