import Pipeline.Surface.Tr.Whole.Records.BodyPathWrite
import Pipeline.Surface.Tr.Whole.Records.BodyRecordVisit
import Pipeline.Surface.Tr.Whole.Records.BodyRecordMatchScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueRead
import Pipeline.Surface.Tr.Whole.Records.BodyExprCases

/-! F0019, #440. Recover the scan at the expression reached from a
selected statement. A Nat destination at a let spends two units before
entering the value. Preserve that difference at every child. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open BodyLimits (ScanCx Scanned AtTypeScan splitRun)
open BodyLimits.Failure (visit expected immediate boundKey CallForm)
open ValueScan (scanCx)

variable {c : Cx} {d n : Nat} {e : SExpr} {s : Span}

-- Keep the scan's declaration source when moving between public views.
theorem contextOf (c : Cx) :
    ∃ a : ScanCx, a.toCx = c ∧
      (∀ j k job, visit j a k job = .ok () ↔ Scanned j c k job) ∧
      (∀ j k x, expected j a k x = .ok () ↔ AtTypeScan j c k x) ∧
      (∀ k x w, BodyLimits.Failure.rhs 1000 a k w x = .ok () ↔ BodyLimits.RhsScan c k x w) := by
  refine ⟨_,?_,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  rfl

private theorem expectedValue (scan : AtTypeScan d c (n+1) e)
    (regular : immediate c e = false) : Scanned d c n (.value e) := by
  obtain ⟨a,same,job,atType,_⟩ := contextOf c
  have ok := (atType _ _ _).mpr scan
  rw [BodyLimits.Failure.expectedSucc,same,regular] at ok
  exact (job _ _ _).mp ok

private theorem expectedChild {a : ScanCx}
    (passed : expected d a (n-1) e = .ok ()) (regular : immediate a e = false) :
    ∃ k, n = k+2 ∧ visit d a k (.value e) = .ok () := by
  match n with
  | 0 | 1 =>
    obtain ⟨_,spent⟩ := BodyLimits.Failure.expectedZero (d := d) (c := a) (e := e)
    change expected d a 0 e = .ok () at passed
    rw [spent] at passed
    contradiction
  | k+2 =>
    change expected d a (k+1) e = .ok () at passed
    rw [BodyLimits.Failure.expectedSucc,regular] at passed
    exact ⟨k,rfl,passed⟩

/-- Ordered arms receive an expected-type scan. Outside immediate
literals, the body must pay for both the wrapper and the value. -/
theorem expectedValueStart {a : ScanCx} (passed : expected d a n e = .ok ())
    (regular : immediate a e = false) :
    ∃ j k, d = j+1 ∧ n = k+2 ∧ visit (j+1) a (k+1) (.value e) = .ok () := by
  obtain ⟨m,eq,scan⟩ := expectedChild (n := n+1) (by simpa using passed) regular
  cases d with
  | zero => contradiction
  | succ j =>
    have room := (BodyLimits.Failure.valueSite scan).2
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact ⟨j,k,rfl,by omega,scan⟩

theorem destinationExpected {a : ScanCx} {t : Check.Ty}
    (scan : BodyLimits.Failure.destination d a n t e = .ok ()) :
    expected d a (n-1) e = .ok () := by
  rw [BodyLimits.Failure.destinationRun] at scan
  split at scan
  · split at scan
    · exact (splitRun scan).choose_spec.2
    · exact scan
  · exact scan

theorem destinationValue {a : ScanCx} {t : Check.Ty}
    (scan : BodyLimits.Failure.destination d a n t e = .ok ())
    (regular : immediate a e = false) :
    ∃ k, n = k+2 ∧ visit d a k (.value e) = .ok () :=
  expectedChild (destinationExpected scan) regular

private theorem rhsValue {w : Option Check.Ty} (scan : BodyLimits.RhsScan c n e w)
    (regular : immediate c e = false) :
    ∃ k, (n = k ∨ n = k+2) ∧ Scanned 1000 c k (.value e) := by
  obtain ⟨a,same,job,_,rhs⟩ := contextOf c
  have ok := (rhs _ _ _).mpr scan
  unfold BodyLimits.Failure.rhs at ok
  split at ok
  · split at ok
    · obtain ⟨k,eq,child⟩ := destinationValue ok (by rw [same]; exact regular)
      exact ⟨k,.inr eq,(job _ _ _).mp child⟩
    · exact ⟨n,.inl rfl,(job _ _ _).mp ok⟩
  · exact ⟨n,.inl rfl,(job _ _ _).mp ok⟩

private theorem returnedCall {pos recv args} (form : CallForm e pos recv args)
    (scan : Scanned (d+1) c (n+1) (.action e)) (unbound : boundKey c e = none) :
    Scanned d c n (.value e) := by
  obtain ⟨a,same,job,_⟩ := contextOf c
  have ok := (job _ _ _).mpr scan
  rcases form.dispatch (c := a) (d := d) (n := n) with ⟨_,eq⟩ | ⟨_,_,_,eq⟩
  · rw [eq,same,unbound] at ok
    exact (job _ _ _).mp ok
  · rw [eq] at ok
    contradiction

private theorem returnedValue (scan : Scanned (d+1) c (n+1) (.action e))
    (ordinary : match e.k with
      | .any .. | .block .. | .if_ .. | .match_ .. | .random .. => False
      | _ => True)
    (unbound : boundKey c e = none) : Scanned d c n (.value e) := by
  by_cases direct : BodyLimits.directValue e.k = true
  · obtain ⟨_,eq,child⟩ := scan.stateValue direct
    cases eq
    exact child
  obtain ⟨kind,sp⟩ := e
  cases kind <;> try contradiction
  · exact returnedCall .function scan unbound
  · exact returnedCall .method scan unbound

/-- The callable scanner's actual fuel at a value. A let annotated with
a type mentioning Nat can reserve a destination and an expected type. -/
def LocalScan (c : Cx) (n : Nat) (e : SExpr) : Prop :=
  ∃ d k, (n = k ∨ n = k+2) ∧ Scanned d (scanCx c) k (.value e)

private theorem descend {p : SExpr} {cost : Nat} (parent : LocalScan c (n+cost) p)
    (child : ∀ {j m}, Scanned (j+1) (scanCx c) m (.value p) →
      ∃ k, m = k+cost ∧ Scanned j (scanCx c) k (.value e)) : LocalScan c n e := by
  obtain ⟨j,m,fuel,scan⟩ := parent
  cases j with
  | zero =>
    obtain ⟨a,_,job,_⟩ := contextOf (scanCx c)
    have ok := (job _ _ _).mpr scan
    change BodyLimits.stop a p.sp .bodyFuel "body depth" = Except.ok () at ok
    contradiction
  | succ j =>
    obtain ⟨k,room,passed⟩ := child scan
    exact ⟨j,k,by omega,passed⟩

private theorem free {a : ScanCx} (same : a.toCx = scanCx c)
    (plain : c.wantAtRec c.unit s = none) : BodyLimits.Failure.charge a s = 0 := by
  rw [same]
  change BodyLimits.Failure.charge c s = 0
  simp [BodyLimits.Failure.charge,plain]

private theorem projectionValue
    (passed : AtTypeScan d (scanCx c) (n-1) e) (regular : immediate c e = false) :
    ∃ k, n = k+2 ∧ Scanned d (scanCx c) k (.value e) := by
  obtain ⟨a,same,job,atType,_⟩ := contextOf (scanCx c)
  obtain ⟨k,room,child⟩ := expectedChild ((atType _ _ _).mpr passed) (by rw [same]; exact regular)
  exact ⟨k,room,(job _ _ _).mp child⟩

theorem componentBudget {i pos}
    (scan : Scanned (d+1) (scanCx c) n (.value (.mk (.component e i pos) s)))
    (regular : immediate c e = false) :
    ∃ k, n - BodyLimits.Failure.charge c s = k+2 ∧ Scanned d (scanCx c) k (.value e) := by
  obtain ⟨a,same,job,atType,_⟩ := contextOf (scanCx c)
  have ok := (job _ _ _).mpr scan
  obtain ⟨_,_,rest⟩ := splitRun ok
  obtain ⟨_,_,passed⟩ := splitRun rest
  refine projectionValue ((atType _ _ _).mp ?_) regular
  rw [← show BodyLimits.Failure.charge a s = BodyLimits.Failure.charge c s by rw [same]; rfl]
  exact passed

private theorem componentValue {i pos}
    (scan : Scanned (d+1) (scanCx c) n (.value (.mk (.component e i pos) s)))
    (plain : c.wantAtRec c.unit s = none) (regular : immediate c e = false) :
    ∃ k, n = k+2 ∧ Scanned d (scanCx c) k (.value e) := by
  have child := componentBudget scan regular
  simpa only [BodyLimits.Failure.charge,plain,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,Nat.sub_zero] using child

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

theorem fieldResolution {depth : Nat} {f : Ident}
    (scan : Scanned (depth+1) (scanCx c) n (.value (.mk (.field e f) s))) :
    (∃ a : BodyLimits.ScanCx, a.toCx = scanCx c ∧ BodyLimits.Failure.resolutionClash a f.span = false) ∧
    (∀ {key}, c.resAtRec c.unit f.span = some (.fn key) →
      FieldCall depth c (n - BodyLimits.Failure.charge c s - 1) e f key) ∧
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
  · intro key hit
    have resolved : BodyLimits.resolved a f.span = some (.fn key) := by rw [same]; exact hit
    rw [resolved] at ret
    simp only [_root_.Surface.Expr.k,Option.isSome_some,↓reduceIte] at ret
    cases fallthrough ret
    rw [← show BodyLimits.Failure.charge a s = BodyLimits.Failure.charge c s by rw [same]; rfl]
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

/-- Both the base and the inline body see the budget remaining
after the conversion and the field dispatch. -/
theorem getterBudget {depth : Nat} {f : Ident} {key : String}
    (scan : Scanned depth (scanCx c) n (.value (.mk (.field e f) s)))
    (hit : c.resAtRec c.unit f.span = some (.fn key)) :
    1 < n - BodyLimits.Failure.charge c s ∧
      FieldCall (depth-1) c (n - BodyLimits.Failure.charge c s - 1) e f key := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    have passed := (fieldResolution scan).2.1 hit
    have room := (valueRoom passed.1).2
    exact ⟨by omega,passed⟩

theorem fieldCallScan {depth : Nat} {f : Ident} {key : String}
    (scan : Scanned depth (scanCx c) n (.value (.mk (.field e f) s)))
    (plain : c.wantAtRec c.unit s = none)
    (hit : c.resAtRec c.unit f.span = some (.fn key)) :
    1 < n ∧ FieldCall (depth-1) c (n-1) e f key := by
  simpa [BodyLimits.Failure.charge,plain] using getterBudget scan hit

theorem fieldBudget {f}
    (scan : Scanned (d+1) (scanCx c) n (.value (.mk (.field e f) s)))
    (stored : c.resAtRec c.unit f.span = none)
    (regular : immediate c e = false) :
    ∃ k, n - BodyLimits.Failure.charge c s = k+2 ∧ Scanned d (scanCx c) k (.value e) := by
  obtain ⟨a,same,job,atType,_⟩ := contextOf (scanCx c)
  have ok := (job _ _ _).mpr scan
  obtain ⟨_,_,rest⟩ := splitRun ok
  obtain ⟨_,_,passed⟩ := splitRun rest
  obtain ⟨r,dispatch,passed⟩ := splitRun passed
  obtain ⟨q,read,ret⟩ := splitRun dispatch
  have empty : BodyLimits.resolved a f.span = none := by rw [same]; exact stored
  change BodyLimits.resolution a f.span = .ok q at read
  have eq : q = none := by
    simp only [BodyLimits.resolution,empty,Bind.bind,Except.bind,pure,Except.pure] at read
    repeat' first | contradiction | split at read | (cases read; rfl)
  subst q
  cases ret
  refine projectionValue ((atType _ _ _).mp ?_) regular
  rw [← show BodyLimits.Failure.charge a s = BodyLimits.Failure.charge c s by rw [same]; rfl]
  exact passed

theorem fieldValue {f}
    (scan : Scanned (d+1) (scanCx c) n (.value (.mk (.field e f) s)))
    (plain : c.wantAtRec c.unit s = none) (stored : c.resAtRec c.unit f.span = none)
    (regular : immediate c e = false) :
    ∃ k, n = k+2 ∧ Scanned d (scanCx c) k (.value e) := by
  have child := fieldBudget scan stored regular
  simpa only [BodyLimits.Failure.charge,plain,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,Nat.sub_zero] using child

open BodyLayout in
private theorem spreadValue {p args gs}
    (scan : Scanned (d+1) (scanCx c) n (.value (.mk (.struct p args gs (some e)) s)))
    (plain : c.wantAtRec c.unit s = none) (regular : immediate c e = false) :
    ∃ k, n = k+2 ∧ Scanned d (scanCx c) k (.value e) := by
  obtain ⟨a,same,job,atType,_⟩ := contextOf (scanCx c)
  have passed := RecordVisit.Edge.passes .spread ((job _ _ _).mpr scan)
  refine projectionValue ((atType _ _ _).mp ?_) regular
  rw [← Nat.sub_zero n,← free same plain]
  exact passed

open BodyLayout in
private theorem writtenValue {owner args fs base} {f : Ident}
    (scan : Scanned (d+1) (scanCx c) n
      (.value (.mk (.struct owner args fs base) s)))
    (plain : c.wantAtRec c.unit s = none) (mem : (f,some e) ∈ fs)
    (regular : immediate c e = false) :
    ∃ k, n = k+4 ∧ Scanned d (scanCx c) k (.value e) := by
  obtain ⟨a,same,job,_⟩ := contextOf (scanCx c)
  have ok := (job _ _ _).mpr scan
  obtain ⟨clean,room⟩ := BodyLimits.Failure.valueSite ok
  have passed := ok
  rw [RecordVisit.valueRun (s := s) clean room,RecordVisit.run] at passed
  split at passed <;> try contradiction
  rename_i t read
  split at passed <;> try contradiction
  obtain ⟨decl,found,_⟩ := splitRun passed
  cases hit : decl.find? (·.name == f.text) with
  | none => exact False.elim (RecordVisit.Issue.rejects (.field read found mem (.absent hit)) ok)
  | some g =>
    have dest := RecordVisit.Edge.passes (.field read found mem (.explicit hit)) ok
    obtain ⟨k,eq,child⟩ := destinationValue (d := d) (a := a) (e := e) (t := g.ty)
      (n := valueBudget a n s - 1) dest (by rw [same]; exact regular)
    have no : a.wantAtRec a.unit s = none := by rw [same]; exact plain
    simp [valueBudget,BodyLimits.Failure.charge,no] at eq
    exact ⟨k,by omega,(job _ _ _).mp child⟩

theorem tupleRemaining {xs : List SExpr}
    (scan : Scanned (d+1) (scanCx c) n (.value (.mk (.tuple xs) s))) :
    let budget := n - BodyLimits.Failure.charge c s
    xs.length + 1 < budget ∧ ∀ {e i}, (e,i) ∈ xs.zipIdx →
      ∃ k, budget = k+(2+i) ∧ Scanned d (scanCx c) k (.value e) := by
  obtain ⟨a,same,job,_⟩ := contextOf (scanCx c)
  have ok := (job _ _ _).mpr scan
  obtain ⟨_,_,rest⟩ := splitRun ok
  obtain ⟨_,_,passed⟩ := splitRun rest
  simp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp,Bool.not_true,Bool.and_false,
    Bool.false_eq_true,↓reduceIte] at passed
  have charge : BodyLimits.Failure.charge a s = BodyLimits.Failure.charge c s := by rw [same]; rfl
  dsimp only
  rw [← charge]
  let budget := n - BodyLimits.Failure.charge a s
  obtain ⟨_,loop,last⟩ := splitRun passed
  change BodyLimits.budget a s (budget-1-xs.length) "literal list" = .ok () at last
  change xs.length + 1 < budget ∧ _
  have fits : budget-1-xs.length ≠ 0 := by
    intro h
    rw [h] at last
    contradiction
  refine ⟨by omega,?_⟩
  intro e i mem
  have child := BodyLimits.eachScan
    (f := fun x : SExpr × Nat => visit d a (budget-1-1-x.2) (.value x.1)) loop _ mem
  have idx := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)).choose
  exact ⟨budget-1-1-i,by omega,(job _ _ _).mp child⟩

theorem tupleBudget {xs : List SExpr}
    (scan : Scanned (d+1) (scanCx c) n (.value (.mk (.tuple xs) s)))
    (plain : c.wantAtRec c.unit s = none) :
    xs.length + 1 < n ∧ ∀ {e i}, (e,i) ∈ xs.zipIdx →
      ∃ k, n = k+(2+i) ∧ Scanned d (scanCx c) k (.value e) := by
  simpa [BodyLimits.Failure.charge,plain] using tupleRemaining scan

theorem tuplePosition {xs : List SExpr} {w a : Option Check.Ty}
    {pre rest : List (SExpr × Option Check.Ty)}
    (position : componentChecks xs w = pre ++ (e,a)::rest) : (e,pre.length) ∈ xs.zipIdx := by
  have all : (componentChecks xs w).map Prod.fst = xs := by
    unfold componentChecks
    apply List.map_fst_zip
    split
    · split <;> simp_all
    · simp
  rw [position,List.map_append,List.map_cons] at all
  rw [← all]
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  simp

variable {st b : Check.St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv} {w : Option Check.Ty}

private theorem notImmediate {x : SExpr}
    (other : match x.k with | .int _ | .unary .neg _ => False | _ => True) :
    immediate c x = false := by
  unfold immediate
  split <;> first | rfl | (rename_i _ eq; rw [eq] at other; contradiction)

/-- At ordinary values the selected statement scan follows the checked
path. Only fixed-width immediate literals and bound action calls can
bypass the value visitor. -/
theorem ValuePath.scanned (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs Γ c d b e w n)
    (regular : immediate c e = false) (unbound : boundKey c e = none) :
    LocalScan c n e := by
  induction path with
  | predicate site =>
    unfold LocalScan
    rw [ValueScan.atStatement site.path]
    exact ⟨1000,_,.inl rfl,site.scannedTail selected⟩
  | returned site ordinary _ =>
    unfold LocalScan
    rw [ValueScan.atStatement site.path]
    exact ⟨999,_,.inl rfl,returnedValue (site.scannedTail selected) ordinary unbound⟩
  | @rhs _ _ _ _ _ _ _ _ _ _ m _ _ site _ =>
    unfold LocalScan
    rw [ValueScan.atStatement site.path]
    have root := site.path.scanned selected site.scan
    obtain ⟨_,_,scan,_⟩ := root.ordinary (step := false) (j := m) (by simp) (by simp)
    exact ⟨1000,rhsValue scan regular⟩
  | guard site =>
    unfold LocalScan
    rw [ValueScan.atStatement site.path]
    exact ⟨1000,_,.inl rfl,expectedValue (site.path.scanned selected site.scan).guard regular⟩
  | @scrutinee _ c i b e xs s w n mark fee _ entry ih =>
    change LocalScan c n e
    refine descend (cost := 1+fee) (ih (notImmediate trivial) rfl) ?_
    intro j m scan
    have positive := (valueRoom scan).2
    have paid : fee ≤ m := by cases entry <;> omega
    rw [← Nat.sub_add_cancel paid] at scan
    obtain ⟨_,k,eq,size,child⟩ := entry.matchStart scan
    cases eq
    exact ⟨k+1,by omega,child⟩
  | field _ plain stored ih =>
    exact descend (ih (notImmediate trivial) rfl) (fun scan => fieldValue scan plain stored regular)
  | getter _ plain resolved ih =>
    refine descend (cost := 1) (ih (notImmediate trivial) rfl) ?_
    intro j m scan
    obtain ⟨room,call⟩ := fieldCallScan scan plain resolved
    exact ⟨m-1,by omega,call.1⟩
  | @markedGetter _ c i b e f s w n key dst _ hit resolved ih =>
    change LocalScan c n e
    refine descend (cost := 2) (ih (notImmediate trivial) rfl) ?_
    intro j m scan
    have paid := getterBudget scan resolved
    simp [BodyLimits.Failure.charge,hit] at paid
    exact ⟨m-1-1,by omega,paid.2.1⟩
  | @markedField _ c _ _ e _ _ _ n _ _ hit stored ih =>
    change LocalScan c n e
    refine descend (cost := 3) (ih (notImmediate trivial) rfl) ?_
    intro j m scan
    obtain ⟨k,paid,child⟩ := fieldBudget (c := c) scan stored regular
    simp [BodyLimits.Failure.charge,hit] at paid
    exact ⟨k,by omega,child⟩
  | @markedComponent _ c _ _ e _ _ _ _ n _ _ hit ih =>
    change LocalScan c n e
    refine descend (cost := 3) (ih (notImmediate trivial) rfl) ?_
    intro j m scan
    obtain ⟨k,paid,child⟩ := componentBudget (c := c) scan regular
    simp [BodyLimits.Failure.charge,hit] at paid
    exact ⟨k,by omega,child⟩
  | component _ plain ih =>
    exact descend (ih (notImmediate trivial) rfl) (fun scan => componentValue scan plain regular)
  | spread _ plain _ ih =>
    exact descend (ih (notImmediate trivial) rfl) (fun scan => spreadValue scan plain regular)
  | written _ plain field ih | computed _ plain field _ ih =>
    obtain ⟨_,_,_,rfl,_,_,_,_⟩ := field
    exact descend (ih (notImmediate trivial) rfl)
      (fun scan => writtenValue scan plain (List.mem_append_right _ (.head _)) regular)
  | firstField _ plain _ _ _ ih =>
    exact descend (ih (notImmediate trivial) rfl) (fun scan => writtenValue scan plain (.head _) regular)
  | @element _ c i b xs s w n e a z vs pre rest mark fee _ entry pos _ ih =>
    change LocalScan c n e
    have parent := ih (notImmediate trivial) rfl
    rw [Nat.add_assoc n 2, Nat.add_assoc n] at parent
    refine descend parent ?_
    intro j m scan
    obtain ⟨k,paid,child⟩ := (tupleRemaining scan).2 (tuplePosition pos)
    rw [entry.charge] at paid
    exact ⟨k,by omega,child⟩

/-- For a match neither bypass is possible. Keep the scrutinee's
checker path at the path budget and its scan at the actual value budget. -/
theorem ValuePath.matchScan {xs : Arms} (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs Γ c (d+3) b (.mk (.match_ e xs) s) w n)
    (plain : c.wantAtRec c.unit s = none) :
    ∃ j k, (n = k+2 ∨ n = k+4) ∧
      Scanned (j+1) (scanCx c) (k+2) (.value (.mk (.match_ e xs) s)) ∧
      ValuePath rs Γ c d b e none (n-1) ∧ Scanned j (scanCx c) (k+1) (.value e) := by
  obtain ⟨depth,m,charge,scan⟩ := path.scanned selected (notImmediate trivial) rfl
  obtain ⟨j,k,rfl,rfl,child⟩ := (ValueEntry.plain plain).matchStart scan
  refine ⟨j,k,charge,scan,?_,child⟩
  exact .scrutinee (fee := 0) (mark := c.met) (by rwa [show n - 1 + 1 = n by omega]) (.plain plain)

open _root_.Surface.Check (St V)
variable {mid after : St} {raw result : V} {τ : Ty} {Φ : FnTyEnv} {depth pathFuel : Nat}

theorem Visit.rawLayout (here : Visit rs d b e w raw mid result after n Γ c τ) :
    Front.lay st Front.layDepth raw.ty = some τ := by
  obtain ⟨q,inner,meet⟩ := here.recorded
  obtain ⟨accepts,eq⟩ := BodyExpr.expectedResult meet
  have trace : BodyExpr.Trace d b e w raw mid result after :=
    ⟨here.body,accepts,⟨q,inner,meet,here.effective⟩,by cases w <;> exact eq⟩
  exact trace.intrinsicLayout.trans here.layout

/-- Keep the actual tuple check and index lookup together with
the scan of its operand, before choosing the conversion branch. -/
theorem Visit.componentBranch {j pos}
    (here : Visit rs (d+1) b (.mk (.component e j pos) s) w raw mid result after pathFuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.component e j pos) s))) :
    ∃ v cs k, (Check.exprAt d e none).run b = .ok (v,mid) ∧
      v.ty = .tuple cs ∧ cs[j]? = some raw.ty ∧ c.tyAtRec c.unit e.sp = some v.ty ∧
      n - BodyLimits.Failure.charge c s = k+2 ∧
      Scanned (depth-1) (scanCx c) k (.value e) := by
  obtain ⟨v,cs,run,ty,item⟩ := BodyExpr.componentRun here.body
  have read := here.operandRead selected trivial run (fun slot => slot.component)
  have base := read.trans (congrArg some ty)
  have regular : immediate c e = false := by
    simp only [immediate,BodyLimits.typed,base]
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨k,cost,test⟩ := componentBudget scan regular
    exact ⟨v,cs,k,run,ty,item,read,cost,test⟩

/-- Both branches project the same checked tuple index. The
recursive branch skips the conversion at the marked address. -/
theorem Visit.projectComponent {j pos cs σ k} {mark : Option (Nat × Nat × Nat)}
    (here : Visit rs (d+1) b (.mk (.component e j pos) s) w raw mid result after pathFuel Γ c τ)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (base : c.tyAtRec c.unit e.sp = some (.tuple cs)) (item : cs[j]? = some raw.ty)
    (layout : Front.lay c.st Front.layDepth (.tuple cs) = some σ)
    (child : ∃ term, trAt (k+1) Φ Γ {c with met := mark} σ e = .ok term) :
    ∃ a, tr (k+2) Φ Γ {c with met := mark} (.mk (.component e j pos) s) = .ok ⟨τ,a⟩ := by
  obtain ⟨ts,t,rfl,mapped,slot,field⟩ := BodyExpr.projectionLayout layout item
  rw [here.finalState,here.rawLayout] at field
  cases field
  obtain ⟨term,ok⟩ := child
  rcases skip with plain | rfl
  · exact BodyExpr.componentValue (cx := {c with met := mark}) plain base mapped slot ok
  let cx := {c with met := some (c.unit,s.lo,s.hi)}
  change cx.tyAtRec cx.unit e.sp = some (.tuple cs) at base
  change cs.mapM cx.lay = .ok ts at mapped
  change trAt (k+1) Φ Γ cx _ e = .ok term at ok
  have marked : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx]
  obtain ⟨a,proj⟩ := BodyExpr.fieldAt slot term
  refine ⟨a,?_⟩
  change tr (k+2) Φ Γ cx _ = _
  rw [tr.eq_def]
  simp only [marked,Bool.false_eq_true,↓reduceIte,Cx.checkTy,base,Bind.bind,
    Except.bind,Pure.pure,Except.pure,mapped,ok,proj]
  split <;> rfl

/-- Projection pays once for the value and once for trAt. A recorded
tuple base cannot take the immediate bit-vector shortcut. -/
theorem scannedComponent {j : Nat} {pos : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.component e j pos) s) w raw mid result after pathFuel Γ c τ)
    (fits : n ≤ pathFuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.component e j pos) s)))
    (plain : c.wantAtRec c.unit s = none)
    (child : n-2 < n → ∀ {i p m v σ}, d = i+2 →
      Visit rs i b e none p m v mid (pathFuel-2) Γ c σ →
      Scanned (depth-1) (scanCx c) (n-2) (.value e) →
      BodyExpr.Ready (n-2) Φ Γ c e σ) :
    BodyExpr.Ready n Φ Γ c (.mk (.component e j pos) s) τ := by
  obtain ⟨v,cs,k,run,ty,item,read,cost,test⟩ := here.componentBranch selected scan
  simp only [BodyLimits.Failure.charge,plain,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,Nat.sub_zero] at cost
  subst n
  have base := read.trans (congrArg some ty)
  have path : ValuePath rs Γ c d b e none (pathFuel-2) :=
    .component (j := j) (pos := pos) (s := s) (w := w)
      (by rw [Nat.sub_add_cancel (by omega : 2 ≤ pathFuel)]; exact here.path) plain
  obtain ⟨i,p,m,σ,eq,sub⟩ := here.operand path run (by rw [Cx.checkTy,read]; rfl) test
  have layout : Front.lay c.st Front.layDepth (.tuple cs) = some σ := by
    rw [here.finalState,← ty]; exact sub.layout
  exact BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
    (here.projectComponent (mark := c.met) (.inl plain) base item layout
      (child (by omega) eq sub test).2)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
