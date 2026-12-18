import Pipeline.Surface.Tr.Whole.Records.BodySlotCommitted
import Pipeline.Surface.Tr.Whole.Records.BodyStatementVisit
import Pipeline.Surface.Tr.Whole.Records.BodyCompound
import Pipeline.Surface.Tr.Whole.Records.BodyActionControl

/-! F0019, #440. Follow the failing job across action calls, argument
conversions and block tails. Separate evidence for rejection from the
remaining visits, which must retain the exact failure. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx Job roots stmtCost directValue typed splitRun)
open BodyLimits.Failure (visit suffix expected immediate destination destinationRun)

def jobSpan : Job → Span
  | .value x | .action x => x.sp
  | .block _ (.mk _ _ sp) => sp

/-- A structural edge is independent of the scanner result. Crossing
a call changes the recording owner but preserves the checked state. -/
inductive ChildEdge : Nat → Child → Nat → Child → Prop where
  | call (edge : DispatchChild c n e child) :
      ChildEdge (d+1) (.job c (n+1) (.action e)) d child
  | control (edge : ControlChild c n e child) :
      ChildEdge (d+1) (.job c (n+1) (.action e)) d child
  | branch (edge : BranchChild c (valueBudget c n s) k child) :
      ChildEdge (d+1) (.job c n (.value (.mk k s))) d child
  | entry {a : CollectionLiteral} (edge : CollectionLiteral.Entry c (valueBudget c n s) a child) :
      ChildEdge (d+1) (.job c n (.value (.mk a.kind s))) d child
  | operand (form : ValueOperands.Form k) (edge : ValueOperands.Edge c
      (ValueOperands.plan c (valueBudget c n s) k) child) :
      ChildEdge (d+1) (.job c n (.value (.mk k s))) d child
  | member (edge : MemberVisit.Edge c (valueBudget c n s - 1) x (MemberVisit.right c x y) child) :
      ChildEdge (d+1) (.job c n (.value (.mk (.binary .in_ x y) s))) d child
  | path (form : PathVisit.Form k pos) (edge : PathVisit.Edge c (valueBudget c n s) s pos child) :
      ChildEdge (d+1) (.job c n (.value (.mk k s))) d child
  | record (edge : RecordVisit.Edge c (valueBudget c n s) s path rows base child) :
      ChildEdge (d+1) (.job c n (.value (.mk (.struct path args rows base) s))) d child
  | compound (form : CompoundForm k) (need : (Requirements.forValue c n s k).needs child)
      (same : child.state = c.st) :
      ChildEdge (d+1) (.job c n (.value (.mk k s))) d child
  | returned {e : Expr} (plain : directValue e.k = true) :
      ChildEdge (d+1) (.job c (n+1) (.action e)) d (.job c n (.value e))
  | statement (plan : Requirements.StatementPlan c (n+1 - (before.map (stmtCost mode)).sum) mode x req)
      (need : req.needs child) (same : child.state = c.st) :
      ChildEdge (d+1) (.job c (n+1) (.block mode (.mk (before ++ x :: after) y sp))) d child
  | tail : ChildEdge (d+1) (.job c (n+1) (.block step (.mk xs e s))) d
      (.job c (n+1 - (xs.map (stmtCost step)).sum - 1) (if step then .action e else .value e))
  | argument : ChildEdge d (.argument c n ty e) d (.expected c (n-1) e)
  | expected {c : ScanCx} {e : Expr} (slow : immediate c e = false) :
      ChildEdge d (.expected c (n+1) e) d (.job c n (.value e))

/-- Only local facts are needed at the end of a path. -/
inductive ChildFault : Nat → Child → Cx → Span → BodyLimits.Tag → Prop where
  | depth : ChildFault 0 (.job c n j) c (jobSpan j) .bodyFuel
  | block : ChildFault (d+1) (.job c 0 (.block step (.mk xs e s))) c s .bodyFuel
  | action : ChildFault (d+1) (.job c 0 (.action e)) c e.sp .bodyFuel
  | control (why : ControlFault c n e s t) : ChildFault (d+1) (.job c (n+1) (.action e)) c s t
  | dispatch {c : ScanCx} (why : DispatchIssue c n e s t) :
      ChildFault (d+1) (.job c (n+1) (.action e)) c s t
  | value {c : ScanCx} (why : ValueLimit c n e t) : ChildFault (d+1) (.job c n (.value e)) c e.sp t
  | branch (why : BranchIssue c (valueBudget c n s) k z (.limit t)) :
      ChildFault (d+1) (.job c n (.value (.mk k s))) c z t
  | literal {a : CollectionLiteral} (why : CollectionLiteral.Issue c s (valueBudget c n s) a (.limit t)) :
      ChildFault (d+1) (.job c n (.value (.mk a.kind s))) c s t
  | operand (form : ValueOperands.Form k) (why : ValueOperands.Fault c s
      (ValueOperands.plan c (valueBudget c n s) k) t) :
      ChildFault (d+1) (.job c n (.value (.mk k s))) c s t
  | member (why : MemberVisit.Fault c (valueBudget c n s - 1) (MemberVisit.right c x y) z t) :
      ChildFault (d+1) (.job c n (.value (.mk (.binary .in_ x y) s))) c z t
  | path (form : PathVisit.Form k pos) (why : PathVisit.Issue c (valueBudget c n s) s pos z (.limit t)) :
      ChildFault (d+1) (.job c n (.value (.mk k s))) c z t
  | record (why : RecordVisit.Issue c (valueBudget c n s) s path rows base z (.limit t)) :
      ChildFault (d+1) (.job c n (.value (.mk (.struct path args rows base) s))) c z t
  | compound {c : ScanCx} (form : CompoundForm k)
      (why : (Requirements.forValue c n s k).issue z (.limit t)) :
      ChildFault (d+1) (.job c n (.value (.mk k s))) c z t
  | inlineReturn {c a : ScanCx} {e : Expr} (form : CompoundForm k)
      (same : a.st = c.st) (item : c.st.fnDefs.get? a.key = some (fn,a.unit))
      (sig : c.st.callables.get? a.key = some (.fn ps r))
      (body : fn.body = .mk ss e sp)
      (edge : (Requirements.forValue c n s k).needs (.job a fuel (.block false fn.body)))
      (raw : a.wantAtRec a.unit e.sp = none) (nested : natNested r = true)
      (read : typed a e.sp = some src) (path : Comparison 64 src r)
      (why : (Requirements.forValue c n s k).issue e.sp (.limit .natDepth)) :
      ChildFault (d+1) (.job c n (.value (.mk k s))) a e.sp .natDepth
  | statement {c : ScanCx}
      (plan : Requirements.StatementPlan c (n+1 - (before.map (stmtCost mode)).sum) mode x req)
      (why : req.issue z (.limit t)) :
      ChildFault (d+1) (.job c (n+1) (.block mode (.mk (before ++ x :: after) y sp))) c z t
  | conversion {c : ScanCx} {e : Expr} (nested : natNested ty = true)
      (raw : (c.wantAtRec c.unit e.sp).isNone = true)
      (read : typed c e.sp = some src) (why : Comparison 64 src ty) :
      ChildFault d (.argument c n ty e) c e.sp .natDepth
  | spent : ChildFault d (.expected c 0 e) c e.sp .bodyFuel
  | direct {c : ScanCx} {e : Expr} (fast : immediate c e = true)
      (why : ImmediateLimit c e t) :
      ChildFault d (.expected c (n+1) e) c e.sp t

inductive ChildPath : Nat → Child → Nat → Child → Prop where
  | here : ChildPath i x i x
  | down (edge : ChildEdge i x mid y) (rest : ChildPath mid y l z) : ChildPath i x l z

/-- The remaining work at the end of a path. A call cannot stop at
another call, a block tail, or an unchecked argument destination. -/
inductive Frontier (err : Problem) : Nat → Child → Prop where
  | missing {cx : ScanCx} (kind : err.kind = .missingRecord) (loc : Located cx z err)
      (why : BranchIssue cx (valueBudget cx fuel s) k z .missingRecord) :
      Frontier err (i+1) (.job cx fuel (.value (.mk k s)))
  | emptyType {cx : ScanCx} {a : CollectionLiteral} (kind : err.kind = .missingRecord)
      (loc : Located cx s err) (why : CollectionLiteral.Issue cx s (valueBudget cx fuel s) a .missingRecord) :
      Frontier err (i+1) (.job cx fuel (.value (.mk a.kind s)))
  | path {cx : ScanCx} (form : PathVisit.Form k pos) (kind : err.kind = .missingRecord)
      (loc : Located cx z err) (why : PathVisit.Issue cx (valueBudget cx fuel s) s pos z .missingRecord) :
      Frontier err (i+1) (.job cx fuel (.value (.mk k s)))
  | record {cx : ScanCx} (kind : err.kind = .missingRecord) (loc : Located cx z err)
      (why : RecordVisit.Issue cx (valueBudget cx fuel s) s path rows base z .missingRecord) :
      Frontier err (i+1) (.job cx fuel (.value (.mk (.struct path args rows base) s)))
  | nonValue {cx : ScanCx} (form : NonValue k) (kind : err.kind = .missingRecord)
      (loc : Located cx s err) : Frontier err (i+1) (.job cx fuel (.value (.mk k s)))
  | compound {cx : ScanCx} (form : CompoundForm k) (kind : err.kind = .missingRecord)
      (loc : Located cx z err) (why : (Requirements.forValue cx fuel s k).issue z .missingRecord) :
      Frontier err (i+1) (.job cx fuel (.value (.mk k s)))
  | action (more : ControlRest cx fuel err x) :
      Frontier err (i+1) (.job cx (fuel+1) (.action x))
  | statement {cx : ScanCx} (kind : err.kind = .missingRecord) (loc : Located cx z err)
      (plan : Requirements.StatementPlan cx (fuel+1 - (before.map (stmtCost mode)).sum) mode x req)
      (why : req.issue z .missingRecord)
      (prior : Cleared i cx (fuel+1) mode before)
      (stop : Stops i cx (fuel+1 - (before.map (stmtCost mode)).sum) mode x err) :
      Frontier err (i+1) (.job cx (fuel+1) (.block mode (.mk (before ++ x :: after) y sp)))

theorem Frontier.missingRecord {err : Problem} {i child} (more : Frontier err i child) :
    err.kind = .missingRecord := by
  cases more with
  | action more => exact more.missingRecord
  | _ => assumption

def ChildLimit (depth : Nat) (source : Child) (owner : Cx) (loc : Span) (t : BodyLimits.Tag) :=
  ∃ i leaf, ChildPath depth source i leaf ∧ ChildFault i leaf owner loc t

def ChildRest (depth : Nat) (source : Child) (err : Problem) :=
  ∃ i leaf, ChildPath depth source i leaf ∧ Frontier err i leaf ∧ Child.run i leaf = .error err

theorem ChildRest.missingRecord {err : Problem} {i child} (rest : ChildRest i child err) :
    err.kind = .missingRecord := by
  obtain ⟨_,_,_,more,_⟩ := rest
  exact more.missingRecord

variable {g : Graph} {m : String} {p : Problem} {c : ScanCx} {n d : Nat}
  {e : Expr} {tag : BodyLimits.Tag} {step : Bool} {s : Span} {a : Cx}
  {child : Child} {j : Job} {xs : List Stmt} {ty : Check.Ty}
variable {k : Nat} {next : Child}

theorem depthZero : visit 0 c n j =
    .error ⟨.limit .bodyFuel,c.unit,c.key,jobSpan j,"body depth"⟩ := by
  cases j with
  | block b blk => cases blk; rfl
  | _ => rfl

theorem blockZero : ∃ detail, visit (d+1) c 0 (.block step (.mk xs e s)) =
    .error ⟨.limit .bodyFuel,c.unit,c.key,s,detail⟩ := ⟨_,rfl⟩

theorem blockSucc : visit (d+1) c (n+1) (.block step (.mk xs e s)) =
    suffix d c (n+1) step xs e := by rfl

private theorem expectedPass (ok : destination d c n ty e = .ok ()) :
    expected d c (n-1) e = .ok () := by
  rw [destinationRun] at ok
  split at ok
  · split at ok
    · exact (splitRun ok).choose_spec.2
    exact ok
  exact ok

theorem ChildEdge.passes (edge : ChildEdge d child k next) (ok : child.run d = .ok ()) :
    next.run k = .ok () := by
  cases edge with
  | call edge => exact edge.passes ok
  | control edge => exact edge.passes ok
  | branch edge => exact edge.passes ok
  | entry edge => exact edge.passes ok
  | member edge => exact edge.passes ok
  | record edge => exact edge.passes ok
  | compound form need _ => exact (Requirements.passed form ok).2 _ need
  | path form edge => exact edge.passes form ok
  | operand form edge => exact edge.passes form ok
  | returned plain =>
    simp only [Child.run,BodyLimits.Failure.direct plain] at ok
    exact ok
  | statement plan need _ =>
    simp only [Child.run,blockSucc] at ok
    exact (plan.passed (suffixAfter ok)).2 _ need
  | tail =>
    simp only [Child.run,blockSucc] at ok
    exact suffixTail ok
  | argument => exact expectedPass ok
  | expected slow =>
    simp only [Child.run,BodyLimits.Failure.expectedSucc,slow,Bool.false_eq_true,↓reduceIte] at ok
    exact ok

theorem ChildEdge.state (edge : ChildEdge d child k next) : next.state = child.state := by
  cases edge with
  | call edge => exact edge.state
  | entry edge => exact edge.state
  | member edge => exact edge.state
  | record edge => exact edge.state
  | compound _ _ same | statement _ _ same => exact same
  | path _ edge => exact edge.state
  | operand _ edge => exact edge.state
  | branch edge => cases edge <;> rfl
  | control edge =>
    cases edge <;> try rfl
    case pick child => cases child <;> rfl
  | _ => rfl

theorem ChildFault.rejects (why : ChildFault d child a s tag) : child.run d ≠ .ok () := by
  intro ok
  cases why with
  | depth => simp only [Child.run,depthZero] at ok; contradiction
  | block =>
    simp only [Child.run] at ok
    exact nomatch (ok.symm.trans blockZero.choose_spec)
  | action =>
    simp only [Child.run] at ok
    exact nomatch (ok.symm.trans BodyLimits.Failure.actionZero.choose_spec)
  | control why => exact why.rejects ok
  | branch why => exact why.rejects ok
  | literal why => exact why.rejects ok
  | member why => exact why.rejects ok
  | record why => exact why.rejects ok
  | compound form why | inlineReturn form _ _ _ _ _ _ _ _ _ why =>
    exact (Requirements.passed form ok).1 _ _ why
  | path form why => exact why.rejects form ok
  | operand form why => exact why.rejects form ok
  | dispatch why => exact why.rejects ok
  | value why => exact why.rejects ok
  | statement plan why =>
    simp only [Child.run,blockSucc] at ok
    exact (plan.passed (suffixAfter ok)).1 _ _ why
  | conversion nested raw read why =>
    simp only [Child.run,destinationRun,nested,raw,read,Bool.and_self,↓reduceIte] at ok
    exact why.rejects (splitRun ok).choose_spec.1
  | spent =>
    simp only [Child.run] at ok
    exact nomatch (ok.symm.trans BodyLimits.Failure.expectedZero.choose_spec)
  | direct fast why =>
    simp only [Child.run,BodyLimits.Failure.expectedSucc,fast,↓reduceIte] at ok
    exact why.rejects ok

theorem ChildPath.passes (path : ChildPath d child k next) (ok : child.run d = .ok ()) :
    next.run k = .ok () := by
  induction path with
  | here => exact ok
  | down edge _ ih => exact ih (edge.passes ok)

theorem ChildLimit.rejects (why : ChildLimit d child a s tag) : child.run d ≠ .ok () := by
  obtain ⟨_,_,path,fault⟩ := why
  exact fun ok => fault.rejects (path.passes ok)

def Classified (depth : Nat) (source : Child) (err : Problem) :=
  (∃ owner loc t, Located owner loc err ∧ err.kind = .limit t ∧ ChildLimit depth source owner loc t) ∨
    ChildRest depth source err

theorem Classified.up (edge : ChildEdge d child k next) (result : Classified k next p) :
    Classified d child p := by
  rcases result with ⟨_,_,_,loc,eq,_,_,path,why⟩ | ⟨_,_,path,more,bad⟩
  · exact .inl ⟨_,_,_,loc,eq,_,_,.down edge path,why⟩
  exact .inr ⟨_,_,.down edge path,more,bad⟩

private theorem localFault (loc : Located a s p) (eq : p.kind = .limit tag)
    (why : ChildFault d child a s tag) : Classified d child p :=
  .inl ⟨_,_,_,loc,eq,_,_,.here,why⟩

private theorem atExpected (hc : Check.checkModel g m true = .ok c.st)
    (go : ∀ i, visit d c i (.value e) = .error p → Classified d (.job c i (.value e)) p)
    (bad : expected d c n e = .error p) : Classified d (.expected c n e) p := by
  cases n with
  | zero =>
    cases Except.error.inj (bad.symm.trans BodyLimits.Failure.expectedZero.choose_spec)
    exact localFault ⟨rfl,rfl,rfl⟩ rfl .spent
  | succ k =>
    rw [BodyLimits.Failure.expectedSucc] at bad
    split at bad
    · rename_i fast
      obtain ⟨loc,_,eq,why⟩ := immediateFailure hc bad
      exact localFault loc eq (.direct fast why)
    rename_i slow
    exact .up (.expected (Bool.eq_false_iff.mpr slow)) (go k bad)

private theorem argumentFailure (hc : Check.checkModel g m true = .ok c.st)
    (go : ∀ i, visit d c i (.value e) = .error p → Classified d (.job c i (.value e)) p)
    (bad : destination d c n ty e = .error p) : Classified d (.argument c n ty e) p := by
  rw [destinationRun] at bad
  split at bad
  case' isTrue yes =>
    split at bad
    case' h_1 src read =>
      rcases failedBind bad with fail | ⟨_,_,later⟩
      · obtain ⟨loc,eq,why⟩ := conversionFailure fail
        obtain ⟨nested,raw⟩ := (Bool.and_eq_true _ _).mp yes
        exact localFault loc eq (.conversion nested raw read why)
      replace bad := later
  all_goals exact .up .argument (atExpected hc go bad)

private def AtDepth (st : Check.St) (i : Nat) (err : Problem) :=
  ∀ x : Child, x.state = st → x.run i = .error err → Classified i x err

private theorem atDepth {st} (hc : Check.checkModel g m true = .ok st)
    (jobs : ∀ (cx : ScanCx) n j, cx.st = st → visit d cx n j = .error p →
      Classified d (.job cx n j) p) : AtDepth st d p := by
  intro x same bad
  cases x with
  | job => exact jobs _ _ _ same bad
  | expected cx _ x =>
    change cx.st = st at same
    exact atExpected (hc.trans (congrArg Except.ok same.symm))
      (fun i => jobs cx i (.value x) same) bad
  | argument cx _ _ x =>
    change cx.st = st at same
    exact argumentFailure (hc.trans (congrArg Except.ok same.symm))
      (fun i => jobs cx i (.value x) same) bad

open BodyHistory BodyStmt in
private theorem tailSlot {e : Expr} {z b r v xs depth}
    (run : Suffixes depth r e z false v b xs) : SlotInSuffix e z r e false depth b xs := by
  induction xs generalizing b with
  | nil =>
    cases run with
    | value check => exact .result rfl check
  | cons _ _ ih =>
    cases run with
    | cons head _ rest => exact .next head (ih rest)

open BodyHistory BodyStmt in
/-- A nested destination is non-nominal, so its body used the ordinary
checker loop. The final expression slot survives the scope exit and all
later committed visits, independently of scanning success. -/
theorem inlineReturnRecorded {rs} {fn : FnItem} {ps r sp}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (item : c.st.fnDefs.get? c.key = some (fn,c.unit))
    (sig : c.st.callables.get? c.key = some (.fn ps r))
    (body : fn.body = .mk xs e sp) (nested : natNested r = true) :
    ∃ src, typed c e.sp = some src := by
  obtain ⟨w⟩ := checkedHistory hc
  have hit : signature (c.st.callables.get? c.key) = some ⟨ps,false,r⟩ := by rw [sig]; rfl
  obtain ⟨_,q,pos,key⟩ := callableCoverage w selected hit
  have decl := declarationPreservation selected pos
  rw [key] at decl
  obtain ⟨eq,unit⟩ := Prod.mk.inj (Option.some.inj (decl.item.symm.trans item))
  have info := Option.some.inj (decl.callable.symm.trans hit)
  have pure : q.sig.action = false := congrArg Signature.action info
  have nonNominal (id) (nom : q.sig.result = .def_ id) : False := by
    have ret : q.sig.result = r := congrArg Signature.result info
    rw [← ret,nom] at nested
    contradiction
  have ordinary : Slots.OrdinaryLoop q := fun id _ nom => (nonNominal id nom).elim
  rcases traceBlock pos with ⟨_,_,_,b,z,_,_,shape,enter,run,leave⟩ | ⟨_,id,nom,_⟩
  · rw [eq,body] at shape
    cases shape
    have slot : SlotInBlock q e z := by
      refine ⟨_,_,_,_,_,_,_,(congrArg FnItem.body eq).trans body,enter,run,?_,leave⟩
      rw [pure] at run ⊢
      exact tailSlot run
    obtain ⟨cost,localRun⟩ := Slots.fromOrdinarySlot (plainAt pos) ordinary slot
    have keep := Slots.committed selected pos cost localRun
    exact keep.read (keep.survives (c := c.toCx) rfl (keep.unit.trans unit).symm key.symm)
  exact (nonNominal id nom).elim

private theorem nextDepth {st rs} (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs) (go : AtDepth st d p) : AtDepth st (d+1) p := by
  apply atDepth hc
  intro cx n j same bad
  subst st
  cases j with
  | value x =>
    rcases valueFailure hc bad with ⟨loc,t,eq,why⟩ | more
    · exact localFault loc eq (.value why)
    by_cases form : ValueBranch x.k
    · obtain ⟨k,s⟩ := x
      change ValueBranch k at form
      have run := (form.run (s := s) more.clean more.room).symm.trans bad
      rcases branchFailure form run with ⟨_,loc,why⟩ | ⟨_,edge,err⟩
      · rcases why.kinds with miss | ⟨tag,eq⟩
        · rw [miss] at why
          exact .inr ⟨_,_,.here,.missing miss loc why,bad⟩
        rw [eq] at why
        exact localFault loc eq (.branch why)
      have step := ChildEdge.branch (d := d) edge
      exact .up step (go _ step.state err)
    by_cases literal : ∃ a : CollectionLiteral, x.k = a.kind
    · obtain ⟨k,s⟩ := x
      change ∃ a : CollectionLiteral, k = a.kind at literal
      obtain ⟨a,rfl⟩ := literal
      have run := (CollectionLiteral.valueRun (s := s) (a := a) more.clean more.room).symm.trans bad
      rcases CollectionLiteral.failure run with ⟨loc,why⟩ | ⟨_,edge,err⟩
      · rcases why.kinds with miss | ⟨tag,eq⟩
        · rw [miss] at why
          exact .inr ⟨_,_,.here,.emptyType miss loc why,bad⟩
        rw [eq] at why
        exact localFault loc eq (.literal why)
      have step := ChildEdge.entry (d := d) edge
      exact .up step (go _ step.state err)
    by_cases operand : ValueOperands.Form x.k
    · obtain ⟨k,s⟩ := x
      change ValueOperands.Form k at operand
      have run := (operand.run (s := s) more.clean more.room).symm.trans bad
      rcases ValueOperands.failure run with ⟨loc,t,eq,why⟩ | ⟨_,edge,err⟩
      · exact localFault loc eq (.operand operand why)
      exact .up (.operand operand edge) (go _ edge.state err)
    by_cases member : ∃ a b, x.k = .binary .in_ a b
    · obtain ⟨k,s⟩ := x
      change ∃ a b, k = .binary .in_ a b at member
      obtain ⟨a,b,rfl⟩ := member
      have run := (MemberVisit.valueRun (s := s) (x := a) (y := b) more.clean more.room).symm.trans bad
      rcases MemberVisit.failure hc run with ⟨_,_,loc,eq,why⟩ | ⟨_,edge,err⟩
      · exact localFault loc eq (.member why)
      exact .up (.member edge) (go _ edge.state err)
    by_cases path : ∃ pos, PathVisit.Form x.k pos
    · obtain ⟨k,s⟩ := x
      obtain ⟨pos,read⟩ := path
      change PathVisit.Form k pos at read
      have run := (read.run (s := s) more.clean more.room).symm.trans bad
      rcases PathVisit.failure run with ⟨_,loc,why⟩ | ⟨_,edge,err⟩
      · rcases why.kinds with miss | ⟨t,eq⟩
        · rw [miss] at why
          exact .inr ⟨_,_,.here,.path read miss loc why,bad⟩
        rw [eq] at why
        exact localFault loc eq (.path read why)
      exact .up (.path read edge) (go _ edge.state err)
    by_cases record : ∃ p ts fs b, x.k = .struct p ts fs b
    · obtain ⟨k,s⟩ := x
      change ∃ p ts fs b, k = .struct p ts fs b at record
      obtain ⟨p,ts,fs,b,rfl⟩ := record
      have run := (RecordVisit.valueRun (s := s) (path := p) (args := ts) (rows := fs) (base := b)
        more.clean more.room).symm.trans bad
      rcases RecordVisit.failure run with ⟨_,loc,why⟩ | ⟨_,edge,err⟩
      · rcases why.kinds with miss | ⟨t,eq⟩
        · rw [miss] at why
          exact .inr ⟨_,_,.here,.record miss loc why,bad⟩
        rw [eq] at why
        exact localFault loc eq (.record why)
      exact .up (.record edge) (go _ edge.state err)
    rcases remainingValue more.more form literal operand member path record with compound | nonValue
    · obtain ⟨k,s⟩ := x
      change CompoundForm k at compound
      have a := Requirements.valueAccounts (d := d) (s := s) compound more.clean more.room
      rcases a.bad bad with ⟨_,loc,why,kind⟩ | ⟨_,edge,st,err⟩ | ret
      · rcases kind with miss | ⟨_,eq⟩
        · rw [miss] at why
          exact .inr ⟨_,_,.here,.compound compound miss loc why,bad⟩
        rw [eq] at why
        exact localFault loc eq (.compound compound why)
      · exact .up (.compound compound edge st) (go _ st err)
      cases ret with
      | @tail owner _ _ _ _ _ _ _ same item sig body edge raw nested loc why =>
        rcases why with ⟨miss,_⟩ | ⟨_,read,path,issue,eq⟩
        · rw [← same] at item sig
          have checked := hc.trans (congrArg Except.ok same.symm)
          have picked : ∃ rs, roots owner.st = .ok rs := by rw [same]; exact ⟨_,selected⟩
          obtain ⟨_,found⟩ := inlineReturnRecorded (c := owner) checked
            picked.choose_spec item sig body nested
          rw [miss] at found
          contradiction
        exact localFault loc eq
          (.inlineReturn compound same item sig body edge raw nested read path issue)
    obtain ⟨k,s⟩ := x
    change NonValue k at nonValue
    obtain ⟨loc,miss⟩ := nonValue.missing more.clean more.room bad
    exact .inr ⟨_,_,.here,.nonValue nonValue miss loc,bad⟩
  | action x =>
    cases n with
    | zero =>
      cases Except.error.inj (bad.symm.trans BodyLimits.Failure.actionZero.choose_spec)
      exact localFault ⟨rfl,rfl,rfl⟩ rfl .action
    | succ k =>
      cases plain : directValue x.k with
      | true =>
        rw [BodyLimits.Failure.direct plain] at bad
        exact .up (.returned plain) (go _ rfl bad)
      | false =>
        by_cases call : IsCall x
        · obtain ⟨_,_,_,form⟩ := call
          rcases dispatchFailure hc selected form bad with ⟨_,_,loc,eq,why⟩ | more
          · exact localFault loc eq (.dispatch why)
          obtain ⟨_,edge,fail⟩ := more.child form
          exact .up (.call edge) (go _ edge.state fail)
        rcases controlFailure plain call bad with ⟨_,_,loc,eq,why⟩ | ⟨_,edge,fail⟩ | more
        · exact localFault loc eq (.control why)
        · have control := ChildEdge.control (d := d) edge
          exact .up control (go _ control.state fail)
        exact .inr ⟨_,_,.here,.action more,bad⟩
  | block b blk =>
    obtain ⟨ys,y,sp⟩ := blk
    cases n with
    | zero =>
      cases Except.error.inj (bad.symm.trans blockZero.choose_spec)
      exact localFault ⟨rfl,rfl,rfl⟩ rfl .block
    | succ k =>
      have fail := bad
      rw [blockSucc] at fail
      rcases splitSuffix fail with ⟨before,x,after,rfl,prior,stop⟩ | ⟨_,last⟩
      · obtain ⟨req,plan,whereAt⟩ := Requirements.stopAccounts hc stop
        rcases whereAt with ⟨_,loc,why,kind⟩ | ⟨_,edge,st,err⟩
        · rcases kind with miss | ⟨_,eq⟩
          · rw [miss] at why
            exact .inr ⟨_,_,.here,.statement (before := before) (after := after) (fuel := k)
              miss loc plan why prior stop,bad⟩
          rw [eq] at why
          exact localFault loc eq (.statement (before := before) (after := after) (n := k) plan why)
        exact .up (.statement (before := before) (after := after) (n := k) plan edge st) (go _ st err)
      exact .up .tail (go _ rfl last)

/-- At any recursion depth, follow the actual failing child down to
a local limit or a remaining source construct with the original error. -/
theorem childFailure {rs} (hc : Check.checkModel g m true = .ok child.state)
    (selected : roots child.state = .ok rs) (bad : child.run d = .error p) :
    Classified d child p := by
  suffices all : AtDepth child.state d p from all child rfl bad
  clear bad
  induction d with
  | zero =>
    apply atDepth hc
    intro cx n j _ fail
    cases Except.error.inj (fail.symm.trans depthZero)
    exact localFault ⟨rfl,rfl,rfl⟩ rfl .depth
  | succ _ ih => exact nextDepth hc selected ih

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
