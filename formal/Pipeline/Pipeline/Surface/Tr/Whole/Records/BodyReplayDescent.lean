import Pipeline.Surface.Tr.Whole.Records.BodyActionChoice
import Pipeline.Surface.Tr.Whole.Records.BodyCalleeDescent

/-! F0019, #440. Descend through any number of repeated expression
visits, including those that return to a single committed visit.
Every change of caller or of range writer retains its own history. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory (History At)
open BodyLimits (ScanCx Problem roots)
open StatementSlot

variable {g : Graph} {m : String} {st : Check.St} {rs : BodyLimits.RequestRoots st}
  {c : ScanCx} {i j k n cap : Nat} {child leaf : Child} {err : Problem} {e : Expr}

/-- The only possible ends after following value children. At a
block we still have to follow statement and action-specific rules. -/
inductive ValueEnd (g : Graph) (m : String) (st : Check.St) (pending : ScanCx → Nat → Prop)
    (cap j : Nat) (leaf : Child) (err : Problem) : Prop where
  | lookup {w : History g m st} {idx q kind sp n} {a : ScanCx}
      (caller : At w idx q) (state : a.st = st) (key : a.key = q.key)
      (same : leaf = .job a n (.value (.mk kind sp)))
      (recording : CompoundLookup a n kind sp err) : ValueEnd g m st pending cap j leaf err
  | choice {w : History g m st} {idx q bs body sp n} {a : ScanCx}
      (caller : At w idx q) (state : a.st = st) (key : a.key = q.key)
      (same : leaf = .job a n (.action (.mk (.any bs body) sp)))
      (trace : Choices.Trace a bs body sp)
      (missing : ∃ loc, Located a loc err ∧ Requirements.BinderGap a bs loc) :
      ValueEnd g m st pending cap j leaf err
  | callee {a : ScanCx} {k} (lt : k < cap) (state : a.st = st)
      (rest : pending a k) : ValueEnd g m st pending cap j leaf err
  | bound {w : History g m st} {idx q} {a : ScanCx} {k code u x adj fuel}
      (caller : At w idx q) (lt : k < cap) (state : a.st = st) (key : a.key = q.key)
      (stored : st.boundExprs.get? code = some (x,u,adj))
      (writer : CheckedEndpoint (endpoint a code u) x)
      (path : ChildPath k (.job (endpoint a code u) fuel (.value x)) j leaf) :
      ValueEnd g m st pending cap j leaf err

abbrev ValueFrontier (g : Graph) (m : String) (st : Check.St) (cap j : Nat) (leaf : Child) (err : Problem) :=
  ValueEnd g m st (fun a k => CallRest g m a k j leaf) cap j leaf err

theorem Frontier.compoundIssue {kind sp}
    (form : CompoundForm kind) (gap : Frontier err j (.job c n (.value (.mk kind sp)))) :
    ∃ pos, Located c pos err ∧ (Requirements.forValue c n sp kind).issue pos .missingRecord := by
  cases gap with
  | compound _ _ loc issue => exact ⟨_,loc,issue⟩
  | missing _ _ why | path why | nonValue why => cases why <;> cases form
  | emptyType =>
    rename_i lit _ _ _
    cases lit with
    | values shape => cases shape <;> cases form
    | pairs => cases form
  | record => cases form

theorem ValueRecording.afterCalls {w : History g m st} {idx q}
    (ok : ValueRecording c e)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (caller : At w idx q) (state : c.st = st) (key : c.key = q.key)
    (le : i ≤ cap) (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ValueFrontier g m st cap j leaf err := by
  cases ok.throughReturns hc selected caller state key path gap bad with
  | lookup atQ home owner hit same len pred form =>
    subst leaf
    exact .lookup atQ home owner rfl ⟨hit.rootSlot,form,len,pred,Frontier.compoundIssue form gap⟩
  | callee lt home rest => exact .callee (Nat.lt_of_lt_of_le lt le) home rest
  | bound atQ lt home owner stored more =>
    refine .bound atQ (Nat.lt_of_lt_of_le lt le) home owner stored ?_ more
    rw [← home] at hc stored
    exact more.boundSource hc stored gap

theorem StatementSlot.BlockTarget.follow (target : BlockTarget st child)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (lt : i < cap) (path : ChildPath i child j leaf) (gap : Frontier err j leaf)
    (bad : leaf.run j = .error err) : ValueFrontier g m st cap j leaf err := by
  cases target with
  | body target =>
    obtain ⟨home,stop | ⟨_,_,_,_,_,_,atQ,key,down,ok,rest⟩⟩ := target.descend hc selected path gap
    · exact .callee lt home stop
    exact ok.afterCalls hc selected atQ home key.symm (Nat.le_of_lt (Nat.lt_trans down lt)) rest gap bad

private def NextValue (c : ScanCx) (i j : Nat) (leaf : Child) :=
  ∃ k f x, k < i ∧ Replayed c x ∧ ChildPath k (.job c f (.value x)) j leaf

private theorem branchStep {kind sp} (twice : Replayed c (.mk kind sp))
    (hc : Check.checkModel g m true = .ok c.st)
    (step : BranchChild c (valueBudget c n sp) kind child)
    (rest : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    NextValue c (k+1) j leaf := by
  have path : ChildPath (k+1) (.job c n (.value (.mk kind sp))) j leaf :=
    .down (.branch step) rest
  cases step with
  | block => exact twice.branchPath .block hc path gap
  | test | yes | no => exact twice.branchPath .branch hc path gap
  | scrutinee => exact ⟨_,_,_,Nat.lt_succ_self _,twice.scrutinee.1,rest⟩
  | selected _ arm =>
    obtain ⟨_,_,hit⟩ := arm.source
    obtain ⟨_,tail⟩ := Operand.expected rest gap
    exact ⟨_,_,_,Nat.lt_succ_self _,twice.arm hit,tail⟩

private theorem operandStep {kind sp} (twice : Replayed c (.mk kind sp))
    (form : ValueOperands.Form kind)
    (step : ValueOperands.Edge c (ValueOperands.plan c (valueBudget c n sp) kind) child)
    (rest : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    NextValue c (k+1) j leaf := by
  have path : ChildPath (k+1) (.job c n (.value (.mk kind sp))) j leaf :=
    .down (.operand form step) rest
  cases form with
  | digits => cases step
  | unary | projection =>
    obtain ⟨input,_,_,eq,tail⟩ := twice.singlePath (by constructor) path gap
    exact ⟨_,_,_,Nat.lt_of_succ_le (Nat.le_of_eq eq.symm),input.replayed,tail⟩
  | index =>
    obtain ⟨_,eq,inputs⟩ := twice.indexPath path gap
    have lt := Nat.lt_of_succ_le (Nat.le_of_eq eq.symm)
    rcases inputs with ⟨base,_,tail⟩ | ⟨_,_,_,key,tail⟩
    · exact ⟨_,_,_,lt,base.replayed,tail⟩
    exact ⟨_,_,_,lt,key.replayed,tail⟩
  | range => exact twice.rangePath path gap
  | binary => exact twice.operator path gap

private theorem compoundStep {kind sp} {w : History g m c.st} {idx q}
    (twice : Replayed c (.mk kind sp))
    (hc : Check.checkModel g m true = .ok c.st) {roots' : BodyLimits.RequestRoots c.st}
    (selected : roots c.st = .ok roots') (caller : At w idx q) (key : c.key = q.key)
    (form : CompoundForm kind) (need : (Requirements.forValue c n sp kind).needs child)
    (same : child.state = c.st) (lt : k < cap) (rest : ChildPath k child j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    NextValue c (k+1) j leaf ∨ ValueFrontier g m c.st cap j leaf err := by
  have edge : ChildEdge (k+1) (.job c n (.value (.mk kind sp))) k child := .compound form need same
  have body : BlockTarget c.st child → ValueFrontier g m c.st cap j leaf err :=
    fun target => target.follow hc selected lt rest gap bad
  by_cases field : ∃ x f, kind = .field x f
  · obtain ⟨_,_,rfl⟩ := field
    rcases (twice.fieldPath edge rest gap).2 with target | ⟨input,_,tail⟩
    · exact .inr (body target)
    exact .inl ⟨_,_,_,Nat.lt_succ_self _,input.replayed,tail⟩
  by_cases method : ∃ x f args, kind = .method x f args
  · obtain ⟨_,_,_,rfl⟩ := method
    rcases (twice.methodPath edge rest gap).2 with target | ⟨_,_,input,tail⟩
    · exact .inr (body target)
    exact .inl ⟨_,_,_,Nat.lt_succ_self _,input,tail⟩
  by_cases call : ∃ x args, kind = .call x args
  · obtain ⟨x,args,rfl⟩ := call
    by_cases pred : ActionPredicate.Form (.call x args)
    · rcases twice.predicatePath selected pred (.down edge rest) gap with input | ⟨_,_,_,_,down,t,tail⟩
      · exact .inl input
      exact .inr ((BlockTarget.body t).follow hc selected (Nat.lt_of_lt_of_le down lt) tail gap bad)
    rcases (twice.namedPath pred edge rest gap).2 with target | ⟨_,_,input,tail⟩
    · exact .inr (body target)
    exact .inl ⟨_,_,_,Nat.lt_succ_self _,input,tail⟩
  have route := Requirements.binderChild form need field method call
  rcases twice.binderFailure hc route rest gap with ⟨_,_,_,le,input,tail⟩ | ⟨_,_,_,_,_,stored,writer,tail⟩
  · exact .inl ⟨_,_,_,Nat.lt_succ_of_le le,input,tail⟩
  exact .inr (.bound caller lt rfl key stored writer tail)

/-- Follow the same failing leaf until the first lookup, range
declaration or unfinished statement. The depth decreases on values
even when an expected-type wrapper costs no additional depth. -/
theorem StatementSlot.Replayed.descend {w : History g m st} {idx q}
    (twice : Replayed c e)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (caller : At w idx q) (state : c.st = st) (key : c.key = q.key)
    (le : i ≤ cap) (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ValueFrontier g m st cap j leaf err := by
  subst st
  induction i using Nat.strongRecOn generalizing n e with
  | ind i ih =>
    have next : NextValue c i j leaf → ValueFrontier g m c.st cap j leaf err := by
      rintro ⟨_,_,_,lt,hit,tail⟩
      exact ih _ lt hit (Nat.le_trans (Nat.le_of_lt lt) le) tail
    obtain ⟨kind,sp⟩ := e
    cases path with
    | here => exact .lookup caller rfl key rfl (twice.lookup hc gap bad)
    | down edge rest =>
      cases edge with
      | branch step => exact next (branchStep twice hc step rest gap)
      | entry step =>
        obtain ⟨_,_,input,tail⟩ := twice.item step rest gap
        exact next ⟨_,_,_,Nat.lt_succ_self _,input,tail⟩
      | operand form step => exact next (operandStep twice form step rest gap)
      | member step => exact next (twice.memberPath (.down (.member step) rest) gap)
      | path _ step =>
        obtain ⟨_,_,_,same,owner,hit,tail⟩ := step.constantChild selected caller rfl key rest gap
        exact hit.afterCalls hc selected caller same owner (Nat.le_of_succ_le le) tail gap bad
      | record step =>
        obtain ⟨_,_,_,hit,tail⟩ := step.input rest gap
        exact next ⟨_,_,_,Nat.lt_succ_self _,twice.child (CheckedPiece.recordInput hit),tail⟩
      | compound form need same =>
        exact (compoundStep twice hc selected caller key form need same le rest gap bad).elim next id

/-- A negative probe visits a method receiver twice, but it does
not check the arguments of a specialized call twice. -/
theorem StatementSlot.ProbedValue.descend {w : History g m st} {idx q}
    (input : ProbedValue c e) (ordinary : BodyLimits.Failure.boundKey c e = none)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (caller : At w idx q) (state : c.st = st) (key : c.key = q.key)
    (le : i ≤ cap) (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ValueFrontier g m st cap j leaf err := by
  subst st
  by_cases repeatVisit : Revisit e
  · have root := input.rootSlot
    have pending : StatementSlot.Remaining c e := .inl ⟨repeatVisit,input⟩
    cases repeatVisit with
    | @receiver recv f args s =>
      cases path with
      | here =>
        have short : ¬ MethodVisit.Length (.method recv f args) := by
          intro len
          cases len with
          | range name =>
            obtain ⟨_,_,lt,left | right⟩ := MethodVisit.lengthPath name .here gap
            · exact Nat.not_lt_of_ge left.depthLE lt
            exact Nat.not_lt_of_ge right.depthLE lt
        exact .lookup caller rfl key rfl
          ⟨root,.method,short,(by intro h; cases h),Frontier.compoundIssue .method gap⟩
      | down edge rest =>
        obtain ⟨rfl,target | ⟨_,_,tail,hit | hit | hit⟩⟩ := pending.methodPath ordinary edge rest gap
        · exact target.follow hc selected le rest gap bad
        · exact hit.afterCalls hc selected caller rfl key (Nat.le_of_succ_le le) tail gap bad
        · exact hit.replayed.descend hc selected caller rfl key (Nat.le_of_succ_le le) tail gap bad
        exact hit.replayed.descend hc selected caller rfl key (Nat.le_of_succ_le le) tail gap bad
    | specialized =>
      cases path with
      | here =>
        exact .lookup caller rfl key rfl
          ⟨root,.call,(by intro h; cases h),(by intro h; cases h),Frontier.compoundIssue .call gap⟩
      | down edge rest =>
        obtain ⟨rfl,step⟩ := Specialized.edgeOf root edge
        cases step with
        | actual hit =>
          obtain ⟨_,_,_,arg,tail⟩ := hit.value rest gap
          exact (input.genericArgument arg).afterCalls hc selected caller rfl key
            (Nat.le_of_succ_le le) tail gap bad
        | value hit =>
          exact (input.genericArgument hit).afterCalls hc selected caller rfl key
            (Nat.le_of_succ_le le) rest gap bad
        | body _ target => exact (BlockTarget.body target).follow hc selected le rest gap bad
  exact (input.single repeatVisit).afterCalls hc selected caller rfl key le path gap bad

theorem followBound {w : History g m c.st} {idx q name}
    (probe : ActionPredicate.Probe c e ∨ ProbedValue c e)
    (hit : BodyLimits.Failure.boundKey c e = some name)
    (hc : Check.checkModel g m true = .ok c.st)
    {rootsAt : BodyLimits.RequestRoots c.st} (selected : roots c.st = .ok rootsAt)
    (caller : At w idx q) (key : c.key = q.key)
    (lt : i < cap) (path : ChildPath i (.job c n (.action e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ValueFrontier g m c.st cap j leaf err := by
  obtain ⟨_,_,down,tail,target | ⟨_,_,rfl,input⟩⟩ := boundChild probe hit path gap
  · exact target.follow hc selected (Nat.lt_trans down lt) tail gap bad
  have le := Nat.le_of_lt (Nat.lt_trans down lt)
  rcases input with once | twice
  · exact once.afterCalls hc selected caller rfl key le tail gap bad
  exact twice.descend hc selected caller rfl key le tail gap bad

theorem ActionSlot.dispatch {w : History g m c.st} {idx q}
    (ok : ActionSlot c e) (call : IsCall e) (hc : Check.checkModel g m true = .ok c.st)
    {rootsAt : BodyLimits.RequestRoots c.st} (selected : roots c.st = .ok rootsAt)
    (caller : At w idx q) (key : c.key = q.key)
    (lt : i < cap) (path : ChildPath i (.job c n (.action e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ValueFrontier g m c.st cap j leaf err := by
  obtain ⟨_,_,_,form⟩ := call
  have probe := ok.probed selected form
  cases hit : BodyLimits.Failure.boundKey c e with
  | some name =>
    exact followBound (probe.imp_left And.left) hit hc selected caller key lt path gap bad
  | none =>
    cases path with
    | here => cases gap with | action more => cases form <;> cases more
    | down edge rest =>
      cases edge with
      | control other => cases form <;> cases other
      | returned direct => cases form <;> contradiction
      | call dispatch =>
        cases dispatch with
        | inline _ found => exact nomatch hit.symm.trans found.1
        | value _ clear =>
          rcases probe with ⟨_,noFallback⟩ | input
          · exact False.elim (noFallback clear.2 hit)
          exact input.descend hit hc selected caller rfl key (Nat.le_of_succ_le (Nat.le_of_lt lt))
            rest gap bad

theorem StatementSlot.Checked.follow {w : History g m c.st} {idx q stmt req}
    (checked : Checked c true stmt) (hc : Check.checkModel g m true = .ok c.st)
    {rootsAt : BodyLimits.RequestRoots c.st} (selected : roots c.st = .ok rootsAt)
    (caller : At w idx q) (key : c.key = q.key) (lt : i < cap)
    (plan : Requirements.StatementPlan c n true stmt req) (need : req.needs child)
    (path : ChildPath i child j leaf) (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ValueFrontier g m c.st cap j leaf err := by
  cases plan with
  | rejected => exact False.elim need
  | let_ ready _ how =>
    cases how with
    | plain plain =>
      obtain ⟨_,tail⟩ := Conditions.assignmentPath need path gap
      have input := checked.stepLet selected ready (plain rfl)
      exact input.descend (plain rfl).2 hc selected caller rfl key
        (Nat.le_of_lt lt) tail gap bad
    | action noDraw hit _ =>
      rcases need with impossible | ⟨_,_,same⟩
      · exact False.elim impossible
      cases same
      exact followBound ((checked.probeInput selected noDraw).imp_left And.left) hit
        hc selected caller key lt path gap bad
    | draw hit _ =>
      cases need
      exact (checked.draw hit).afterCalls hc selected caller rfl key
        (Nat.le_of_lt lt) path gap bad
    | maps hit shape =>
      obtain ⟨_,_,input,tail⟩ := checked.pick hit shape need path gap
      exact input.afterCalls hc selected caller rfl key (Nat.le_of_lt lt) tail gap bad
  | guard =>
    cases need
    obtain ⟨_,more⟩ := Operand.expected path gap
    exact checked.guard.afterCalls hc selected caller rfl key (Nat.le_of_lt lt) more gap bad
  | tested =>
    rcases need with eq | ⟨_,_,why⟩
    · cases eq
      exact checked.matching.afterCalls hc selected caller rfl key (Nat.le_of_lt lt) path gap bad
    unfold Requirements.observed at why
    split at why <;> exact False.elim why

theorem ActionBlock.follow {w : History g m c.st} {idx q block}
    (ok : ActionBlock c block) (hc : Check.checkModel g m true = .ok c.st)
    {rootsAt : BodyLimits.RequestRoots c.st} (selected : roots c.st = .ok rootsAt)
    (caller : At w idx q) (key : c.key = q.key) (lt : i < cap)
    (path : ChildPath i (.job c n (.block true block)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ValueFrontier g m c.st cap j leaf err ∨
      ∃ k f x, k < i ∧ ActionSlot c x ∧ ChildPath k (.job c f (.action x)) j leaf := by
  cases path with
  | here =>
    cases gap with
    | statement _ _ plan issue _ _ => exact False.elim (ok.statement.noIssue selected plan issue)
  | down edge rest =>
    cases edge with
    | statement plan need _ =>
      exact .inl (ok.statement.follow hc selected caller key (Nat.lt_trans (Nat.lt_succ_self _) lt)
        plan need rest gap bad)
    | tail => exact .inr ⟨_,_,_,Nat.lt_succ_self _,ok.returned,rest⟩

/-- The scanner descends on every edge, even when the checker processes
an entire else-if chain at a single depth. Block tails can restart a chain. -/
theorem ActionFlow.descend {w : History g m c.st} {idx q}
    (flow : ActionFlow c e) (hc : Check.checkModel g m true = .ok c.st)
    {rootsAt : BodyLimits.RequestRoots c.st} (selected : roots c.st = .ok rootsAt)
    (caller : At w idx q) (key : c.key = q.key)
    (lt : i < cap) (path : ChildPath i (.job c n (.action e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ValueFrontier g m c.st cap j leaf err := by
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    have blockStep {b f k} (block : ActionBlock c b) (down : k < i)
        (tail : ChildPath k (.job c f (.block true b)) j leaf) :
        ValueFrontier g m c.st cap j leaf err := by
      rcases block.follow hc selected caller key (Nat.lt_trans down lt) tail gap bad with
        done | ⟨_,_,_,smaller,slot,more⟩
      · exact done
      have next := Nat.lt_trans smaller down
      exact ih _ next slot.flow (Nat.lt_trans next lt) more
    cases flow with
    | branch test yes rest =>
      cases path with
      | here => cases gap with | action more => cases more
      | down edge tail =>
        cases edge with
        | call dispatch =>
          cases dispatch with
          | value form | inline form => cases form
        | returned plain => contradiction
        | control child =>
          cases child with
          | condition =>
            obtain ⟨_,more⟩ := Operand.expected tail gap
            exact test.afterCalls hc selected caller rfl key (Nat.le_of_succ_le (Nat.le_of_lt lt))
              more gap bad
          | yes => exact blockStep yes (Nat.lt_succ_self _) tail
          | no => exact ih _ (Nat.lt_succ_self _) rest (Nat.lt_trans (Nat.lt_succ_self _) lt) tail
    | last other slot =>
      by_cases direct : BodyLimits.directValue e.k = true
      · obtain ⟨_,_,_,_,run,_,dest,reg⟩ := slot
        obtain ⟨_,read⟩ := BodyStmt.directRun direct run
        obtain ⟨_,_,rfl,_,more⟩ := ChildPath.directResult direct path gap
        exact (reg.checked read (BodyHistory.Index.Good.some dest)).afterCalls hc selected
          caller rfl key (Nat.le_of_succ_le (Nat.le_of_lt lt)) more gap bad
      by_cases call : IsCall e
      · exact slot.dispatch call hc selected caller key lt path gap bad
      obtain ⟨kind,sp⟩ := e
      cases kind <;> try exact False.elim (direct rfl)
      case if_ => exact False.elim other
      case call => exact False.elim (call ⟨_,_,_,.function⟩)
      case method => exact False.elim (call ⟨_,_,_,.method⟩)
      case match_ =>
        cases path with
        | here => exact False.elim (slot.scrutinee.2 gap)
        | down edge tail =>
          cases edge with
          | call dispatch =>
            cases dispatch with
            | value form | inline form => cases form
          | returned plain => contradiction
          | control child =>
            cases child with
            | scrutinee =>
              exact slot.scrutinee.1.afterCalls hc selected caller rfl key
                (Nat.le_of_succ_le (Nat.le_of_lt lt)) tail gap bad
            | selected _ edge =>
              obtain ⟨_,_,hit⟩ := edge.source
              exact ih _ (Nat.lt_succ_self _) (slot.arm hit).flow
                (Nat.lt_trans (Nat.lt_succ_self _) lt) tail
      case random =>
        cases path with
        | here => cases gap with | action more => cases more
        | down edge tail =>
          cases edge with
          | call dispatch =>
            cases dispatch with
            | value form | inline form => cases form
          | returned plain => contradiction
          | control child =>
            have le := Nat.le_of_succ_le (Nat.le_of_lt lt)
            cases child with
            | domain =>
              exact slot.random.1.afterCalls hc selected caller rfl key le tail gap bad
            | outcome =>
              obtain ⟨_,_,_,down,hit,more⟩ := slot.random.2.descend tail gap
              exact hit.afterCalls hc selected caller rfl key
                (Nat.le_trans (Nat.le_of_lt down) le) more gap bad
      case any =>
        have trace := Choices.trace slot
        cases path with
        | here => exact .choice caller rfl key rfl trace (Choices.missing gap)
        | down edge tail =>
          cases edge with
          | call dispatch =>
            cases dispatch with
            | value form | inline form => cases form
          | returned plain => contradiction
          | control child =>
            have le := Nat.le_of_succ_le (Nat.le_of_lt lt)
            have down := Nat.lt_trans (Nat.lt_succ_self _) lt
            cases child with
            | pick item shape step =>
              obtain ⟨_,_,input,more⟩ := trace.pick item shape step tail gap
              exact input.afterCalls hc selected caller rfl key le more gap bad
            | domainValue item _ =>
              have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp item)
              exact (trace.domain mem).afterCalls hc selected caller rfl key le tail gap bad
            | rangeValue _ _ _ stored =>
              exact .bound caller down rfl key stored (tail.boundSource hc stored gap) tail
            | choice => exact blockStep trace.outcome (Nat.lt_succ_self _) tail
            | arm mem => exact ih _ (Nat.lt_succ_self _) (trace.arm mem).flow down tail
      case block =>
        cases path with
        | here => cases gap with | action more => cases more
        | down edge tail =>
          cases edge with
          | call dispatch =>
            cases dispatch with
            | value form | inline form => cases form
          | returned plain => contradiction
          | control child =>
            cases child
            exact blockStep slot.nested (Nat.lt_succ_self _) tail

theorem CallRest.afterProbes (stop : CallRest g m c i j leaf)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (state : c.st = st) (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ValueFrontier g m st i j leaf err := by
  subst st
  cases stop with
  | @action xs tail site n k f shape seen _ lt path =>
    have slot := seen.actionSlot selected shape
    obtain ⟨_,_,_,_,_,_,_,caller,key,_⟩ := seen
    exact slot.flow.descend hc selected caller key.symm lt path gap bad
  | statement shape seen _ lt plan need path =>
    have checked := seen.statement selected shape
    obtain ⟨_,_,_,_,_,_,_,caller,key,_⟩ := seen
    exact checked.follow hc selected caller key.symm lt plan need path gap bad

/-- Alternate ordinary descent and replay at any number of nested
negative probes. Restarting at a callee strictly lowers the depth. -/
theorem ValueFrontier.afterProbes (result : ValueFrontier g m st cap j leaf err)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ValueEnd g m st (fun _ _ => False) cap j leaf err := by
  suffices ∀ bound, cap ≤ bound →
      ValueEnd g m st (fun _ _ => False) bound j leaf err from
    this cap (Nat.le_refl _)
  intro bound le
  induction cap using Nat.strongRecOn with
  | ind cap ih =>
    cases result with
    | lookup caller state key same hit => exact .lookup caller state key same hit
    | choice caller state key same trace miss => exact .choice caller state key same trace miss
    | bound caller lt state key stored writer path =>
      exact .bound caller (Nat.lt_of_lt_of_le lt le) state key stored writer path
    | callee lt home stop =>
      exact ih _ lt (stop.afterProbes hc selected home gap bad) (Nat.le_trans (Nat.le_of_lt lt) le)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
