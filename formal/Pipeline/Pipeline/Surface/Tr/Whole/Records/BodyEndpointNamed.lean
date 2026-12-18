import Pipeline.Surface.Tr.Whole.Records.BodyEndpointMember

/-! F0019, #440. A named call at a bound writer has an Int expectation.
Neither an inferred option nor a Rational constructor can satisfy it.
Nested calls can instead have no expected type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (ScanCx RequestRoots roots)
open NamedDispatch
open NamedDispatch.HeaderName.Lookup (Separate siteSignature)

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {b a z : St} {v : V} {p : _root_.Surface.Path} {s sp loc : Span} {args : List Arg}
  {d i n j : Nat} {err : BodyLimits.Problem} {leaf : Child} {fn : Expr} {key : String}

set_option maxHeartbeats 1000000 in
theorem NamedDispatch.Implicit.notInt (implicitCall : Implicit p args (some .int) s d b a)
    (call : (Check.callExprAt (d+1) (.mk (.path p) sp) args (some .int) s).run b = .ok (v,a)) :
    Check.compatible v.ty .int ≠ true := by
  rw [Check.callExprAt.eq_def] at call
  dsimp only [Expr.k] at call
  cases implicitCall with
  | rational first scalar used checked =>
    rw [StateT.run_bind,first,okBind,StateT.run_bind,scalar,okBind,ite_eq_left used,
      StateT.run_bind,checked,okBind] at call
    cases call
    decide
  | @inferred _ _ _ _ id x _ scalar used pos single checked =>
    cases single
    have name := (Bool.and_eq_true _ _ |>.mp used).1
    simp only [Bool.or_eq_true,beq_iff_eq] at name
    rcases name with eq | eq <;>
      rw [StateT.run_bind,show Check.unit.run b = .ok (b.units[b.cur]!,b) from rfl,
        okBind,StateT.run_bind,scalar,okBind,eq] at call
    all_goals
      change (do
        Check.positional [.mk id x]
        let y ← Check.exprAt d x none
        pure ({ty := .option y.ty} : V)).run _ = .ok (v,a) at call
      rw [StateT.run_bind,pos,okBind,StateT.run_bind,checked,okBind] at call
      cases call
      intro h
      contradiction

/-- At the writer use the result of the very call checked against
Int, before coerce or a later narrowing write. -/
theorem EndpointRun.noNamedGap
    (writer : EndpointRun c key (.mk (.call (.mk (.path p) sp) args) s) d b z v)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.call (.mk (.path p) sp) args)).issue
      loc .missingRecord) : False := by
  obtain ⟨clean,plain,gap⟩ := Requirements.callReady (p := p)
    (x := .mk (.path p) sp) (.inl ⟨_,rfl⟩) bad
  obtain ⟨depth,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr writer.checked
  have body := trace.body
  have run : ValueRun depth b (.mk (.call (.mk (.path p) sp) args) s) (some .int) z :=
    ⟨v,.inl writer.checked⟩
  have region := writer.region (writer.calls selected)
  cases depth with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ depth =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases depth with
    | zero => rw [Check.callExprAt] at body; contradiction
    | succ =>
      rcases classifyAt body writer.valid (Index.Good.some (Index.Nominal.scalar trivial)) plain
        with builtin | written
      · exact builtin.notInt body (trace.accepts .int rfl)
      exact region.callGap run trace.body hc selected clean written gap

/-- Probe calls route through their committed action. A specialized
call always wrote a target. Only an ordinary named call can remain
at the current depth. -/
theorem EndpointValue.callPath (seen : EndpointValue c c.st (.mk (.call fn args) s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value (.mk (.call fn args) s))) j leaf)
    (gap : Frontier err j leaf) :
    MemberChild c i j leaf ∨
      j = i ∧ leaf = .job c n (.value (.mk (.call fn args) s)) ∧
        ∃ p sp loc, fn = .mk (.path p) sp ∧ Located c loc err ∧
          (Requirements.forValue c n s (.call fn args)).issue loc .missingRecord := by
  by_cases probe : ActionPredicate.Form (.call fn args)
  · exact .inl (seen.predicatePath hc selected probe path gap)
  cases path with
  | down edge tail =>
    obtain ⟨rfl,target | ⟨x,fuel,value,rest⟩⟩ := seen.namedPath hc probe edge tail gap
    · exact .inl (.inr ⟨_,_,Nat.lt_succ_self _,target,tail⟩)
    exact .inl (.inl ⟨_,_,_,Nat.lt_succ_self _,value,rest⟩)
  | here =>
    obtain ⟨loc,whereAt,issue⟩ := gap.compoundIssue .call
    have form : ValueRecording.Named (.call fn args) := by
      obtain ⟨_,_,_,_,run,_⟩ := seen
      exact ValueRecording.callForm run probe
    cases form with
    | ordinary => exact .inr ⟨rfl,rfl,_,_,_,rfl,whereAt,issue⟩
    | specialized => exact (seen.specializedGap hc selected issue).elim

/-- No syntax or provenance premise beyond the payload of the
recorded bound is needed, even for a shared or specialized key. -/
theorem ChildPath.callBound {u adj}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (.mk (.call fn args) s,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value (.mk (.call fn args) s))) j leaf)
    (gap : Frontier err j leaf) : MemberChild (endpoint c key u) i j leaf := by
  obtain ⟨_,_,_,_,writer⟩ := path.endpointRun hc stored gap
  rcases (writer.selectedValue selected).callPath hc selected path gap with
    next | ⟨_,_,_,_,_,rfl,_,issue⟩
  · exact next
  exact (writer.noNamedGap hc selected issue).elim

/-- A nested call can be inferred. Preserve its vacant name interval
at the precise checker states, so an enclosing expression can lift it.
For a separated declaration site only a dangling constructor could
still account for the lookup. -/
theorem EndpointValue.nestedCall (seen : EndpointValue c c.st (.mk (.call fn args) s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value (.mk (.call fn args) s))) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    MemberChild c i j leaf ∨
      j = i ∧ leaf = .job c n (.value (.mk (.call fn args) s)) ∧
      ∃ p sp loc, fn = .mk (.path p) sp ∧ Located c loc err ∧
        Requirements.CallGap c p.span loc ∧
        (∀ {d b w z}, ValueRun d b (.mk (.call fn args) s) w z →
          Index.Good (Index.extent b) w → EndpointRegion c c.st b z →
          Vacant (.mk (.call fn args) s) p.span b z) ∧
        (Separate c.st c.unit p.span →
          ∃ t idx, c.st.resAt.get? (c.unit,p.span.lo,p.span.hi) = some (.ctor t idx) ∧
            (BodyLimits.ctors c t)[idx]? = none) := by
  rcases seen.callPath hc selected path gap with
    next | ⟨rfl,rfl,p,sp,loc,rfl,atLoc,issue⟩
  · exact .inl next
  have clean := StatementSlot.cleanBeforeMissing (c := c) (d := j) (n := n)
    (x := .mk (.call (.mk (.path p) sp) args) s) hc gap.missingRecord (.inl bad)
  have miss := Requirements.callGap (p := p) (x := .mk (.path p) sp) (.inl ⟨_,rfl⟩) issue
  refine .inr ⟨rfl,rfl,p,sp,loc,rfl,atLoc,miss,
    fun run good reg => reg.namedGap run good clean hc selected issue,?_⟩
  intro separate
  obtain ⟨hist⟩ := checkedHistory hc
  have cause := miss.unresolved hc selected
  simp only [separate.read hist selected] at cause
  rcases cause with ⟨name,read,missing,_⟩ | row
  · obtain ⟨phase⟩ := phases hist
    exact (siteSignature phase selected separate read missing).elim
  exact row

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
