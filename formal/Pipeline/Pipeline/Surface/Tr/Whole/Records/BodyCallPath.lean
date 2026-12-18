import Pipeline.Surface.Tr.Whole.Records.BodyResultRecorded

/-! F0019, #440. Recover the committed callable at the last edge of a
recursive failure path. The recording owner may change at each call. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem RequestRoots roots)

variable {d i n : Nat} {c : ScanCx} {s : Span} {k : ExprKind}
  {x y : Child} {p : Problem} {g : Graph} {m : String} {st : Check.St}

theorem Requirements.CallForm.targets (form : Requirements.CallForm k) :
    Requirements.Targets c (Requirements.forValue c n s k) := by
  cases form with
  | call => exact Requirements.callsTargets (n := valueBudget c n s) (s := s) (k := .call _ _)
  | method => exact Requirements.callsTargets (n := valueBudget c n s) (s := s) (k := .method _ _ _)
  | field => exact Requirements.callsTargets (n := valueBudget c n s) (s := s) (k := .field _ _)

inductive CallParent : Child → Prop where
  | action (form : BodyLimits.Failure.CallForm e pos recv args) : CallParent (.job actor fuel (.action e))
  | value (form : Requirements.CallForm kind) : CallParent (.job actor fuel (.value (.mk kind site)))

theorem ChildEdge.callTarget (edge : ChildEdge d x i y) (call : CallParent x) :
    Requirements.CallTarget x.state y := by
  cases edge with
  | call edge =>
    cases edge with
    | value => trivial
    | inline _ _ item sig source =>
      cases source with
      | receiver | argument => trivial
      | body => exact ⟨rfl,_,_,_,item,sig,rfl⟩
  | returned => trivial
  | control edge => cases call with | action form => cases form <;> cases edge
  | compound _ need _ => cases call with | value shape => exact shape.targets need
  | branch edge => cases call with | value shape => cases shape <;> cases edge
  | entry =>
    cases call with
    | value shape =>
      have no : ∀ a : CollectionLiteral, ¬ Requirements.CallForm a.kind := by
        rintro (⟨t,_⟩ | _) h
        · cases t <;> cases h
        cases h
      exact False.elim (no _ shape)
  | operand form _ | path form _ => cases call with | value shape => cases shape <;> cases form
  | _ => cases call <;> rename_i shape <;> cases shape

theorem ChildPath.state (path : ChildPath d x i y) : y.state = x.state := by
  induction path with
  | here => rfl
  | down edge _ ih => exact ih.trans edge.state

def OutsideBlock : Child → Prop
  | .job _ _ (.block ..) => False
  | _ => True

namespace Requirements

private theorem unneeded {step q e} : ¬ (observed c step n q e).needs x := by
  unfold observed
  split <;> exact id

theorem StatementPlan.outside {step stmt req} (plan : StatementPlan c n step stmt req)
    (need : req.needs x) : OutsideBlock x := by
  cases plan with
  | guard => cases need; trivial
  | tested =>
    rcases need with eq | ⟨_,_,bad⟩
    · cases eq; trivial
    exact False.elim (unneeded bad)
  | rejected => exact False.elim need
  | let_ _ _ how =>
    cases how with
    | plain =>
      rcases need with eq | ⟨_,_,bad⟩
      · cases eq
        unfold input
        split
        · split <;> trivial
        trivial
      split at bad
      · exact False.elim (unneeded bad)
      exact False.elim bad
    | draw => cases need; trivial
    | action =>
      rcases need with bad | ⟨_,_,eq⟩
      · exact False.elim bad
      cases eq; trivial
    | maps => cases need <;> trivial

end Requirements

theorem ChildPath.last (path : ChildPath d x i y) :
    (d = i ∧ x = y) ∨ ∃ j z, ChildPath d x j z ∧ ChildEdge j z i y := by
  induction path with
  | here => exact .inl ⟨rfl,rfl⟩
  | down edge _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩ | ⟨_,_,path,last⟩
    · exact ⟨_,_,.here,edge⟩
    exact ⟨_,_,.down edge path,last⟩

variable {rs : RequestRoots st} {mode : Bool} {b : Block}

theorem Requirements.CallTarget.pure
    (hit : Requirements.CallTarget st (.job c n (.block false b)))
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs) :
    ¬ Frontier p i (.job c n (.block false b)) := by
  obtain ⟨rfl,_,_,_,item,sig,body⟩ := hit
  exact noPureFrontier hc selected item sig body

theorem Requirements.CallTarget.probe
    (hit : Requirements.CallTarget st (.job c n (.block mode b)))
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (more : Frontier p i (.job c n (.block mode b))) :
    mode = true ∧ ∃ before stmt after tail site,
      b = .mk (before ++ stmt :: after) tail site ∧ ProbeGap c p true stmt := by
  cases mode with
  | false => exact False.elim (Requirements.CallTarget.pure hit hc selected more)
  | true =>
    obtain ⟨rfl,_,_,_,item,sig,rfl⟩ := hit
    exact ⟨rfl,actionFrontier hc selected item sig rfl more⟩

/-- The last edge into a block either enters a nested source block or
identifies a checked action with a failed destructuring probe. -/
def BlockEnd (d : Nat) (x : Child) (i : Nat) (p : Problem) : Child → Prop
  | .job a fuel (.block step body) =>
    ∃ j parent, ChildPath d x j parent ∧ ChildEdge j parent i (.job a fuel (.block step body)) ∧
      (¬ CallParent parent ∨ (CallParent parent ∧ step = true ∧ ∃ before stmt after tail site,
        body = .mk (before ++ stmt :: after) tail site ∧ ProbeGap a p true stmt))
  | _ => True

theorem ChildPath.blockEnd (path : ChildPath d x i y) (outside : OutsideBlock x)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (same : x.state = st) (more : Frontier p i y) : BlockEnd d x i p y := by
  cases more with
  | statement kind loc plan issue prior stop =>
    rcases path.last with ⟨_,rfl⟩ | ⟨j,parent,first,last⟩
    · exact False.elim outside
    refine ⟨j,parent,first,last,?_⟩
    by_cases call : CallParent parent
    · right
      refine ⟨call,?_⟩
      have hit := last.callTarget call
      rw [first.state,same] at hit
      exact Requirements.CallTarget.probe hit hc selected (.statement kind loc plan issue prior stop)
    exact .inl call
  | _ => trivial

open BodyLimits (Root stateScope)
open BodyLimits.Failure (rootCx)

/-- Starting job of a recursive visit, including the original source
position. A statement starts at its operand, never at a callee body. -/
inductive VisitStart (rs : RequestRoots st) (err : Problem) : Nat → Child → Prop where
  | bound (source : BoundAt rs key e u adjust) (writer : EndpointSource st key e u adjust) :
      VisitStart rs err 1001 (.job (endpoint (stateScope st rs.initial.unit) key u) 998 (.value e))
  | statement {r : Root} (first : FirstRoot rs idx step r err)
      (body : r.fn.body = .mk (before ++ stmt :: after) tail site)
      (prior : Cleared 1000 (rootCx st r) (if step then 1000 else 999) step before)
      (stop : Stops 1000 (rootCx st r) (afterPrefix step before) step stmt err)
      (plan : Requirements.StatementPlan (rootCx st r) (afterPrefix step before) step stmt req)
      (need : req.needs child) (same : child.state = st) : VisitStart rs err 1000 child
  | tail {r : Root} (first : FirstRoot rs idx step r err)
      (body : r.fn.body = .mk ss e site)
      (prior : Cleared 1000 (rootCx st r) (if step then 1000 else 999) step ss) :
      VisitStart rs err 1000 (.job (rootCx st r) (afterPrefix step ss - 1)
        (if step then .action e else .value e))

theorem VisitStart.origin (start : VisitStart rs p d x) : x.state = st ∧ OutsideBlock x := by
  cases start with
  | bound => exact ⟨rfl,trivial⟩
  | statement _ _ _ _ plan need same => exact ⟨same,plan.outside need⟩
  | tail => split <;> exact ⟨rfl,trivial⟩

def Pending (rs : RequestRoots st) (err : Problem) : Prop :=
  (∃ idx r before stmt after tail site, FirstRoot rs idx true r err ∧
    r.fn.body = .mk (before ++ stmt :: after) tail site ∧
    Cleared 1000 (rootCx st r) 1000 true before ∧
    Stops 1000 (rootCx st r) (afterPrefix true before) true stmt err ∧
    ProbeGap (rootCx st r) err true stmt) ∨
  ∃ depth start level leaf, VisitStart rs err depth start ∧ start.run depth = .error err ∧
    ChildPath depth start level leaf ∧ leaf.state = st ∧ Frontier err level leaf ∧
    leaf.run level = .error err ∧ BlockEnd depth start level err leaf

theorem VisitStart.pending (start : VisitStart rs p d x)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (bad : x.run d = .error p) (rest : ChildRest d x p) : Pending rs p := by
  obtain ⟨i,y,path,more,stop⟩ := rest
  obtain ⟨same,outside⟩ := start.origin
  exact .inr ⟨d,x,i,y,start,bad,path,path.state.trans same,more,stop,
    path.blockEnd outside hc selected same more⟩

theorem OpenVisit.pending (more : OpenVisit rs p)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs) : Pending rs p := by
  cases more with
  | bound source writer rest bad =>
    exact VisitStart.pending (.bound source writer) hc selected bad rest
  | tail first body prior rest bad =>
    exact VisitStart.pending (.tail first body prior) hc selected bad rest
  | statement first body prior stop _ next =>
    rcases next with gap | ⟨_,_,plan,need,same,bad,rest⟩
    · cases gap with
      | binding gap plain unpack miss loc kind =>
        exact .inl ⟨_,_,_,_,_,_,_,first,body,prior,stop,.binding gap plain unpack miss loc kind⟩
    exact VisitStart.pending (.statement first body prior stop plan need same) hc selected bad rest

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
