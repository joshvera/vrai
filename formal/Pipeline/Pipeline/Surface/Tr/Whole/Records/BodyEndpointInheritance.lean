import Pipeline.Surface.Tr.Whole.Records.BodyEndpointNameDescent

/-! F0019, #440. In a checked annotation, a nested dispatch sees the
name slot of the original bound writer. Recheck the descendant under
that writer's expectation, including when a later reader is specialized. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory NamedDispatch
open BodyLimits (ScanCx roots RequestRoots)

variable {g : Graph} {m : String} {c a : ScanCx} {rs : RequestRoots c.st}
  {e x : Expr} {s loc pos : Span} {kind : ExprKind}
  {n i j fuel : Nat} {err : BodyLimits.Problem}

/-- Unlike a Framed value, the proof only needs the history of the
name. Narrowing at a sibling cannot change this history. -/
def WriterNames (c : ScanCx) (e : Expr) : Prop :=
  ∃ d b w z, ValueRun d b e w z ∧ Index.State (Index.extent b) b ∧
    Index.Good (Index.extent b) w ∧ b.record = true ∧ b.cur = c.unit ∧
    ((b.inMono || b.synthetic) = true → b.within = some c.key) ∧
    ((b.inMono || b.synthetic) = false → c.key = "") ∧ Pass.During z c.st ∧
    ∀ {pos}, Vacant e pos b z → BodyLimits.resolved c pos = none

theorem WriterNames.child (parent : WriterNames c e) (visit : ChildVisit e x) : WriterNames c x := by
  obtain ⟨_,_,_,_,run,valid,want,active,home,owner,off,suffix,empty⟩ := parent
  obtain ⟨_,_,_,_,part,dest,hit⟩ := visit.value run valid want
  obtain ⟨who,mode⟩ := Prod.mk.inj part.types.owner
  exact ⟨_,_,_,_,hit,part.types.valid,dest,part.types.pre.record.trans active,
    part.types.pre.cur.trans home,fun on => who.trans (owner (mode.symm.trans on)),
    fun no => off (mode.symm.trans no),part.types.post.trans suffix,fun site => empty (part.names site)⟩

theorem NamedDispatch.ClearEndpoint.names {key dec d b z}
    (seen : ClearEndpoint c key dec e d b z) (valid : Index.State (Index.extent b) b)
    (fresh : z.boundExprs.get? key = none) (state : a.st = c.st) :
    WriterNames (endpoint a key c.unit) e := by
  obtain ⟨_,check⟩ := seen.visit
  obtain ⟨_,run⟩ := ValueRun.full check
  rcases seen.origin with ⟨_,old,_⟩ | ⟨_,_,owner⟩
  · exact nomatch fresh.symm.trans old
  have same : (endpoint a key c.unit).key =
      (if b.inMono || b.synthetic then c.key else "") := by
    change a.st.boundOwner key = _
    rw [state]
    exact owner
  refine ⟨_,_,_,_,run,valid,Index.Good.some (Index.Nominal.scalar trivial),seen.active,seen.home,
    fun on => ?_,fun off => ?_,?_,fun site => seen.absent fresh site state⟩
  · rw [same,on]
    exact seen.withinKey on
  · rw [same,off]; rfl
  change Pass.During z a.st
  rw [state]
  exact seen.later

inductive DispatchSite : ExprKind → Span → Prop where
  | member {pos : Span} (site : MemberSite k pos) : DispatchSite k pos
  | call {p : _root_.Surface.Path} {sp : Span} {args : List Arg} : DispatchSite (.call (.mk (.path p) sp) args) p.span
  | specialized {p : _root_.Surface.Path} {sp : Span} {args : List Arg} {ts : List TypeExpr} {mem : Ident} :
      DispatchSite (.call (.mk (.genericPath p ts (some mem)) sp) args) p.span

theorem WriterNames.excludes (seen : WriterNames c (.mk kind s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (site : DispatchSite kind pos)
    (issue : (Requirements.forValue c n s kind).issue loc .missingRecord) : False := by
  obtain ⟨d,b,w,z,run,valid,want,active,home,owner,off,suffix,empty⟩ := seen
  obtain ⟨hist⟩ := checkedHistory hc
  obtain ⟨v,t,body,post⟩ := run.body
  have later := post.trans suffix
  have dispatch : BodyLimits.Failure.resolutionClash c pos = false ∧
      Requirements.CallGap c pos loc ∧ (DispatchWrite c pos t ∨ Vacant (.mk kind s) pos b z) := by
    cases site with
    | member member =>
      cases member with
      | method => exact ⟨(Requirements.methodReady issue).1,Requirements.methodGap issue,
          run.methodName later.calls selected body⟩
      | field =>
        refine ⟨(Requirements.fieldReady issue).1,Requirements.fieldGap issue,?_⟩
        rcases fieldName run body with hole | ⟨_,_,_,_,row,note⟩
        · exact .inr hole
        have keep := ((Pass.Safe.noteRes _ _).progress (b := true) note).during.trans later
        obtain ⟨_,found⟩ := keep.getter hist (BodyLimits.roots_distinctDeclarations selected) row
        exact .inl ⟨_,_,note,.function found⟩
    | @call p sp args =>
      have call := body
      cases d with
      | zero => rw [Check.exprBodyAt] at call; contradiction
      | succ d =>
        rw [Check.exprBodyAt.eq_def] at call
        dsimp only [Expr.k] at call
        cases d with
        | zero => rw [Check.callExprAt] at call; contradiction
        | succ =>
          obtain ⟨clean,plain,gap⟩ := Requirements.callReady (p := p) (x := .mk (.path p) sp) (.inl ⟨_,rfl⟩) issue
          refine ⟨clean,gap,?_⟩
          rcases NamedDispatch.classify (c := c) call valid want later (BodyStmt.Guard.registered hist selected)
            selected plain with builtin | write
          · exact .inr (builtin.vacant run body)
          exact .inl write
    | @specialized p sp args ts mem =>
      obtain ⟨clean,_,gap⟩ := Requirements.callReady (p := p) (x := .mk (.genericPath p ts (some mem)) sp)
        (.inr ⟨_,_,_,rfl⟩) issue
      have call := body
      cases d with
      | zero => rw [Check.exprBodyAt] at call; contradiction
      | succ d =>
        rw [Check.exprBodyAt.eq_def] at call
        dsimp only [Expr.k] at call
        cases d with
        | zero => rw [Check.callExprAt] at call; contradiction
        | succ =>
          exact ⟨clean,gap,.inl ((Specialized.localWrite call valid).commit later
            (BodyStmt.Guard.registered hist selected) selected)⟩
  obtain ⟨clean,gap,⟨_,_,note,hit⟩ | hole⟩ := dispatch
  · obtain ⟨pre,same⟩ := run.progressOwner
    obtain ⟨who,mode⟩ := Prod.mk.inj same
    have read := run.resolvedWrite (c := c) body home suffix.resolutions (pre.record.trans active)
      (fun on => who.trans (owner (mode.symm.trans on))) (fun no addr _ => by
        rw [off (mode.symm.trans no)]
        exact (Slots.emptyKey hist addr.1 ⟨addr.2.1,addr.2.2⟩).2.owner addr) clean note
    exact hit.excludes read hc selected gap
  cases gap with
  | invoke read | ctor read => exact nomatch (empty hole).symm.trans read

theorem DispatchSite.compound (site : DispatchSite kind pos) : CompoundForm kind := by
  cases site with
  | member h => cases h <;> constructor
  | call | specialized => constructor

/-- At a writer, local failure is impossible even if the named call
is inferred inside a different expression. Only a change of source
can remain. Do not use the reader's unit or resolution table. -/
theorem ChildPath.writerBoundary {key u adj}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (writer : WriterNames (endpoint c key u) e) (site : DispatchSite kind pos)
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk kind s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel (.value (.mk kind s)))) :
    NameBoundary g m (endpoint c key u) i j (.job (endpoint c key u) fuel (.value (.mk kind s))) := by
  obtain ⟨_,_,_,_,first⟩ := path.endpointRun hc stored gap
  obtain ⟨_,_,_,_,run,good,region⟩ := first.selectedValue selected
  have source : NameSource (endpoint c key u) e := ⟨_,_,_,_,_,run,good,region,.refl _⟩
  rcases path.endpointVisit source hc selected gap with via | out
  · obtain ⟨_,_,issue⟩ := gap.compoundIssue site.compound
    have localVisit : WriterNames (endpoint c key u) (.mk kind s) :=
      via.elim (fun eq => eq.symm ▸ writer) writer.child
    exact (localVisit.excludes hc selected site issue).elim
  exact out

variable {key : String} {b z : Check.St}

/-- Every same-context dispatch failure on a stored payload must
cross to a different source before reaching the failing job. -/
def DispatchProtected (g : Graph) (m : String) (st : Check.St) (key : String) : Prop :=
  ∀ {reader : ScanCx} {e u adj kind s pos n i j fuel err},
    reader.st = st → st.boundExprs.get? key = some (e,u,adj) → DispatchSite kind pos →
    ChildPath i (.job (endpoint reader key u) n (.value e)) j
      (.job (endpoint reader key u) fuel (.value (.mk kind s))) →
    Frontier err j (.job (endpoint reader key u) fuel (.value (.mk kind s))) →
    NameBoundary g m (endpoint reader key u) i j (.job (endpoint reader key u) fuel (.value (.mk kind s)))

theorem NamedDispatch.ClearEndpoint.protectedAt {d dec}
    (seen : ClearEndpoint c key dec e d (boundStart b) z)
    (valid : Index.State (Index.extent b) b)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs) :
    PriorEndpoint c key z ∨ (z.boundExprs.get? key = none ∧ DispatchProtected g m c.st key) := by
  rcases seen.origin with prior | ⟨fresh,hit,_⟩
  · exact .inl prior
  refine .inr ⟨fresh,?_⟩
  intro reader y u adj kind s pos n i j fuel err state stored site path gap
  have entry : Index.State (Index.extent (boundStart b)) (boundStart b) := by
    cases valid
    constructor <;> first | assumption | exact Index.Good.fresh
  have writer := seen.names entry fresh state
  have agree := Option.some.inj (hit.symm.trans stored)
  have computed : (e,c.unit,dec) = (y,u,adj) := by
    unfold Check.boundPayload at agree
    split at agree
    · split at agree
      · cases agree
        exact (path.nonliteral gap _ _ rfl).elim
      exact agree
    exact agree
  cases computed
  obtain ⟨_,chosen⟩ : ∃ rs, roots reader.st = .ok rs := by rw [state]; exact ⟨_,selected⟩
  exact path.writerBoundary (state.symm ▸ hc) chosen (by rw [state]; exact stored) writer site gap

/-- Keep the two decisions in checker order. The upper endpoint
starts after the lower endpoint has installed its key. -/
def RangeProtection (g : Graph) (m : String) (c : ScanCx) (lo hi : Expr)
    (inc : Bool) (site : Span) : Prop :=
  ∃ n b z l r low high mid,
    (Check.tyAt (n+2) (.mk (.range lo hi inc) site)).run b = .ok (.range l r,z) ∧
    (Check.boundConstAt (n+1) lo false).run b = .ok (l,mid) ∧
    (Check.boundConstAt (n+1) hi (!inc)).run mid = .ok (r,z) ∧
    ClearEndpoint c l false lo n (boundStart b) low ∧
    ClearEndpoint c r (!inc) hi n (boundStart mid) high ∧
    (PriorEndpoint c l low ∨ (low.boundExprs.get? l = none ∧ DispatchProtected g m c.st l)) ∧
    (PriorEndpoint c r high ∨ (high.boundExprs.get? r = none ∧ DispatchProtected g m c.st r)) ∧
    (l = r → PriorEndpoint c r high)

variable {lo hi : Expr} {inc : Bool} {site : Span} {te : TypeExpr}
  {before after : List Stmt} {rhs tail : Expr} {pat : Pattern} {outer : Span}

theorem RangeProtection.ofChecked {d mid l r low high}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (check : (Check.tyAt (d+2) (.mk (.range lo hi inc) site)).run b = .ok (.range l r,z))
    (valid : Index.State (Index.extent b) b)
    (left : (Check.boundConstAt (d+1) lo false).run b = .ok (l,mid))
    (right : (Check.boundConstAt (d+1) hi (!inc)).run mid = .ok (r,z))
    (first : ClearEndpoint c l false lo d (boundStart b) low)
    (second : ClearEndpoint c r (!inc) hi d (boundStart mid) high) :
    RangeProtection g m c lo hi inc site := by
  have afterLeft := (((Index.step _).boundConstAt lo false) (Index.Extent.refl _) valid left).2.1
  refine ⟨_,_,_,_,_,_,_,_,check,left,right,first,second,first.protectedAt valid hc selected,
    second.protectedAt afterLeft hc selected,?_⟩
  rintro rfl
  obtain ⟨_,_,_,hit,_⟩ := endpointPresent left
  exact second.reused hit

open NamedDispatch.HeaderName in
theorem callableProtection {f act}
    (inside : Nested (.mk (.range lo hi inc) site) te)
    (evidence : RecordedSuffix g m c f act (before ++ .let_ pat (some te) rhs loc :: after) tail)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .let_ pat (some te) rhs loc :: after) tail outer) :
    RangeProtection g m c lo hi inc site := by
  obtain ⟨_,_,_,_,_,_,_,_,ty,valid,left,right,first,second⟩ := inside.letBounds evidence selected body
  exact .ofChecked hc selected ty valid left right first second

open NamedDispatch.HeaderName in
theorem assignmentProtection {row : Check.ConstDef} {block}
    (inside : Nested (.mk (.range lo hi inc) site) te)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (found : c.st.consts.get? key = some row)
    (assigned : row.value = some (.mk (.block (.mk (before ++
      .let_ pat (some te) rhs loc :: after) tail block)) outer)) :
    RangeProtection g m {c with key := "", unit := row.valueUnit} lo hi inc site := by
  obtain ⟨hist⟩ := checkedHistory hc
  obtain ⟨_,_,_,_,_,_,_,_,ty,valid,left,right,_,_,first,second⟩ :=
    inside.assignmentBounds hist selected found assigned
  exact .ofChecked hc selected ty valid left right first second

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
