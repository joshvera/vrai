import Pipeline.Surface.Tr.Whole.Records.BodyEndpointSites

/-! F0019, #440. Follow a failing field or method in an endpoint.
Use the actual receiver and argument visits for recursive failures.
A local failure must leave the member name unwritten. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx RequestRoots roots)
open NamedDispatch (MemberSite)
open NamedDispatch.HeaderName.Lookup (Separate siteSignature)

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {kind : ExprKind} {sp pos : Span} {i n j : Nat} {err : BodyLimits.Problem} {leaf : Child}

theorem NamedDispatch.HeaderName.Lookup.Separate.read
    (own : Separate c.st c.unit pos) (hist : History g m c.st)
    (selected : roots c.st = .ok rs) :
    BodyLimits.resolved c pos = c.st.resAt.get? (c.unit,pos.lo,pos.hi) := by
  change (c.st.monoRes.get? (c.key,c.unit,pos.lo,pos.hi)).orElse _ = _
  cases hit : c.st.monoRes.get? (c.key,c.unit,pos.lo,pos.hi) with
  | none => rfl
  | some r =>
    obtain ⟨phase⟩ := phases hist
    have unique := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
    obtain ⟨j,mem,q,found,_,write⟩ := resolutionOrigin phase
      (BodyLimits.roots_spanInjective selected) unique (Option.ne_none_iff_exists'.mpr ⟨r,hit⟩)
    obtain ⟨same,used⟩ := write.occurrence (sp := pos)
    have listed := (write.source (lines phase unique mem) found).2
    rw [same] at listed
    exact (used (own.bodies listed)).elim

/-- An endpoint can be nested in a type instantiated after declaration
checking. Separation excludes both specialized shadowing and a
formula reference installed during model lowering. -/
theorem EndpointValue.memberGap (seen : EndpointValue c c.st (.mk kind sp))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (site : MemberSite kind pos)
    (gap : Frontier err i (.job c n (.value (.mk kind sp)))) :
    (∃ d b w z, ValueRun d b (.mk kind sp) w z ∧ EndpointRegion c c.st b z ∧
      NamedDispatch.Vacant (.mk kind sp) pos b z) ∧
    ¬ Separate c.st c.unit pos := by
  have form : CompoundForm kind := by cases site <;> constructor
  obtain ⟨loc,_,issue⟩ := gap.compoundIssue form
  obtain ⟨d,b,w,z,run,_,reg⟩ := seen
  refine ⟨⟨d,b,w,z,run,reg,?_⟩,?_⟩
  · cases site with
    | field => exact reg.fieldGap run hc selected issue
    | method => exact reg.methodGap run hc selected issue
  intro separate
  have fail : Requirements.ReceiverGap c pos loc := by
    cases site with
    | field => exact Requirements.fieldInvocation issue
    | method => exact Requirements.methodInvocation issue
  obtain ⟨_,name,read,missing⟩ := fail
  obtain ⟨hist⟩ := checkedHistory hc
  obtain ⟨p⟩ := phases hist
  rw [separate.read hist selected] at read
  have signed := siteSignature p selected separate (name := name) read
  cases found : signature (c.st.callables.get? name) with
  | none => exact signed found
  | some => exact missing.noSignature hc selected found

/-- A smaller path resumes at a checked operand or at the invoked
body. Keep the same end of the path and the exact diagnostic. -/
def MemberChild (c : ScanCx) (i j : Nat) (leaf : Child) : Prop :=
  (∃ k fuel x, k < i ∧ EndpointValue c c.st x ∧ ChildPath k (.job c fuel (.value x)) j leaf) ∨
  ∃ k child, k < i ∧ StatementSlot.BlockTarget c.st child ∧ ChildPath k child j leaf

theorem MemberChild.strict (next : MemberChild c i j leaf) : j < i := by
  rcases next with ⟨_,_,_,lt,_,path⟩ | ⟨_,_,lt,_,path⟩ <;>
    exact Nat.lt_of_le_of_lt path.depthLE lt

theorem EndpointValue.memberPath (seen : EndpointValue c c.st (.mk kind sp))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (site : MemberSite kind pos)
    (path : ChildPath i (.job c n (.value (.mk kind sp))) j leaf) (gap : Frontier err j leaf) :
    MemberChild c i j leaf ∨
      j = i ∧ leaf = .job c n (.value (.mk kind sp)) ∧
      (∃ d b w z, ValueRun d b (.mk kind sp) w z ∧ EndpointRegion c c.st b z ∧
        NamedDispatch.Vacant (.mk kind sp) pos b z) ∧ ¬ Separate c.st c.unit pos := by
  cases path with
  | here => exact .inr ⟨rfl,rfl,seen.memberGap hc selected site gap⟩
  | down edge tail =>
    left
    cases site with
    | field =>
      obtain ⟨rfl,target | ⟨value,fuel,rest⟩⟩ := seen.fieldPath edge tail gap
      · exact .inr ⟨_,_,Nat.lt_succ_self _,target,tail⟩
      exact .inl ⟨_,_,_,Nat.lt_succ_self _,value,rest⟩
    | method =>
      obtain ⟨rfl,target | ⟨x,fuel,value,rest⟩⟩ := seen.methodPath edge tail gap
      · exact .inr ⟨_,_,Nat.lt_succ_self _,target,tail⟩
      exact .inl ⟨_,_,_,Nat.lt_succ_self _,value,rest⟩

open BodyLimits.Occurrence (typeSites)
open NamedDispatch.HeaderName (Nested)

variable {code : String} {u : Nat} {adj inc : Bool}
  {lo hi : Expr} {s : Span} {te : TypeExpr}

/-- The bound alternative of RecursiveSite supplies exactly this
payload and path. Retain a local failure only at its original depth. -/
theorem ChildPath.memberBound
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? code = some (.mk kind sp,u,adj))
    (site : MemberSite kind pos)
    (path : ChildPath i (.job (endpoint c code u) n (.value (.mk kind sp))) j leaf)
    (gap : Frontier err j leaf) :
    MemberChild (endpoint c code u) i j leaf ∨
      j = i ∧ leaf = .job (endpoint c code u) n (.value (.mk kind sp)) ∧
      (∃ d b w z, ValueRun d b (.mk kind sp) w z ∧ EndpointRegion (endpoint c code u) c.st b z ∧
        NamedDispatch.Vacant (.mk kind sp) pos b z) ∧ ¬ Separate c.st u pos := by
  obtain ⟨_,_,_,_,run⟩ := path.endpointRun hc stored gap
  exact (run.selectedValue selected).memberPath hc selected site path gap

local notation "walk" => BodyLimits.Occurrence.visit

theorem NamedDispatch.HeaderName.Nested.cost (inside : Nested (.mk (.range lo hi inc) s) te)
    (side : Expr.mk kind sp = lo ∨ Expr.mk kind sp = hi)
    (paid : ∀ n, ByRole.Cost pos (walk n (.expr (.mk kind sp))) 1 .resolution) :
    ∀ n, ByRole.Cost pos (walk n (.ty te)) 1 .resolution := by
  induction inside with
  | here =>
    rintro (_|n)
    · intro _ _ bad; contradiction
    rw [BodyLimits.Occurrence.visit]
    rcases side with rfl | rfl
    · exact ByRole.Cost.seq (paid n) ByRole.growsVisit
    exact ByRole.Cost.seq ByRole.growsVisit (paid n)
  | child node mem _ ih =>
    rintro (_|n)
    · intro _ _ bad; contradiction
    rw [node.sites]
    obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp mem
    rw [eq]
    exact (Operand.focusByRole (f := fun t => walk n (.ty t)) List.perm_middle
      (fun _ => ByRole.growsVisit) (ih n)).1

/-- A field or method selected from either side of a declared range
must continue to a child. Charge the site in the writer's unit even
when a different specialization or declaration read the same key. -/
theorem ChildPath.declarationMember
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? code = some (.mk kind sp,u,adj))
    (site : MemberSite kind pos) (side : Expr.mk kind sp = lo ∨ Expr.mk kind sp = hi)
    (inside : Nested (.mk (.range lo hi inc) s) te)
    (source : ByRole.Cost pos (typeSites te) 1 .resolution → Separate c.st u pos)
    (path : ChildPath i (.job (endpoint c code u) n (.value (.mk kind sp))) j leaf)
    (gap : Frontier err j leaf) : MemberChild (endpoint c code u) i j leaf := by
  rcases path.memberBound hc selected stored site gap with
    next | ⟨_,_,⟨_,_,_,_,_,_,vacant⟩,excluded⟩
  · exact next
  exact (excluded (source (inside.cost side vacant.cost checkDepth))).elim

theorem ChildPath.fieldBound
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? code = some (.mk kind sp,u,adj))
    (site : MemberSite kind pos) (side : Expr.mk kind sp = lo ∨ Expr.mk kind sp = hi)
    {r : StructItem} {f : FieldDecl} (lt : u < c.st.units.size)
    (mem : Item.struct r ∈ c.st.units[u]!.file.items) (field : f ∈ r.fields)
    (inside : Nested (.mk (.range lo hi inc) s) f.ty)
    (path : ChildPath i (.job (endpoint c code u) n (.value (.mk kind sp))) j leaf)
    (gap : Frontier err j leaf) : MemberChild (endpoint c code u) i j leaf := by
  obtain ⟨hist⟩ := checkedHistory hc
  exact path.declarationMember hc selected stored site side inside
    (Separate.field hist selected lt mem field) gap

theorem ChildPath.headerBound
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? code = some (.mk kind sp,u,adj))
    (site : MemberSite kind pos) (side : Expr.mk kind sp = lo ∨ Expr.mk kind sp = hi)
    {o iface f} (slot : Pass.Valid c.st (u,o,iface,f))
    (mem : te ∈ NamedDispatch.HeaderName.types f) (inside : Nested (.mk (.range lo hi inc) s) te)
    (path : ChildPath i (.job (endpoint c code u) n (.value (.mk kind sp))) j leaf)
    (gap : Frontier err j leaf) : MemberChild (endpoint c code u) i j leaf := by
  obtain ⟨hist⟩ := checkedHistory hc
  refine path.declarationMember hc selected stored site side inside (fun cost => ?_) gap
  have paid := NamedDispatch.HeaderName.ofSlot slot mem cost
  exact Separate.header hist ⟨BodyLimits.roots_spanInjective selected,slot,paid.paid⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
