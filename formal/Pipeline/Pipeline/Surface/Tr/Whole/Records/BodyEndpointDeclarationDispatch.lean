import Pipeline.Surface.Tr.Whole.Records.BodyEndpointInheritance

/-! F0019, #440. A declaration can be checked more than once.
Lift the unwritten name to the original bound before separating that
occurrence from functions, formulas and specialized writes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory NamedDispatch
open BodyLimits (ScanCx RequestRoots roots)
open NamedDispatch.HeaderName (Nested)
open NamedDispatch.HeaderName.Lookup (Separate siteSignature)

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {e : Expr} {s loc pos : Span} {kind : ExprKind}
  {n i j fuel : Nat} {err : BodyLimits.Problem}

/-- Member and inferred call sites can be vacant. Specialized calls
always record a checked target, including constructors allocated while
checking type arguments. -/
theorem DispatchSite.unwritten (site : DispatchSite kind pos)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (issue : (Requirements.forValue c n s kind).issue loc .missingRecord) :
    Unwritten c (.mk kind s) pos := by
  cases site with
  | call => exact Unwritten.call hc selected issue
  | specialized =>
    intro d b w z t run _ reg post
    exact (reg.specializedGapThrough post run hc selected issue).elim
  | member hit =>
    intro d b w z t run _ reg post
    cases hit with
    | method => exact reg.methodGapThrough post run hc selected issue
    | field => exact reg.fieldGapThrough post run hc selected issue

def MissingConstructor (c : ScanCx) (kind : ExprKind) (pos : Span) : Prop :=
  (∃ p sp args, kind = .call (.mk (.path p) sp) args ∧ pos = p.span) ∧
  ∃ ty idx, c.st.resAt.get? (c.unit,pos.lo,pos.hi) = some (.ctor ty idx) ∧
    (BodyLimits.ctors c ty)[idx]? = none

theorem DispatchSite.separated (site : DispatchSite kind pos)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (seen : NameSource c (.mk kind s))
    (issue : (Requirements.forValue c n s kind).issue loc .missingRecord)
    (apart : Separate c.st c.unit pos) : MissingConstructor c kind pos := by
  obtain ⟨hist⟩ := checkedHistory hc
  obtain ⟨phase⟩ := phases hist
  have signed {name} (read : BodyLimits.resolved c pos = some (.fn name)) :
      signature (c.st.callables.get? name) ≠ none :=
    siteSignature phase selected apart ((apart.read hist selected).symm.trans read)
  cases site with
  | specialized =>
    obtain ⟨_,_,_,_,_,run,_,reg,post⟩ := seen
    exact (reg.specializedGapThrough post run hc selected issue).elim
  | member hit =>
    have miss : Requirements.ReceiverGap c pos loc := by
      cases hit with
      | field => exact Requirements.fieldInvocation issue
      | method => exact Requirements.methodInvocation issue
    obtain ⟨_,name,read,missing⟩ := miss
    obtain ⟨_,found⟩ := Option.ne_none_iff_exists'.mp (signed read)
    exact (missing.noSignature hc selected found).elim
  | @call p sp args =>
    have gap := Requirements.callGap (p := p) (x := .mk (.path p) sp) (.inl ⟨_,rfl⟩) issue
    rcases gap.unresolved hc selected with ⟨_,read,bad,_⟩ | ⟨ty,idx,read,bad⟩
    · exact (signed read bad).elim
    exact ⟨⟨_,_,_,rfl,rfl⟩,ty,idx,(apart.read hist selected).symm.trans read,bad⟩


open BodyHistory.Slots
open BodyLimits.Occurrence (Collect typeSites itemSites)
variable {te : TypeExpr} {u : Nat} {st : Check.St}

/-- Source locations for ranges checked while resolving a declaration.
These witnesses select syntax, without asking for any table entry. -/
inductive DeclarationType (st : Check.St) (u : Nat) : TypeExpr → Prop where
  | header {o iface f te} (slot : Pass.Valid st (u,o,iface,f))
      (member : te ∈ HeaderName.types f) : DeclarationType st u te
  | field {r : StructItem} {f : FieldDecl} (lt : u < st.units.size)
      (mem : Item.struct r ∈ st.units[u]!.file.items) (field : f ∈ r.fields) :
      DeclarationType st u f.ty
  | constant {a : ConstItem} (lt : u < st.units.size)
      (mem : Item.const a ∈ st.units[u]!.file.items) : DeclarationType st u a.ty
  | given {a : UseItem} {p te s} (lt : u < st.units.size)
      (mem : Item.use a ∈ st.units[u]!.file.items) (arg : Given.type p te s ∈ a.givens) :
      DeclarationType st u te
  | implArg {a : ImplItem} {te} (lt : u < st.units.size)
      (mem : Item.impl a ∈ st.units[u]!.file.items) (arg : te ∈ a.tyArgs) :
      DeclarationType st u te
  | alias {a : TypeItem} {te} (lt : u < st.units.size)
      (mem : Item.type a ∈ st.units[u]!.file.items) (decl : a.def_ = .alias te) :
      DeclarationType st u te
  | payload {a : TypeItem} {cs} {ctor : CtorDecl} {te} (lt : u < st.units.size)
      (mem : Item.type a ∈ st.units[u]!.file.items) (decl : a.def_ = .variant cs)
      (row : ctor ∈ cs) (arg : (∃ ts, ctor.payload = .positional ts ∧ te ∈ ts) ∨
        ∃ fs, ctor.payload = .named fs ∧ ∃ f ∈ fs, te = f.ty) :
      DeclarationType st u te

private theorem listSite {α : Type} {xs : List α} {x : α} {f : α → Collect}
    (mem : x ∈ xs) (grow : ∀ a, ByRole.Grows pos (f a) .resolution)
    (cost : ByRole.Cost pos (f x) 1 .resolution) : ByRole.Cost pos (xs.forM f) 1 .resolution := by
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp mem
  exact (Operand.focusByRole List.perm_middle grow cost).1

theorem DeclarationType.separate {rootsAt : RequestRoots st}
    (source : DeclarationType st u te) (hist : History g m st) (selected : roots st = .ok rootsAt)
    (cost : ByRole.Cost pos (typeSites te) 1 .resolution) : Separate st u pos := by
  cases source with
  | header slot mem =>
    exact Separate.header hist ⟨BodyLimits.roots_spanInjective selected,slot,
      (HeaderName.ofSlot slot mem cost).paid⟩
  | field lt mem field => exact Separate.field hist selected lt mem field cost
  | constant lt mem => exact Separate.constant hist selected lt mem cost
  | given lt mem arg => exact Separate.givenType hist selected lt mem arg cost
  | implArg lt mem arg => exact Separate.implArg hist selected lt mem arg cost
  | alias lt mem decl =>
    apply Separate.typeDecl hist selected lt mem
    rw [itemSites,decl]
    exact cost
  | payload lt mem decl row arg =>
    apply Separate.typeDecl hist selected lt mem
    rw [itemSites,decl]
    refine listSite row ?_ ?_
    · intro a
      cases a.payload <;> simp only <;> grow_keys
    rcases arg with ⟨_,eq,hit⟩ | ⟨_,eq,_,hit,rfl⟩
    · rw [eq]
      exact listSite hit (fun _ => ByRole.growsVisit) cost
    rw [eq]
    exact listSite hit (fun _ => ByRole.growsVisit) cost


variable {key : String} {adj : Bool} {lo hi : Expr} {inc : Bool} {outer : Span}

/-- The declaration selected here belongs to the stored expression,
not necessarily the range which started the scan. Keep the actual
vacant interval in the only remaining local case. -/
theorem ChildPath.declaredDispatch
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (source : DeclarationType c.st u te)
    (inside : Nested (.mk (.range lo hi inc) outer) te) (side : e = lo ∨ e = hi)
    (site : DispatchSite kind pos)
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk kind s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel (.value (.mk kind s)))) :
    let a := endpoint c key u
    NameBoundary g m a i j (.job a fuel (.value (.mk kind s))) ∨
      MissingConstructor a kind pos ∧
      ∃ d b z v, EndpointRun a key e d b z v ∧ Vacant e pos b z := by
  obtain ⟨_,_,_,_,writer⟩ := path.endpointRun hc stored gap
  obtain ⟨_,_,_,_,run,good,reg⟩ := writer.selectedValue selected
  have origin : NameSource (endpoint c key u) e := ⟨_,_,_,_,_,run,good,reg,.refl _⟩
  rcases path.endpointVisit origin hc selected gap with via | out
  · obtain ⟨_,_,issue⟩ := gap.compoundIssue site.compound
    have free : Unwritten (endpoint c key u) (.mk kind s) pos :=
      site.unwritten (c := endpoint c key u) hc selected issue
    have lifted : Unwritten (endpoint c key u) e pos :=
      via.elim (fun eq => eq ▸ free) (fun child => free.child child)
    have seen : NameSource (endpoint c key u) (.mk kind s) :=
      via.elim (fun eq => eq.symm ▸ origin) origin.descend
    have vacant := lifted.writer writer selected
    obtain ⟨hist⟩ := checkedHistory hc
    obtain ⟨ek,esp⟩ := e
    have apart := source.separate hist selected (inside.cost side vacant.cost checkDepth)
    exact .inr ⟨site.separated (c := endpoint c key u) hc selected seen issue apart,_,_,_,_,writer,vacant⟩
  exact .inl out

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
