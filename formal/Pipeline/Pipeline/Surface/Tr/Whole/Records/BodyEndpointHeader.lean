import Pipeline.Surface.Tr.Whole.Records.BodyEndpointDeclaration

/-! F0019, #440. Isolate a resolution in a parameter or result type.
Reusing the signature does not spend a second source occurrence. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open ConstantRows (separateAt)

namespace HeaderName

variable {sp : Span} {st : St} {u n : Nat} {i : Item} {f h : FnItem}
  {te : TypeExpr} {b z : St} {g : Graph} {m : String}

def types (f : FnItem) : List TypeExpr :=
  f.params.map (fun | .mk _ t _ => t) ++ [f.ret]

theorem sites (f : FnItem) :
    BodyLimits.Occurrence.signature f.params f.ret = (types f).forM typeSites := by
  unfold BodyLimits.Occurrence.signature types
  rw [loop (g := fun p => typeSites (match p with | .mk _ t _ => t))
    (by intro p; cases p; rfl)]
  simp [List.forM_append,List.forM_map]

private theorem inItem (room : ByRole.Room sp (itemSites i) n .resolution)
    (mem : f ∈ functions i) :
    ByRole.Room sp ((functions i).forM functionSites) n .resolution := by
  cases i <;> try contradiction
  case fn =>
    simpa [functions,itemSites] using room
  case struct =>
    rw [itemSites,loop (g := fun f => typeSites f.ty) (by intro; rfl)] at room
    exact (room.split (ByRole.growsList fun _ => ByRole.growsVisit)
      (ByRole.growsList fun _ => ByRole.growsFunction)).2
  case impl =>
    rw [itemSites] at room
    exact ((room.split (i := 0) (j := 0) (by site_growth) (by site_growth)).2.split
      (ByRole.growsList fun _ => ByRole.growsVisit)
      (ByRole.growsList fun _ => ByRole.growsFunction)).2

private theorem row (room : ByRole.Room sp (itemSites i) n .resolution)
    (mem : f ∈ functions i) : ByRole.Room sp (functionSites f) n .resolution := by
  exact (inItem room mem).each (fun _ => ByRole.growsFunction) _ mem

structure Source (st : St) (u : Nat) (f : FnItem) (sp : Span) : Prop where
  unit : u < st.units.size
  listed : f ∈ sourceFns st u
  paid : ByRole.Cost sp (BodyLimits.Occurrence.signature f.params f.ret) 1 .resolution

theorem ofType (unit : u < st.units.size) (listed : f ∈ sourceFns st u)
    (mem : te ∈ types f) (spent : ByRole.Cost sp (typeSites te) 1 .resolution) : Source st u f sp := by
  refine ⟨unit,listed,?_⟩
  rw [sites]
  obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp mem
  rw [eq]
  exact (Operand.focusByRole (f := typeSites) List.perm_middle
    (fun _ => ByRole.growsVisit) spent).1

theorem ofSlot {o iface} (slot : Pass.Valid st (u,o,iface,f))
    (mem : te ∈ types f) (spent : ByRole.Cost sp (typeSites te) 1 .resolution) : Source st u f sp :=
  ofType (List.mem_range.mp slot.1) ((fromFile st u).subset
    (List.mem_map.mpr ⟨_,slot.2,rfl⟩)) mem spent

/-- The effective key can be shared with another header. Locate the
source occurrence by its endpoint expression, without comparing keys. -/
theorem ofEndpoint {o iface lo hi inc s e}
    (slot : Pass.Valid st (u,o,iface,f))
    (mem : TypeExpr.mk (.range lo hi inc) s ∈ types f)
    (side : e = lo ∨ e = hi) (vacant : Vacant e sp b z) : Source st u f sp := by
  apply ofSlot slot mem
  unfold typeSites
  change ByRole.Cost sp (BodyLimits.Occurrence.visit ((checkDepth-1)+1)
    (.ty (.mk (.range lo hi inc) s))) 1 .resolution
  rw [BodyLimits.Occurrence.visit]
  rcases side with rfl | rfl
  · exact ByRole.Cost.seq (vacant.cost _) ByRole.growsVisit
  exact ByRole.Cost.seq ByRole.growsVisit (vacant.cost _)

variable {rs : BodyLimits.RequestRoots st}

theorem Source.other (src : Source st u f sp) (inj : BodyLimits.SpanInjective st)
    (mem : h ∈ sourceFns st u) (ne : f ≠ h) :
    ByRole.Room sp (functionSites h) 0 .resolution := by
  obtain ⟨i,left,owner⟩ := List.mem_flatMap.mp src.listed
  obtain ⟨j,right,other⟩ := List.mem_flatMap.mp mem
  have room := ByRole.fileRoom (role := .resolution) inj src.unit sp
  have all := room.each (fun _ => ByRole.growsItem) i left
  have used : ¬ ByRole.Room sp (functionSites f) 0 .resolution := fun zero =>
    Nat.not_succ_le_zero 0 ((zero.split ByRole.costSignature ByRole.growsVisit).1.bound src.paid)
  by_cases same : i = j
  · subst j
    exact separateAt (fun _ => ByRole.growsFunction) (inItem all owner) owner used other ne
  exact row (separateAt (fun _ => ByRole.growsItem) room left
    (fun zero => used (row zero owner)) right same) other

theorem Source.partition (src : Source st u f sp) (inj : BodyLimits.SpanInjective st) :
    ByRole.Room sp ((types f).forM typeSites) 1 .resolution ∧
    ByRole.Apart sp (bodySites f) .resolution := by
  obtain ⟨i,left,owner⟩ := List.mem_flatMap.mp src.listed
  have all := (ByRole.fileRoom (role := .resolution) inj src.unit sp).each
    (fun _ => ByRole.growsItem) i left
  have pair := (row all owner).split src.paid ByRole.growsVisit
  rw [← sites]
  exact ⟨pair.1,pair.2.none ByRole.growsVisit⟩

/-- Separate by position, even if an equal type occurs elsewhere
in the list. The result type is last, after the explicit parameters. -/
theorem Source.siblings {ls rest : List TypeExpr} (src : Source st u f sp)
    (inj : BodyLimits.SpanInjective st) (atType : types f = ls ++ te :: rest)
    (vacant : VacantType te sp b z) :
    ByRole.Room sp (typeSites te) 1 .resolution ∧
    ∀ t ∈ ls ++ rest, ByRole.Apart sp (typeSites t) .resolution := by
  have room := (src.partition inj).1
  rw [atType] at room
  exact (Operand.focusByRole (f := typeSites) List.perm_middle
    (fun _ => ByRole.growsVisit) (vacant.cost checkDepth)).2 room

theorem Source.bodies (src : Source st u f sp) (inj : BodyLimits.SpanInjective st)
    (mem : h ∈ sourceFns st u) : ByRole.Apart sp (bodySites h) .resolution := by
  by_cases same : f = h
  · subst h; exact (src.partition inj).2
  exact (ByRole.bodyRoom (src.other inj mem same)).none ByRole.growsVisit

theorem Source.assignment {hist : History g m st} {name x} {r : Check.ConstDef}
    (src : Source st u f sp) (phase : Phases hist) (inj : BodyLimits.SpanInjective st)
    (found : st.consts.get? name = some r) (value : r.value = some x) :
    Good ((ordinaryName u sp).home r.valueUnit) x := by
  apply child.expr (d := checkDepth)
  intro live
  have same : r.valueUnit = u := live.1
  subst u
  obtain ⟨_,i,left,owner⟩ := ConstantRows.assignmentItem phase found value
  obtain ⟨j,right,mem⟩ := List.mem_flatMap.mp src.listed
  have ne : j ≠ i := by rintro rfl; cases owner <;> contradiction
  have room := ByRole.fileRoom (role := .resolution) inj src.unit sp
  have free := separateAt (fun _ => ByRole.growsItem) room right
    (fun zero => Nat.not_succ_le_zero 0
      (((row zero mem).split ByRole.costSignature ByRole.growsVisit).1.bound src.paid)) left ne
  exact (owner.roomAt free).none ByRole.growsVisit

/-- No queued method, synthetic law or direct job can supply a
specialized name for an occurrence paid for by a header. -/
theorem Source.ordinary (src : Source st u f sp) (hist : History g m st)
    (selected : BodyLimits.roots st = .ok rs) (key : String) :
    st.monoRes.get? (key,u,sp.lo,sp.hi) = none := by
  have inj := BodyLimits.roots_spanInjective selected
  obtain ⟨phase⟩ := phases hist
  have unique := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  apply Classical.byContradiction
  intro hit
  obtain ⟨j,mem,q,found,_,write⟩ := resolutionOrigin phase inj unique hit
  obtain ⟨same,used⟩ := write.occurrence (sp := sp)
  have listed := (write.source (lines phase unique mem) found).2
  rw [same] at listed
  exact used (src.bodies inj listed)

/-- This reduces the lookup even when the reader is specialized
and the first writer has already returned to another unit. -/
theorem Source.read {c : BodyLimits.ScanCx} {roots : BodyLimits.RequestRoots c.st}
    (src : Source c.st u f sp) (hist : History g m c.st)
    (selected : BodyLimits.roots c.st = .ok roots) (key : String) :
    BodyLimits.resolved (endpoint c key u) sp = c.st.resAt.get? (u,sp.lo,sp.hi) := by
  change (c.st.monoRes.get? (c.st.boundOwner key,u,sp.lo,sp.hi)).orElse _ = _
  rw [src.ordinary hist selected]
  rfl

/-- The remaining failure would have to be an actual ordinary entry.
The function and constructor alternatives retain their original site. -/
theorem Source.gap {c : BodyLimits.ScanCx} {roots : BodyLimits.RequestRoots c.st} {key loc}
    (src : Source c.st u f sp) (hc : Check.checkModel g m true = .ok c.st)
    (selected : BodyLimits.roots c.st = .ok roots)
    (bad : Requirements.CallGap (endpoint c key u) sp loc) :
    (∃ name, c.st.resAt.get? (u,sp.lo,sp.hi) = some (.fn name) ∧
      BodyHistory.signature (c.st.callables.get? name) = none ∧ loc = sp) ∨
    ∃ t i, c.st.resAt.get? (u,sp.lo,sp.hi) = some (.ctor t i) ∧
      (BodyLimits.ctors (endpoint c key u) t)[i]? = none := by
  obtain ⟨hist⟩ := checkedHistory hc
  have cause := bad.unresolved hc selected
  simp only [src.read (c := c) hist selected] at cause
  exact cause

end HeaderName
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
