import Pipeline.Surface.Tr.Whole.Records.BodyEndpointModel

/-! F0019, #440. Locate a declaration endpoint by its source occurrence.
A field and a derived method, or a constant assignment and a model
setting, can belong to the same item. Separate them inside that item. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup.Separate
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open ConstantRows (separateAt)

variable {st : St} {g : Graph} {m : String} {hist : History g m st}
  {u : Nat} {sp : Span} {i : Item} {rs : BodyLimits.RequestRoots st}

private def Settings (k : FocusAt true) : Item → Prop
  | .model a => Good k a
  | .spec a => Good k a
  | _ => True

private theorem settingsOf {k : FocusAt true} {j : Item}
    (free : child k (itemSites j)) : Settings k j := by
  cases j <;> first | trivial | exact free.noFunctions rfl

private theorem resolved (hist : History g m st)
    (ok : ∀ {a}, Item.model a ∈ st.units[0]!.file.items →
      Good ((ordinaryName u sp).home 0) a) : Good (ordinaryName u sp) st.model := by
  have src := hist.input
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at src
  suffices ∀ {s : St}, resolve g m = .ok s → s.units = st.units → Good (ordinaryName u sp) s.model from
    this (s := BodyEntry.recordingStart st) src rfl
  intro s start eq
  unfold resolve at start
  split at start <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult start
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨f,_⟩,_,c⟩ := bindResult b
  obtain ⟨rm,model,d⟩ := bindResult c
  obtain ⟨us,units,last⟩ := bindResult d
  cases last
  change us = st.units at eq
  intro e mem
  obtain ⟨item,source,entry⟩ := modelEntry model e mem
  rw [← (linked units).entry,eq] at source
  exact ok source e entry

private theorem ofItem (hist : History g m st) (selected : BodyLimits.roots st = .ok rs)
    (lt : u < st.units.size) (mem : i ∈ st.units[u]!.file.items)
    (paid : ¬ ByRole.Room sp (itemSites i) 0 .resolution)
    (localSite : ByRole.Room sp (itemSites i) 1 .resolution →
      Settings ((ordinaryName u sp).home u) i ∧
      ∀ f ∈ functions i, ByRole.Room sp (bodySites f) 0 .resolution) :
    Separate st u sp := by
  have file := ByRole.fileRoom (role := .resolution) (BodyLimits.roots_spanInjective selected) lt sp
  have here := localSite (file.each (fun _ => ByRole.growsItem) i mem)
  have other {j : Item} := separateAt (j := j) (fun _ => ByRole.growsItem) file mem paid
  have settings : ∀ {v : Nat} {j : Item}, j ∈ st.units[v]!.file.items → Settings ((ordinaryName u sp).home v) j := by
    intro v j found
    by_cases eq : v = u
    · subst v
      by_cases same : i = j
      · exact same ▸ here.1
      exact settingsOf fun _ => (other found same).none ByRole.growsItem
    exact settingsOf fun live => (eq live.1).elim
  refine ⟨resolved hist (fun h => settings h),fun h => settings h,?_⟩
  intro f listed
  obtain ⟨j,found,fn⟩ := List.mem_flatMap.mp listed
  by_cases same : i = j
  · subst j
    exact (here.2 f fn).none ByRole.growsVisit
  exact (ByRole.itemRoom (other found same) f fn).none ByRole.growsVisit

/-- A lazy implementation need not have an ordinary registered slot.
Its signature still spends its own occurrence in the declaring file. -/
theorem sourceHeader {f : FnItem} (hist : History g m st) (selected : BodyLimits.roots st = .ok rs)
    (src : HeaderName.Source st u f sp) : Separate st u sp := by
  have inj := BodyLimits.roots_spanInjective selected
  obtain ⟨i,mem,fn⟩ := List.mem_flatMap.mp src.listed
  have other {v j} (found : j ∈ st.units[v]!.file.items) (empty : functions j = []) :
      Good ((ordinaryName u sp).home v) j := by
    apply child.noFunctions _ empty
    intro live
    have same : v = u := live.1
    subst v
    have ne : i ≠ j := by rintro rfl; rw [empty] at fn; contradiction
    exact (separateAt (fun _ => ByRole.growsItem) (ByRole.fileRoom inj src.unit sp)
      mem (usedItem fn src.paid) found ne).none ByRole.growsItem
  exact ⟨resolved hist (fun h => other h rfl),fun h => other h rfl,fun h => src.bodies inj h⟩

variable {te : TypeExpr}

theorem constant (hist : History g m st) (selected : BodyLimits.roots st = .ok rs)
    {a : ConstItem} (lt : u < st.units.size) (mem : Item.const a ∈ st.units[u]!.file.items)
    (cost : ByRole.Cost sp (typeSites a.ty) 1 .resolution) : Separate st u sp := by
  refine ofItem hist selected lt mem ?_ (fun _ => ⟨trivial,by simp [functions]⟩)
  rw [itemSites]
  intro zero
  exact Nat.not_succ_le_zero 0 ((zero.split ByRole.growsVisit
    (ByRole.growsOpt fun _ => ByRole.growsVisit)).1.bound cost)

theorem typeDecl (hist : History g m st) (selected : BodyLimits.roots st = .ok rs)
    {a : TypeItem} (lt : u < st.units.size) (mem : Item.type a ∈ st.units[u]!.file.items)
    (cost : ByRole.Cost sp (itemSites (.type a)) 1 .resolution) : Separate st u sp :=
  ofItem hist selected lt mem (fun zero => Nat.not_succ_le_zero 0 (zero.bound cost))
    (fun _ => ⟨trivial,by simp [functions]⟩)

theorem field (hist : History g m st) (selected : BodyLimits.roots st = .ok rs)
    {r : StructItem} {f : FieldDecl}
    (lt : u < st.units.size) (mem : Item.struct r ∈ st.units[u]!.file.items)
    (member : f ∈ r.fields) (cost : ByRole.Cost sp (typeSites f.ty) 1 .resolution) :
    Separate st u sp := by
  have spent : ByRole.Cost sp (r.fields.forM fun a => typeSites a.ty) 1 .resolution := by
    obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp member
    rw [eq]
    exact (Operand.focusByRole (f := fun a : FieldDecl => typeSites a.ty)
      List.perm_middle (fun _ => ByRole.growsVisit) cost).1
  refine ofItem hist selected lt mem ?_ ?_ <;>
    rw [itemSites,loop (g := fun a => typeSites a.ty) (by intro; rfl)]
  · intro zero
    exact Nat.not_succ_le_zero 0 ((zero.split spent
      (ByRole.growsList fun _ => ByRole.growsFunction)).1.bound spent)
  intro room
  have rows := (room.split spent (ByRole.growsList fun _ => ByRole.growsFunction)).2
  exact ⟨trivial,fun _ fn => ByRole.bodyRoom (rows.each (fun _ => ByRole.growsFunction) _ fn)⟩

/-- A constant may be assigned by an inherited model entry. Only a
setting could feed a direct name to model lowering, and a setting
cannot be the constant entry that paid for the occurrence. -/
theorem assignment {key : String} {row : Check.ConstDef} {x : Expr}
    (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (found : st.consts.get? key = some row) (value : row.value = some x)
    (cost : ByRole.Cost sp (exprSites x) 1 .resolution) : Separate st row.valueUnit sp := by
  obtain ⟨lt,i,mem,src⟩ := ConstantRows.assignmentItem p found value
  refine ofItem hist selected lt mem (fun zero =>
    Nat.not_succ_le_zero 0 ((src.roomAt zero).bound cost)) ?_
  intro room
  refine ⟨?_,by cases src <;> simp [functions]⟩
  cases src with
  | inline | imported => trivial
  | model hit =>
    rw [itemSites] at room
    intro entry inside
    cases entry <;> try trivial
    case set =>
      have grow : ∀ a, ByRole.Grows sp (entrySites a) .resolution := by
        intro a; cases a <;> simp only [entrySites,exprSites,typeSites] <;> grow_keys
      have apart := separateAt grow room hit
        (fun zero => Nat.not_succ_le_zero 0 (zero.bound cost)) inside (by simp)
      exact child.expr (d := checkDepth) fun _ => apart.none ByRole.growsVisit

theorem givenType (hist : History g m st) (selected : BodyLimits.roots st = .ok rs)
    {a : UseItem} {path loc} (lt : u < st.units.size) (mem : Item.use a ∈ st.units[u]!.file.items)
    (member : Given.type path te loc ∈ a.givens)
    (cost : ByRole.Cost sp (typeSites te) 1 .resolution) : Separate st u sp := by
  refine ofItem hist selected lt mem ?_ (fun _ => ⟨trivial,by simp [functions]⟩)
  rw [itemSites]
  intro zero
  have empty := zero.each (by intro e; cases e <;> exact ByRole.growsVisit) _ member
  exact Nat.not_succ_le_zero 0 (empty.bound cost)

/-- Concrete patterns in an impl head may trigger a type lookup in
the declaration unit, with methods stored on that same impl. -/
theorem implArg (hist : History g m st) (selected : BodyLimits.roots st = .ok rs)
    {a : ImplItem} (lt : u < st.units.size) (mem : Item.impl a ∈ st.units[u]!.file.items)
    (arg : te ∈ a.tyArgs) (cost : ByRole.Cost sp (typeSites te) 1 .resolution) :
    Separate st u sp := by
  have spent : ByRole.Cost sp (a.tyArgs.forM typeSites) 1 .resolution := by
    obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp arg
    rw [eq]
    exact (Operand.focusByRole (f := typeSites) List.perm_middle (fun _ => ByRole.growsVisit) cost).1
  have parts {n} (room : ByRole.Room sp (itemSites (.impl a)) n .resolution) :
      ByRole.Room sp (a.tyArgs.forM typeSites) n .resolution ∧
      ByRole.Room sp (a.items.forM functionSites) (n-1) .resolution := by
    rw [itemSites] at room
    exact (room.split (i := 0) (j := 0) (by site_growth) (by site_growth)).2.split
      spent (ByRole.growsList fun _ => ByRole.growsFunction)
  refine ofItem hist selected lt mem (fun zero =>
    Nat.not_succ_le_zero 0 ((parts zero).1.bound spent)) ?_
  intro room
  exact ⟨trivial,fun _ fn => ByRole.bodyRoom ((parts room).2.each (fun _ => ByRole.growsFunction) _ fn)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup.Separate
