import Pipeline.Surface.Tr.Whole.Records.BodyEndpointOnce
import Pipeline.Surface.Tr.Whole.Records.BodyExprRegistry

/-! F0019, #440. The checker can read other declarations while checking
a header. Only direct items can supply the ordinary header, so no lazy
method registration can revisit its resolution occurrence. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyLimits (SpanInjective)
open BodyExpr (DirectItem)
open BodyExpr.Registry (Indexed Stamped)
open ConstantRows (separateAt)

variable {st s : St} {u v : Nat} {sp : Span} {h : Header} {i : Item}

structure Owner (st : St) (u : Nat) (sp : Span) (h : Header) : Prop where
  inj : SpanInjective st
  slot : Pass.Valid st (u,h)
  paid : Uses sp h.2.2

namespace Owner

theorem apart (own : Owner st u sp h) (mem : i ∈ st.units[v]!.file.items)
    (other : h.2.2 ∈ functions i → ¬ DirectItem {st with cur := v} i) :
    child ((ordinaryName u sp).home v) (itemSites i) := by
  intro live
  have same : v = u := live.1
  subst v
  obtain ⟨j,src,fn,direct⟩ := BodyExpr.headerSource (st := st) (unit := u)
    (List.mem_map.mpr ⟨h,own.slot.2,rfl⟩)
  have ne : j ≠ i := by rintro rfl; exact other fn direct
  have room := ByRole.fileRoom (role := .resolution) (u := u) own.inj (List.mem_range.mp own.slot.1) sp
  exact (separateAt (fun _ => ByRole.growsItem) room src
    (usedItem fn own.paid) mem ne).none ByRole.growsItem

theorem declaration (own : Owner st u sp h) (mem : i ∈ st.units[v]!.file.items)
    (empty : functions i = []) : Good ((ordinaryName u sp).home v) i :=
  (own.apart mem (by simp [empty])).noFunctions empty

private theorem methods {k : FocusAt true} {fs : List FnItem}
    (free : child k (fs.forM functionSites)) : Good k fs := by
  intro f mem
  have one := free.each (fun _ => ByRole.growsFunction) _ mem
  have param := (one.split ByRole.costSignature ByRole.growsVisit).1.signature (f := f)
  exact ⟨param.1,param.2,fun _ => trivial⟩

/-- An ordinary derived method can live in the very struct whose
fields are checked earlier. Separate those fields inside the item. -/
theorem fields (own : Owner st u sp h) {r : StructItem}
    (mem : Item.struct r ∈ st.units[v]!.file.items) :
    Good ((ordinaryName u sp).home v) r.fields := by
  apply child.goodFields
  intro live
  have same : v = u := live.1
  subst v
  by_cases found : h.2.2 ∈ r.derived
  · have room := (ByRole.fileRoom (role := .resolution) (u := u) own.inj
      (List.mem_range.mp own.slot.1) sp).each (fun _ => ByRole.growsItem) _ mem
    rw [itemSites,loop (g := fun f => typeSites f.ty) (by intro; rfl)] at room
    have cost : ByRole.Cost sp (r.derived.forM functionSites) 1 .resolution := by
      intro x y run
      apply Nat.lt_of_not_ge
      intro le
      have zero : ByRole.Room sp (r.derived.forM functionSites) 0 .resolution := ⟨x,y,run,le⟩
      have fn := zero.each (fun _ => ByRole.growsFunction) _ found
      exact Nat.not_succ_le_zero 0 ((fn.split ByRole.costSignature ByRole.growsVisit).1.bound own.paid)
    exact (room.split (ByRole.growsList fun _ => ByRole.growsVisit) cost).1.none
      (ByRole.growsList fun _ => ByRole.growsVisit)
  have free := own.apart mem (fun hit => (found hit).elim)
  rw [itemSites,loop (g := fun f => typeSites f.ty) (by intro; rfl)] at free
  exact (free.split (ByRole.growsList fun _ => ByRole.growsVisit)
    (ByRole.growsList fun _ => ByRole.growsFunction)).1 live

theorem genericStruct (own : Owner st u sp h) {r : StructItem}
    (mem : Item.struct r ∈ st.units[v]!.file.items) (generic : r.typeParams.isEmpty = false) :
    Good ((ordinaryName u sp).home v) r := by
  have free := own.apart mem (by simp [DirectItem,generic])
  rw [itemSites,loop (g := fun f => typeSites f.ty) (by intro; rfl)] at free
  have pair := free.split (ByRole.growsList fun _ => ByRole.growsVisit)
    (ByRole.growsList fun _ => ByRole.growsFunction)
  exact ⟨pair.1.goodFields,methods pair.2⟩

theorem stamped (own : Owner st u sp h) {imp : ImplItem} (src : Stamped st v imp) :
    Good ((ordinaryName u sp).home v) imp := by
  have free := own.apart src.1.2 (by simp [DirectItem,src.2])
  rw [itemSites] at free
  have args := (free.split (by site_growth) (by site_growth)).2.split
    (by site_growth) (ByRole.growsList fun _ => ByRole.growsFunction)
  exact ⟨fun _ mem => child.ty (args.1.each (fun _ => ByRole.growsVisit) _ mem),methods args.2⟩

theorem registries (own : Owner st u sp h) (idx : Indexed st s) :
    Good (ordinaryName u sp) s.genericImpls ∧ Good (ordinaryName u sp) s.builtinImpls := by
  constructor
  · rintro name xs hit ⟨v,imp⟩ mem
    exact own.stamped (idx.1 name xs hit v imp mem)
  · rintro ⟨v,imp⟩ mem
    exact own.stamped (idx.2.1 v imp mem)

theorem registered {g m} {hist : History g m st} (own : Owner st u sp h)
    (phase : Phases hist) :
    Good (ordinaryName u sp) phase.declared.genericImpls ∧
    Good (ordinaryName u sp) phase.declared.builtinImpls :=
  own.registries (BodyExpr.Registry.registered phase)

theorem ofRegistration {a : St} {rs : BodyLimits.RequestRoots st}
    (selected : BodyLimits.roots st = .ok rs) (reg : Pass.Registration a s (u,h))
    (used : Uses sp h.2.2) (later : Pass.Trail s st) : Owner st u sp h := by
  cases reg with
  | install _ valid _ _ _ _ stage =>
    exact ⟨BodyLimits.roots_spanInjective selected,
      (stage.trail.env.trans later.env).valid.mpr valid,used⟩

/-- Inherited model settings and imported givens come from source
items without any callable headers, even when they share a unit. -/
theorem inputs {g m} (own : Owner st u sp h) (hist : History g m st) :
    Good (ordinaryName u sp) st.model ∧
      ∀ j, Good ((ordinaryName u sp).home j) st.units[j]!.used := by
  have src := hist.input
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at src
  suffices ∀ {s : St}, resolve g m = .ok s → s.units = st.units →
      Good (ordinaryName u sp) s.model ∧
        ∀ j, Good ((ordinaryName u sp).home j) s.units[j]!.used from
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
  have link := linked units
  constructor
  · intro e mem
    obtain ⟨item,source,entry⟩ := modelEntry model e mem
    rw [← link.entry,eq] at source
    exact (show Good ((ordinaryName u sp).home 0) item from own.declaration source rfl) e entry
  · intro j
    change Good ((ordinaryName u sp).home j) us[j]!.used
    by_cases lt : j < us.size
    · rintro ⟨item,i⟩ hit
      obtain ⟨_,mem,_⟩ := link.origin j lt item i hit
      rw [eq] at mem
      exact own.declaration mem rfl
    rw [getElem!_neg us j lt]
    exact Good.none

end Owner

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
