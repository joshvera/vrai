import Pipeline.Surface.Tr.Preservation.ScalarIRFaults

/-! # Experimental #249, finite expansion faults with safe proper prefixes

Traces are newest first. Removing a nonempty list of newer states
leaves a proper chronological prefix, which must still include reset.
This is a path property and makes no assumption about search order.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open Pipeline (Model)
open Pipeline.Witness (replayNamedInvC)
open ScalarDemo.Export (state)
open SpockIR (i64max)
open BlockAt.MethodSites (thresholdTerm threshold_eval)
open Dump

variable {f : FileSites} {k : Int} {src : Source} {t : TFull} {tr : List Val}

/-- All nonempty proper prefixes in chronological order. -/
def BeforeEnd (tr : List Val) (P : List Val → Prop) : Prop :=
  ∀ newer pre, tr = newer ++ pre → newer ≠ [] → pre ≠ [] → P pre

private theorem split_steps {S L : Type} {edge : S → L → S → Prop}
    {a b : S} {xs ys : List L} (h : Composed.Prog.Steps edge a (xs ++ ys) b) :
    ∃ d, Composed.Prog.Steps edge a xs d ∧ Composed.Prog.Steps edge d ys b := by
  induction xs generalizing a with
  | nil => exact ⟨_,.refl _,h⟩
  | cons x xs ih =>
    cases h with
    | step e rest =>
      obtain ⟨d,left,right⟩ := ih rest
      exact ⟨d,.step e left,right⟩

/-- Split the same constrained witness, retaining the remaining edges.
No reachability substitution is made for the earlier endpoint. -/
theorem ir_cut {c : SpockIR.Ctx} {P : SpockIR.Val → Prop} {newer pre : List Val}
    (h : IREnd c tr P) (eq : tr = newer ++ pre) (ne : pre ≠ []) :
    IREnd c pre (fun s => ∃ d, Composed.Prog.Steps (irLine c) s newer.reverse d ∧ P d) := by
  obtain ⟨start,ls,d,rev,path,last⟩ := h
  rw [eq,List.reverse_append] at rev
  cases past : pre.reverse with
  | nil => exact (ne (by simpa using past)).elim
  | cons x xs =>
    rw [past,List.cons_append,List.cons.injEq] at rev
    obtain ⟨rfl,rfl⟩ := rev
    obtain ⟨s,left,right⟩ := split_steps path
    exact ⟨start,xs,s,past,left,d,right,last⟩

/-- Positive adjustment keeps the invariant true on every prefix.
A proper prefix expands successfully because it supplies the next edge. -/
theorem positive_prefixes (v : Valid (requestAt f k) f.exterior.selection.key src) (pos : 0 < k)
    {P : SpockIR.Val → Prop} (h : IREnd (Unary.run k) tr P) :
    BeforeEnd tr (fun pre => IREnd (Unary.run k) pre (fun s =>
      (Unary.run k).predicate 1 s = .ok true ∧ ∃ xs, (Unary.run k).successors s = .ok xs)) := by
  intro newer pre eq more ne
  obtain ⟨start,ls,s,rev,path,d,edges,_⟩ := ir_cut h eq ne
  have hit := (finite_ir v s).mpr ⟨pre,start,ls,s,rev,path,rfl⟩
  obtain ⟨lo,fit,neg⟩ := operand_bounds v
  refine ⟨start,ls,s,rev,path,(Unary.invariant lo fit neg).mpr pos s hit,?_⟩
  cases rem : newer.reverse with
  | nil => exact (more (by simpa using rem)).elim
  | cons x xs =>
    rw [rem] at edges
    cases edges with
    | step edge _ =>
      obtain ⟨ys,done,_⟩ := edge.1
      exact ⟨ys,done⟩

/-- At zero adjustment, every overflow has an earlier named violation.
The immediately preceding state is MAX-2 and it expands successfully. -/
theorem zero_predecessor (v : Valid (requestAt f 0) f.exterior.selection.key src)
    (ok : accept (requestAt f 0) f.exterior.selection.key = .ok t)
    (h : IREnd (Unary.run 0) tr (faultAt (Unary.run 0))) :
    ∃ pre, tr = .int (i64max-1) :: pre ∧ pre ≠ [] ∧
      IREnd (Unary.run 0) pre (fun s => s = state (i64max-2) ∧
        (Unary.run 0).predicate 1 s = .ok false ∧ ∃ xs, (Unary.run 0).successors s = .ok xs) ∧
      replayNamedInvC t.model.M pre 0 = true := by
  cases tr with
  | nil => obtain ⟨_,_,_,rev,_⟩ := h; cases rev
  | cons x pre =>
    have ne : pre ≠ [] := by
      rintro rfl
      obtain ⟨_,_,_,rev,path,fault⟩ := h
      simp at rev
      rw [rev.2] at path
      cases path
      have done : (Unary.run 0).successors (state 0) = .ok [state 1,state 1] :=
        Unary.successors (by decide) (by decide) 0
      obtain ⟨_,_,err⟩ := fault
      rw [done] at err
      contradiction
    obtain ⟨start,ls,s,rev,path,d,edges,fault⟩ := ir_cut h (newer := [x]) rfl ne
    have hit := (finite_ir v s).mpr ⟨pre,start,ls,s,rev,path,rfl⟩
    obtain ⟨n,rfl,_⟩ := ir_reflect v hit
    cases edges with
    | step edge rest =>
      cases rest
      obtain ⟨⟨xs,done,mem⟩,keep,j,rfl,rfl⟩ := edge
      have origin := (fault_origin v (.step hit done mem keep)).mp fault
      have last : j = i64max-1 := by omega
      have prev : n = i64max-2 := by
        rw [Unary.successors (by decide) (by decide)] at done
        repeat' first | contradiction | split at done
        all_goals
          cases done
          simp [state] at mem
          unfold i64max at last ⊢
          omega
      subst j n
      have bad : (Unary.run 0).predicate 1 (state (i64max-2)) = .ok false :=
        Unary.predicate 0 (i64max-2)
      refine ⟨pre,rfl,ne,⟨start,ls,_,rev,path,rfl,bad,xs,done⟩,?_⟩
      obtain ⟨u,accepted,_,_,_,_,_,_,check⟩ := named_iff v
      obtain rfl : t = u := Except.ok.inj (ok.symm.trans accepted)
      exact (check pre 0).2.mpr ⟨1,rfl,start,ls,_,rev,path,bad⟩

/-- Require the selected invariant and successful expansion together
at each earlier endpoint, using each layer's own evaluator. -/
def sourcePrefixes (src : Source) (tr : List Val) : Prop :=
  BeforeEnd tr (fun pre => SourceEnd src pre (fun r =>
    predicate src.layout src.invariant r = some true ∧
    ∃ rs, expansion (successors src r) = some rs))

def typedPrefixes (m : Model) (tr : List Val) : Prop :=
  BeforeEnd tr (fun pre => CheckedEnd m pre (fun s =>
    (∃ p, m.invs[0]? = some p ∧ m.ev (Model.env s) p = .ok (.bool true)) ∧
    (m.evA (Model.env s) m.next).2 = false))

def irPrefixes (c : SpockIR.Ctx) (tr : List Val) : Prop :=
  BeforeEnd tr (fun pre => IREnd c pre (fun s =>
    c.predicate 1 s = .ok true ∧ ∃ xs, c.successors s = .ok xs))

private theorem before_congr {P Q : List Val → Prop} (eq : ∀ pre, P pre ↔ Q pre) :
    BeforeEnd tr P ↔ BeforeEnd tr Q :=
  ⟨fun h a b e ha hb => (eq b).mp (h a b e ha hb),
   fun h a b e ha hb => (eq b).mpr (h a b e ha hb)⟩

theorem prefix_iff (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (tr : List Val) :
    (sourcePrefixes src tr ↔ typedPrefixes t.model.M tr) ∧
    (sourcePrefixes src tr ↔ irPrefixes (Unary.run k) tr) := by
  obtain ⟨u,accepted,_,model,_,agree,lift⟩ := finite v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans accepted)
  have g := v
  unfold requestAt at g
  obtain ⟨_,_,_,pred⟩ := BlockAt.MethodSites.threshold_fixed g
  constructor
  · apply before_congr
    intro pre
    apply lift
    intro n
    have inv : t.model.M.invs[0]? = some (thresholdTerm 2).e := by rw [model]; rfl
    have ev : t.model.M.ev (Model.env (.int n)) (thresholdTerm 2).e =
        .ok (.bool (decide (n < 2))) := by
      rw [model]
      unfold targetAt
      exact threshold_eval (by decide) _ n
    obtain ⟨_,_,_,err⟩ := agree n
    unfold targetEnv at err
    simp [(pred n).2,inv,ev,expansion,err]
  · apply before_congr
    intro pre
    apply end_iff v
    intro n
    rcases expansions v n with ⟨_,rows,done⟩ | ⟨rows,_,_,done⟩ <;>
      simp [(pred n).2,Unary.predicate,rows,done]

/-- This holds for every fault witness, including paths that revisit
a state. At k = 0 the immediate predecessor rules out safe prefixes. -/
theorem fault_prefixes (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t)
    (h : IREnd (Unary.run k) tr (faultAt (Unary.run k))) :
    (sourcePrefixes src tr ↔ 1 < k) ∧
    (typedPrefixes t.model.M tr ↔ 1 < k) ∧
    (irPrefixes (Unary.run k) tr ↔ 1 < k) := by
  obtain ⟨typed,ir⟩ := prefix_iff v ok tr
  have exactIR : irPrefixes (Unary.run k) tr ↔ 1 < k := by
    refine ⟨fun before => ?_,fun large => positive_prefixes v (by omega) h⟩
    have lo := (operand_bounds v).1
    have ne := (finite_fault v).mp ⟨tr,h⟩
    apply Classical.byContradiction
    intro small
    obtain rfl : k = 0 := by omega
    obtain ⟨pre,eq,nonempty,_,bad⟩ := zero_predecessor v ok h
    obtain ⟨_,_,s,head,⟨p,inv,holds⟩,_⟩ :=
      (typed.mp (ir.mpr before)) [.int (i64max-1)] pre eq (by simp) nonempty
    simp [replayNamedInvC,head,inv,holds] at bad
  exact ⟨ir.trans exactIR,typed.symm.trans (ir.trans exactIR),exactIR⟩

/-- Independent validity supplies the accepted translation and matching
lowering. Each layer has a fault with safe, expanding proper prefixes
exactly for k > 1. The very same trace witnesses all three tests. -/
theorem first_fault (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
      Pipeline.Lowering.checkLowering (Unary.run k) t.model.M = true ∧
      let source := fun tr => sourcePrefixes src tr ∧
        SourceEnd src tr (fun r => expansion (successors src r) = none)
      let checked := fun tr => typedPrefixes t.model.M tr ∧
        CheckedEnd t.model.M tr (fun s => (t.model.M.evA (Model.env s) t.model.M.next).2 = true)
      let ir := fun tr => irPrefixes (Unary.run k) tr ∧ IREnd (Unary.run k) tr (faultAt (Unary.run k))
      (∀ tr, (source tr ↔ checked tr) ∧ (source tr ↔ ir tr)) ∧
      ((∃ tr, source tr) ↔ 1 < k) ∧ ((∃ tr, checked tr) ↔ 1 < k) ∧
      ((∃ tr, ir tr) ↔ 1 < k) := by
  obtain ⟨t,ok,label,_,pass,_⟩ := finite v
  refine ⟨t,ok,label,pass,?_⟩
  intro source checked ir
  have same (tr) : (source tr ↔ checked tr) ∧ (source tr ↔ ir tr) := by
    obtain ⟨typed,lower⟩ := prefix_iff v ok tr
    obtain ⟨hs,ht,_⟩ := failed_end v ok tr
    exact ⟨and_congr typed (hs.symm.trans ht),and_congr lower hs.symm⟩
  have existsIR : (∃ tr, ir tr) ↔ 1 < k := by
    constructor
    · rintro ⟨tr,before,err⟩
      exact (fault_prefixes v ok err).2.2.mp before
    · intro large
      obtain ⟨tr,err⟩ := (finite_fault v).mpr (by omega)
      exact ⟨tr,(fault_prefixes v ok err).2.2.mpr large,err⟩
  have existsSrc := (exists_congr fun tr => (same tr).2).trans existsIR
  exact ⟨same,existsSrc,(exists_congr fun tr => (same tr).1.symm).trans existsSrc,existsIR⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
