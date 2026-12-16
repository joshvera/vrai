import Pipeline.Surface.Tr.Preservation.ScalarIRPrefixes

/-! # Experimental #249, first named violation on a supplied unary trace

A chronological prefix is a suffix of the newest-first list. The cut
keeps the actual earlier visits, including repeats and returns to safe
states. Nothing here chooses between different traces.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open Pipeline.Witness (replayNamedInvC)
open ScalarDemo.Export (state)
open Dump

variable {f : FileSites} {k : Int} {src : Source} {t : TFull} {tr : List Val}

/-- Select the earliest nonempty prefix satisfying any trace test.
An earlier hit need not be adjacent to the endpoint. -/
theorem earliest_prefix {P : List Val → Prop}
    (found : ∃ newer pre, tr = newer ++ pre ∧ pre ≠ [] ∧ P pre) :
    ∃ newer pre, tr = newer ++ pre ∧ pre ≠ [] ∧ P pre ∧
      BeforeEnd pre (fun earlier => ¬ P earlier) := by
  induction tr with
  | nil =>
    simp at found
    obtain ⟨_,_,⟨_,empty⟩,ne,_⟩ := found
    contradiction
  | cons x xs ih =>
    by_cases prior : ∃ newer pre, xs = newer ++ pre ∧ pre ≠ [] ∧ P pre
    · obtain ⟨newer,pre,eq,ne,hit,first⟩ := ih prior
      exact ⟨x :: newer,pre,by rw [eq]; rfl,ne,hit,first⟩
    · have no (newer pre : List Val) (eq : x :: xs = newer ++ pre)
          (more : newer ≠ []) (ne : pre ≠ []) (hit : P pre) : False := by
        cases newer with
        | nil => contradiction
        | cons y ys => exact prior ⟨ys,pre,(List.cons.inj eq).2,ne,hit⟩
      obtain ⟨newer,pre,eq,ne,hit⟩ := found
      have empty : newer = [] := Classical.byContradiction fun more => no _ _ eq more ne hit
      subst newer
      simp only [List.nil_append] at eq
      subst pre
      exact ⟨[],_,rfl,ne,hit,no⟩

/-- A constrained path rules out errors on every traversed origin.
Absence of an earlier false predicate then gives positive evaluations
there, using the total scalar predicate on the actual reached states. -/
theorem earlier_safe (v : Valid (requestAt f k) f.exterior.selection.key src)
    {Q : SpockIR.Val → Prop} (path : IREnd (Unary.run k) tr Q)
    (first : BeforeEnd tr (fun pre => ¬ IREnd (Unary.run k) pre
      (fun s => (Unary.run k).predicate 1 s = .ok false))) :
    irPrefixes (Unary.run k) tr := by
  intro newer pre eq more ne
  obtain ⟨start,ls,s,rev,steps,d,rest,_⟩ := ir_cut path eq ne
  have hit := (finite_ir v s).mpr ⟨pre,start,ls,s,rev,steps,rfl⟩
  obtain ⟨n,rfl,_⟩ := ir_reflect v hit
  refine ⟨start,ls,_,rev,steps,?_,?_⟩
  · have valid : n < 2 := by
      apply Classical.byContradiction
      intro bad
      exact first newer pre eq more ne ⟨start,ls,_,rev,steps,by simp [Unary.predicate,bad]⟩
    simp [Unary.predicate,valid]
  · cases rem : newer.reverse with
    | nil => exact (more (by simpa using rem)).elim
    | cons x xs =>
      rw [rem] at rest
      cases rest with
      | step edge _ =>
        obtain ⟨ys,done,_⟩ := edge.1
        exact ⟨ys,done⟩

/-- The first violation must land on 2 via 1. In particular the
violating endpoint itself still has a successful expansion. -/
theorem first_named_state (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t)
    (before : typedPrefixes t.model.M tr) (bad : replayNamedInvC t.model.M tr 0 = true) :
    k = 0 ∧ ∃ past, tr = .int 2 :: .int 1 :: past ∧
      (Unary.run k).successors (state 2) = .ok [state 1,state 3] := by
  obtain rfl : k = 0 := (named_cases v ok).1.mp ⟨tr,0,bad⟩
  obtain ⟨u,accepted,_,_,_,_,_,_,check⟩ := named_iff v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans accepted)
  have h := (named_results v ok tr false).2.mp ((check tr 0).1.mp bad).2
  cases tr with
  | nil => obtain ⟨_,_,_,rev,_⟩ := h; cases rev
  | cons x pre =>
    have ne : pre ≠ [] := by
      rintro rfl
      obtain ⟨_,_,_,rev,path,fail⟩ := h
      simp at rev
      rw [rev.2] at path
      cases path
      simp [Unary.predicate] at fail
    obtain ⟨start,ls,s,rev,path,d,edges,fail⟩ := ir_cut h (newer := [x]) rfl ne
    have hit := (finite_ir v s).mpr ⟨pre,start,ls,s,rev,path,rfl⟩
    obtain ⟨n,rfl,_⟩ := ir_reflect v hit
    obtain ⟨_,_,a,head,⟨p,inv,holds⟩,_⟩ := before [x] pre rfl (by simp) ne
    have prior : n < 2 := by
      apply Classical.byContradiction
      intro high
      have earlier := (check pre 0).2.mpr
        ⟨1,rfl,start,ls,_,rev,path,by simp [Unary.predicate,high]⟩
      simp [replayNamedInvC,head,inv,holds] at earlier
    cases edges with
    | step edge rest =>
      cases rest
      obtain ⟨⟨xs,done,mem⟩,_,j,rfl,rfl⟩ := edge
      simp [Unary.predicate] at fail
      have pair : n = 1 ∧ j = 2 := by
        rw [Unary.successors (by decide) (by decide)] at done
        repeat' first | contradiction | split at done
        all_goals
          cases done
          simp [state] at mem
          omega
      obtain ⟨rfl,rfl⟩ := pair
      have endpoint := (end_iff v pre (· = row "n" 1) (· = state 1)
        (fun _ => by simp [row,state])).mpr ⟨start,ls,_,rev,path,rfl⟩
      obtain ⟨w,acceptW,_,_,_,_,lift⟩ := finite v
      obtain rfl : t = w := Except.ok.inj (ok.symm.trans acceptW)
      obtain ⟨_,_,_,last,rfl⟩ := (lift pre _ (· = .int 1) (fun _ => by simp [row])).mp endpoint
      cases pre with
      | nil => contradiction
      | cons y ys =>
        obtain rfl := Option.some.inj last
        exact ⟨rfl,ys,rfl,Unary.successors (by decide) (by decide) 2⟩

/-- The same supplied prefix passes all three first-violation tests. -/
theorem first_named_iff (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (tr : List Val) :
    let source := sourcePrefixes src tr ∧
      SourceEnd src tr (fun r => predicate src.layout src.invariant r = some false)
    (source ↔ typedPrefixes t.model.M tr ∧ replayNamedInvC t.model.M tr 0 = true) ∧
    (source ↔ irPrefixes (Unary.run k) tr ∧
      IREnd (Unary.run k) tr (fun s => (Unary.run k).predicate 1 s = .ok false)) := by
  obtain ⟨typed,ir⟩ := prefix_iff v ok tr
  obtain ⟨u,accepted,_,_,_,_,_,_,check⟩ := named_iff v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans accepted)
  exact ⟨and_congr typed (by simpa using (check tr 0).1.symm),
    and_congr ir (named_results v ok tr false).2⟩

/-- Cut a violating witness at its earliest violation. The discarded
part may be empty. The retained part must come from the input trace. -/
theorem extract_named (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) {i : Nat}
    (bad : replayNamedInvC t.model.M tr i = true) :
    i = 0 ∧ ∃ newer pre, tr = newer ++ pre ∧ pre ≠ [] ∧
      (sourcePrefixes src pre ∧
        SourceEnd src pre (fun r => predicate src.layout src.invariant r = some false)) ∧
      (typedPrefixes t.model.M pre ∧ replayNamedInvC t.model.M pre 0 = true) ∧
      (irPrefixes (Unary.run k) pre ∧
        IREnd (Unary.run k) pre (fun s => (Unary.run k).predicate 1 s = .ok false)) := by
  obtain ⟨u,accepted,_,_,_,_,_,_,check⟩ := named_iff v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans accepted)
  obtain ⟨index,source⟩ := (check tr i).1.mp bad
  have path := (named_results v ok tr false).2.mp source
  have ne : tr ≠ [] := by
    rintro rfl
    obtain ⟨_,_,_,rev,_⟩ := path
    cases rev
  obtain ⟨newer,pre,eq,nonempty,hit,first⟩ := earliest_prefix
    (P := fun p => IREnd (Unary.run k) p (fun s => (Unary.run k).predicate 1 s = .ok false))
    (tr := tr) ⟨[],tr,rfl,ne,path⟩
  obtain ⟨typed,ir⟩ := first_named_iff v ok pre
  have srcFirst := ir.mpr ⟨earlier_safe v hit first,hit⟩
  exact ⟨index,newer,pre,eq,nonempty,srcFirst,typed.mp srcFirst,ir.mp srcFirst⟩

/-- Independent validity selects the translation and matching lowering.
A first named violation exists exactly at k = 0, a first expansion fault
exactly at k > 1. The stuttering case has neither kind of witness. -/
theorem first_named (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
      Pipeline.Lowering.checkLowering (Unary.run k) t.model.M = true ∧
      let source := fun tr => sourcePrefixes src tr ∧
        SourceEnd src tr (fun r => predicate src.layout src.invariant r = some false)
      let checked := fun tr => typedPrefixes t.model.M tr ∧ replayNamedInvC t.model.M tr 0 = true
      let ir := fun tr => irPrefixes (Unary.run k) tr ∧
        IREnd (Unary.run k) tr (fun s => (Unary.run k).predicate 1 s = .ok false)
      (∀ tr, (source tr ↔ checked tr) ∧ (source tr ↔ ir tr)) ∧
      ((∃ tr, source tr) ↔ k = 0) ∧ ((∃ tr, checked tr) ↔ k = 0) ∧
      ((∃ tr, ir tr) ↔ k = 0) ∧
      ((∃ tr, irPrefixes (Unary.run k) tr ∧ IREnd (Unary.run k) tr (faultAt (Unary.run k))) ↔
        1 < k) := by
  obtain ⟨t,ok,label,pass,_,_,_,faults⟩ := first_fault v
  refine ⟨t,ok,label,pass,?_⟩
  intro source checked ir
  have same (tr) : (source tr ↔ checked tr) ∧ (source tr ↔ ir tr) := first_named_iff v ok tr
  have existsTyped : (∃ tr, checked tr) ↔ k = 0 := by
    constructor
    · rintro ⟨tr,before,bad⟩
      exact (first_named_state v ok before bad).1
    · intro zero
      obtain ⟨tr,i,bad⟩ := (named_cases v ok).1.mpr zero
      obtain ⟨_,_,pre,_,_,_,hit,_⟩ := extract_named v ok bad
      exact ⟨pre,hit⟩
  have existsSrc := (exists_congr fun tr => (same tr).1).trans existsTyped
  exact ⟨same,existsSrc,existsTyped,(exists_congr fun tr => (same tr).2.symm).trans existsSrc,faults⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
