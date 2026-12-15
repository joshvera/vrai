import Pipeline.Surface.Tr.Preservation.ScalarIRNamed

/-! # Experimental #249, ordinary replay at a unary endpoint

Deadlock is tested on a successfully collected list before filtering.
The prefix is constrained. Neither an empty raw list nor a surviving
raw return settles whether the endpoint expanded successfully.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open ScalarDemo.Export (state)
open Pipeline (Model localCB replayC isTraceCB)
open Pipeline.Witness (clean)
open Pipeline.Lowering (IRLocal)
open BlockAt.MethodSites (thresholdTerm threshold_eval)
open Dump

variable {f : FileSites} {k : Int} {src : Source} {t : TFull}

/-- The actual IR quietness clause excludes a successful empty list.
This test is independent of whether the current state satisfies safe. -/
theorem local_ir (k n : Int) (xs : List SpockIR.Val) :
    IRLocal (Unary.run k) (state n) xs ↔
      (Unary.run k).predicate 1 (state n) = .ok true ∧ xs ≠ [] := by
  constructor
  · intro h
    refine ⟨h.holds.2 1 (.head _),fun empty => ?_⟩
    obtain ⟨_,term,_⟩ := h.quiet rfl empty
    cases term
  · rintro ⟨holds,live⟩
    refine ⟨⟨⟨trivial,trivial⟩,?_⟩,fun _ empty => (live empty).elim,?_⟩
    · intro f hf
      obtain rfl := List.mem_singleton.mp (show f ∈ [1] from hf)
      exact holds
    · intro y _
      have ok : (Unary.run k).inModel (state n) y = .ok true := by
        rw [SpockIR.Ctx.inModel,Unary.permit]; rfl
      refine ⟨⟨true,ok⟩,?_,fun _ g mem => False.elim (List.not_mem_nil (a := g) mem)⟩
      rw [ok]
      intro bad
      cases bad

private theorem collected (v : Valid (requestAt f k) f.exterior.selection.key src) (n : Int) :
    (expansion (successors src (row "n" n)) = some [] ↔
      (Unary.run k).successors (state n) = .ok []) ∧
    ((∃ rs, expansion (successors src (row "n" n)) = some rs ∧ rs ≠ []) ↔
      ∃ xs, (Unary.run k).successors (state n) = .ok xs ∧ xs ≠ []) := by
  rcases expansions v n with ⟨ns,rows,vals⟩ | ⟨err,_,_,fail⟩
  · simp [rows,vals]
  · simp [err,fail]

private theorem typed_local (model : t.model.M = targetAt (-k)) (n : Int) :
    localCB t.model.M (.int n) = true ↔ decide (n < 2) = true ∧
      (t.model.M.evA (targetEnv n) t.model.M.next).2 = false ∧ t.model.M.Quiet (.int n) := by
  have checks : t.model.M.deadlock = true := by rw [model]; rfl
  have term : t.model.M.terminal = none := by rw [model]; rfl
  have inv : t.model.M.invs = [(thresholdTerm 2).e] := by rw [model]; rfl
  have ev : t.model.M.ev (Model.env (.int n)) (thresholdTerm 2).e =
      .ok (.bool (decide (n < 2))) := by
    rw [model]
    unfold targetAt
    exact threshold_eval (by decide) _ n
  have step (s : Val) : Pipeline.stepOkB t.model.M (.int n) s = true := by
    have keep : t.model.M.inModel (.int n) s = some true := by rw [model]; rfl
    have empty : t.model.M.stepProps = [] := by rw [model]; rfl
    simp [Pipeline.stepOkB,keep,empty]
  simp [localCB,Model.Quiet,checks,term,inv,ev,targetEnv,Pipeline.isTrue_iff,step,and_assoc,and_left_comm]

/-- Ordinary constrained replay checks the invariant as well as expansion.
Its failure corresponds to the absence of a successful IRLocal certificate
at this very endpoint, on the same admitted trace. -/
theorem end_replay (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧
      Pipeline.Lowering.checkLowering (Unary.run k) t.model.M = true ∧
      ExpansionAgreement src t.model.M ∧ EndAgreement src t.model.M ∧
      ∀ tr, clean t.model.M tr = true ∧ replayC t.model.M tr = true ↔
        IREnd (Unary.run k) tr (fun s => ¬ ∃ xs,
          (Unary.run k).successors s = .ok xs ∧ IRLocal (Unary.run k) s xs) := by
  obtain ⟨t,ok,_,model,pass,_,lift⟩ := finite v
  obtain ⟨u,a,_⟩ := agreement_at v
  have h : ExpansionAgreement src t.model.M := by
    have policy := a.accepted.expansion_agreement
    obtain ⟨_,_,_,_,_,_,_,accepted,_⟩ := a.accepted
    have eq : t = u := Except.ok.inj (ok.symm.trans accepted)
    exact eq.symm ▸ policy
  have g := v
  unfold requestAt at g
  obtain ⟨_,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed g
  have ends : EndAgreement src t.model.M := by
    refine ⟨fun tr => ?_,fun tr => lift tr _ _ h.deadlock,fun tr => lift tr _ _ h.failed,
      fun tr => ?_⟩
    · rw [lift tr _ (fun _ => True) (fun _ => Iff.rfl)]
      cases tr <;> simp [CheckedEnd,isTraceCB]
    · rw [lift tr _ (fun s => localCB t.model.M s = false)]
      · cases tr <;> simp [CheckedEnd,replayC]
      · intro n
        rw [← Bool.not_eq_true,typed_local model,← h.enabled,(preds n).2]
        cases expansion (successors src (row "n" n)) with
        | none => simp
        | some rows => cases rows <;> simp
  refine ⟨t,ok,pass,h,ends,fun tr => ?_⟩
  rw [← ends.replay]
  apply end_iff v
  intro n
  have live := (collected v n).2
  simp only [local_ir,Unary.predicate,Except.ok.injEq,(preds n).2,Option.some.injEq]
  rw [show (∃ xs, (Unary.run k).successors (state n) = .ok xs ∧
          decide (n < 2) = true ∧ xs ≠ []) ↔
        decide (n < 2) = true ∧ ∃ xs, (Unary.run k).successors (state n) = .ok xs ∧ xs ≠ [] by
        simp only [and_left_comm,exists_and_left], ← live]
  cases expansion (successors src (row "n" n)) with
  | none => simp
  | some rows => cases rows <;> simp

/-- Successful collection always includes the first return, which also
passes the constraint. Even states outside reach cannot collect []. -/
theorem first_return (v : Valid (requestAt f k) f.exterior.selection.key src) (n : Int)
    {xs} (done : (Unary.run k).successors (state n) = .ok xs) :
    ∃ ys, xs = state 1 :: ys ∧ (Unary.run k).inModel (state n) (state 1) = .ok true := by
  obtain ⟨_,fit,neg⟩ := operand_bounds v
  have keep : (Unary.run k).inModel (state n) (state 1) = .ok true := by
    rw [SpockIR.Ctx.inModel,Unary.permit]; rfl
  rw [Unary.successors fit neg] at done
  repeat' first | contradiction | split at done
  all_goals cases done; exact ⟨_,rfl,keep⟩

/-- Separate nonempty success, empty success and failure. The flag and
terminal settings make empty success precisely the deadlock case, and
the unconditional first arm rules it out for every supplied trace. -/
theorem end_expansion (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (tr : List Val) :
    let c := Unary.run k
    let m := t.model.M
    let live := SourceEnd src tr (fun r => ∃ rs, expansion (successors src r) = some rs ∧ rs ≠ [])
    let dead := SourceEnd src tr (fun r => expansion (successors src r) = some [])
    let err := SourceEnd src tr (fun r => expansion (successors src r) = none)
    c.prog.model.deadlock = true ∧ c.prog.model.terminal = none ∧
    (live ↔ CheckedEnd m tr (fun s => (m.evA (Model.env s) m.next).2 = false ∧ m.Quiet s)) ∧
    (live ↔ IREnd c tr (fun s => ∃ xs, c.successors s = .ok xs ∧ xs ≠ [])) ∧
    (dead ↔ CheckedEnd m tr (fun s => (m.evA (Model.env s) m.next).2 = false ∧ ¬ m.Quiet s)) ∧
    (dead ↔ IREnd c tr (fun s => c.successors s = .ok [])) ∧
    (err ↔ CheckedEnd m tr (fun s => (m.evA (Model.env s) m.next).2 = true)) ∧
    (err ↔ IREnd c tr (faultAt c)) ∧ ¬ dead := by
  obtain ⟨u,a,_,policy,ends,_⟩ := end_replay v
  obtain ⟨w,b,_,_,_,_,lift⟩ := finite v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
  obtain rfl : t = w := Except.ok.inj (ok.symm.trans b)
  have empty := end_iff v tr (fun r => expansion (successors src r) = some [])
    (fun s => (Unary.run k).successors s = .ok []) (fun n => (collected v n).1)
  refine ⟨rfl,rfl,lift tr _ _ policy.enabled,end_iff v tr _ _ (fun n => (collected v n).2),
    ends.dead tr,empty,ends.failed tr,(failed_end v ok tr).1.symm,?_⟩
  intro h
  obtain ⟨start,ls,s,rev,path,done⟩ := empty.mp h
  have hit := (finite_ir v s).mpr ⟨tr,start,ls,s,rev,path,rfl⟩
  obtain ⟨n,rfl,_⟩ := ir_reflect v hit
  obtain ⟨_,bad,_⟩ := first_return v n done
  cases bad

/-- A failed endpoint triggers ordinary replay regardless of whether a
raw successor survived. The same trace cannot certify a deadlock. -/
theorem fault_replay (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) {tr}
    (h : IREnd (Unary.run k) tr (faultAt (Unary.run k))) :
    clean t.model.M tr = true ∧ replayC t.model.M tr = true ∧
    ¬ CheckedEnd t.model.M tr (fun s =>
      (t.model.M.evA (Model.env s) t.model.M.next).2 = false ∧ ¬ t.model.M.Quiet s) := by
  obtain ⟨u,accepted,_,_,ends,_⟩ := end_replay v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans accepted)
  obtain ⟨start,ls,r,rev,path,err⟩ := (failed_end v ok tr).1.mp h
  obtain ⟨good,hit⟩ := (ends.replay tr).mp ⟨start,ls,r,rev,path,.inr (.inl err)⟩
  obtain ⟨_,_,_,_,_,_,_,_,no⟩ := end_expansion v ok tr
  exact ⟨good,hit,fun dead => no ((ends.dead tr).mpr dead)⟩

open SpockIR (i64max i64min)

/-- Quiet holds for a dirty guard with two survivors, and fails for a
dirty initializer with none. Both are checked expansion failures. -/
theorem raw_endpoints :
    (∃ src t tr, Valid (family 0) "demo" src ∧ accept (family 0) "demo" = .ok t ∧
      IREnd (Unary.run 0) tr (faultAt (Unary.run 0)) ∧
      CheckedEnd t.model.M tr (fun s => s = .int (i64max-1) ∧ t.model.M.Quiet s ∧
        t.model.M.evA (Model.env s) t.model.M.next = ([.int 1,.int i64max],true))) ∧
    (∃ src t tr, Valid (family 2) "demo" src ∧ accept (family 2) "demo" = .ok t ∧
      IREnd (Unary.run 2) tr (faultAt (Unary.run 2)) ∧
      CheckedEnd t.model.M tr (fun s => s = .int i64min ∧ ¬ t.model.M.Quiet s ∧
        t.model.M.evA (Model.env s) t.model.M.next = ([],true))) := by
  constructor
  · obtain ⟨src,t,tr,v,ok,head,fail,_⟩ := zero_escape
    obtain ⟨u,a,_⟩ := agreement_at v
    have policy := a.accepted.expansion_agreement
    obtain ⟨_,_,_,_,_,_,_,accepted,_⟩ := a.accepted
    have eq : t = u := Except.ok.inj (ok.symm.trans accepted)
    subst u
    have raw : successors src (row "n" (i64max-1)) = ([1,i64max].map (row "n"),true) := rows_at v _
    obtain ⟨hc,path,_⟩ := (failed_end v ok tr).2.1.mp fail
    refine ⟨src,t,tr,v,ok,fail,hc,path,_,head,rfl,(policy.quiet _).mpr ?_,a.outcome raw⟩
    rw [raw]; simp
  · obtain ⟨src,t,v,ok,_,_,_,_,_,_,_,_,rows,raw,_,_,_,hit,_⟩ := underflow
    obtain ⟨tr,start,ls,_,rev,path,rfl⟩ := (finite_ir v _).mp hit
    have fail : IREnd (Unary.run 2) tr (faultAt (Unary.run 2)) := by
      rcases expansions v i64min with ⟨_,done,_⟩ | ⟨_,fault⟩
      · rw [rows] at done; cases done
      · exact ⟨start,ls,_,rev,path,fault⟩
    obtain ⟨u,a,_,policy,_,_⟩ := end_replay v
    obtain ⟨w,b,_,_,_,_,lift⟩ := finite v
    obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
    obtain rfl : t = w := Except.ok.inj (ok.symm.trans b)
    have endpoint := (end_iff v tr (· = row "n" i64min) (· = state i64min)
      (fun _ => by simp [row,state])).mpr ⟨start,ls,_,rev,path,rfl⟩
    obtain ⟨hc,member,_,head,rfl⟩ := (lift tr _ (· = .int i64min)
      (fun _ => by simp [row])).mp endpoint
    refine ⟨src,t,tr,v,ok,fail,hc,member,_,head,rfl,?_,raw⟩
    simp [policy.quiet,rows]

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
