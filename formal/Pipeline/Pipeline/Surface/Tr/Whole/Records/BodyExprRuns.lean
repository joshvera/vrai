import Pipeline.Surface.Tr.Whole.Records.BodyReached

/-! F0019, #440. Recover expression occurrences from the actual recording
run, before choosing a target environment or a translation budget. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {d : Nat} {b z : St} {w : Option Check.Ty} {x : SExpr} {v y : V}

/-- Both recording paths return the intrinsic value unchanged. -/
theorem innerRun (h : (Check.exprInnerAt (d+1) x w).run b = .ok (v,z)) :
    ∃ a, (Check.exprBodyAt d x w).run b = .ok (v,a) := by
  rw [Check.exprInnerAt] at h
  obtain ⟨raw,a,body,rest⟩ := bindRun h
  suffices raw = v by subst v; exact ⟨a,body⟩
  clear h
  dsimp only at rest
  repeat' first | solve | cases rest; rfl
                | obtain ⟨_,_,_,rest⟩ := bindRun rest
                | split at rest

private theorem acceptsType {t u sp}
    (h : (Check.expectTy t u sp).run b = .ok ((),z)) : Check.compatible t u = true := by
  unfold Check.expectTy at h
  split at h
  · assumption
  · obtain ⟨_,_,_,rest⟩ := bindRun h
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

private theorem ifRun {p : Prop} [Decidable p] {l r : Check.M V}
    (h : (if p then l else r).run b = .ok (v,z)) :
    l.run b = .ok (v,z) ∨ r.run b = .ok (v,z) := by
  split at h
  · exact .inl h
  · exact .inr h

set_option maxHeartbeats 1200000 in
theorem expectedResult (h : (Check.expectedV x v w).run b = .ok (y,z)) :
    (∀ t, w = some t → Check.compatible v.ty t = true) ∧
    y = (match w with | none => v | some t => Check.coerce v t) := by
  cases w with
  | none => cases h; exact ⟨by simp,rfl⟩
  | some t =>
    simp only [Check.expectedV] at h
    split at h
    rcases ifRun h with h | h
    · obtain ⟨_,_,_,rest⟩ := bindRun h
      obtain ⟨_,_,_,rest⟩ := bindRun rest
      obtain ⟨_,_,bad,_⟩ := bindRun rest
      contradiction
    all_goals
      obtain ⟨_,_,ok,rest⟩ := bindRun h
      have accepts := acceptsType ok
      refine ⟨by intro u hu; cases hu; exact accepts,?_⟩
      clear h
      repeat' first | solve | cases rest; rfl
                    | obtain ⟨_,_,_,rest⟩ := bindRun rest
                    | split at rest

/-- Separate the state after the body from both subsequent writes. -/
structure Trace (d : Nat) (b : St) (x : SExpr) (w : Option Check.Ty)
    (raw : V) (mid : St) (result : V) (out : St) : Prop where
  body : (Check.exprBodyAt d x w).run b = .ok (raw,mid)
  accepts : ∀ t, w = some t → Check.compatible raw.ty t = true
  continuation : ∃ recorded,
    (Check.exprInnerAt (d+1) x w).run b = .ok (raw,recorded) ∧
    (Check.expectedV x raw w).run recorded = .ok (result,out) ∧
    (Check.exprAt (d+2) x w).run b = .ok (result,out)
  resultEq : result = (match w with | none => raw | some t => Check.coerce raw t)

def Traced (n : Nat) (s : St) (e : SExpr) (want : Option Check.Ty) (result : V)
    (out : St) : Prop :=
  ∃ i raw mid, n = i+2 ∧ Trace i s e want raw mid result out

theorem traceExpr (h : (Check.exprAt d x w).run b = .ok (v,z)) : Traced d b x w v z := by
  cases d with
  | zero => rw [Check.exprAt] at h; contradiction
  | succ d =>
    have eq := h
    rw [Check.exprAt] at h
    obtain ⟨raw,a,inner,expected⟩ := bindRun h
    cases d with
    | zero => rw [Check.exprInnerAt] at inner; contradiction
    | succ d =>
      obtain ⟨m,body⟩ := innerRun inner
      obtain ⟨accepts,ty⟩ := expectedResult expected
      exact ⟨d,raw,m,rfl,body,accepts,⟨a,inner,expected,eq⟩,by cases w <;> exact ty⟩

/-- The fallback of stepAt probes for an action before checking a value.
Only Boolean quantifiers are rejected before the probe. -/
def Ordinary (e : SExpr) : Prop :=
  match e.k with
  | .any .. | .block .. | .if_ .. | .match_ .. | .random ..
  | .quant .all .. | .quant .exists_ .. => False
  | _ => True

/-- A negative action probe can change the state before the value check. -/
theorem stepValue {t} (h : (Check.stepAt (d+1) x t).run b = .ok ((),z))
    (ordinary : Ordinary x) :
    (∃ call a, (Check.actionCallAt d x).run b = .ok (some call,a)) ∨
    ∃ a v, (Check.actionCallAt d x).run b = .ok (none,a) ∧ Traced d a x (some t) v z := by
  rw [Check.stepAt] at h
  unfold Ordinary at ordinary
  split at h <;> try (rename_i kind; rw [kind] at ordinary; exact False.elim ordinary)
  obtain ⟨call,a,probe,rest⟩ := bindRun h
  cases call with
  | some call => exact .inl ⟨_,_,probe⟩
  | none =>
    obtain ⟨v,u,run,done⟩ := bindRun rest
    cases done
    exact .inr ⟨_,_,probe,traceExpr run⟩

open BodyStmt (Suffixes Head)

/-- The input state belongs to the actual RHS, after any annotation
or probe. A choice checks its domain. A bound action has no value RHS. -/
inductive HeadTrace (s : St) : Bool → Nat → SStmt → Prop where
  | value {d p ann e sp w u v a}
      (annotation : (ann.mapM (Check.tyAt d)).run s = .ok (w,u))
      (rhs : Traced d u e w v a) :
      HeadTrace s false d (.let_ p ann e sp)
  | step {d p ann e sp w u a v z}
      (annotation : (ann.mapM (Check.tyAt d)).run s = .ok (w,u))
      (probe : (Check.actionCallAt d e).run u = .ok (none,a))
      (rhs : Traced d a e w v z) :
      HeadTrace s true (d+1) (.let_ p ann e sp)
  | choice {d p ann e sp w u arg v z}
      (annotation : (ann.mapM (Check.tyAt d)).run s = .ok (w,u))
      (draw : ∃ c pos n, e.k = .call (.mk (.path c) pos) [.mk n arg] ∧ Check.pathText c = "one_of")
      (rhs : Traced d u arg (w.map Check.Ty.set) v z) :
      HeadTrace s true (d+1) (.let_ p ann e sp)
  | action {d p ann e sp w u a call}
      (annotation : (ann.mapM (Check.tyAt d)).run s = .ok (w,u))
      (probe : (Check.actionCallAt d e).run u = .ok (some call,a)) :
      HeadTrace s true (d+1) (.let_ p ann e sp)
  | guard {d e sp v a} (test : Traced d s e (some .bool) v a) :
      HeadTrace s true (d+1) (.require e sp)
  | matching {d p e sp v a} (scrutinee : Traced d s e none v a) :
      HeadTrace s true (d+1) (.requireLet p e sp)

theorem traceHead {step stmt} (head : Head b z step d stmt) : HeadTrace b step d stmt := by
  cases head with
  | value ann rhs => exact .value ann (traceExpr rhs)
  | guard test => exact .guard (traceExpr test)
  | matching rhs => exact .matching (traceExpr rhs)
  | step ann intro =>
    cases intro with
    | value probe rhs => exact .step ann probe (traceExpr rhs)
    | choice draw one rhs =>
      obtain ⟨n,eq⟩ := draw
      exact .choice ann ⟨_,_,n,eq,one⟩ (traceExpr rhs)
    | action probe | destruct probe => exact .action ann probe

/-- Retain the transition to each suffix and the actual tail check.
An ordinary action tail either dispatches or checks a value. -/
inductive Visits (d : Nat) (ret : Check.Ty) (tail : SExpr) (z : St) :
    Bool → Option V → St → List SStmt → Prop where
  | value {s v} (run : Traced (d+1) s tail (some ret) v z) :
      Visits d ret tail z false (some v) s []
  | action {s} (run : (Check.stepAt (d+1) tail ret).run s = .ok ((),z))
      (ordinary : Ordinary tail →
        (∃ call a, (Check.actionCallAt d tail).run s = .ok (some call,a)) ∨
        ∃ a v, (Check.actionCallAt d tail).run s = .ok (none,a) ∧ Traced d a tail (some ret) v z) :
      Visits d ret tail z true none s []
  | cons {step v s a stmt rest} (head : Head s a step (d+1) stmt)
      (expr : HeadTrace s step (d+1) stmt)
      (suffix : Visits d ret tail z step v a rest) :
      Visits d ret tail z step v s (stmt :: rest)

theorem traceSuffixes {ret tail step result ss}
    (run : Suffixes (d+1) ret tail z step result b ss) :
    Visits d ret tail z step result b ss := by
  induction run with
  | value h => exact .value (traceExpr h)
  | action h => exact .action h (stepValue h)
  | cons _ head _ ih => exact .cons head (traceHead head) ih

def OrdinaryVisits (p : BodyHistory.Block) : Prop :=
  ∃ xs e sp b a v t, p.item.body = .mk xs e sp ∧
    Check.enter.run p.start = .ok ((),b) ∧
    Visits (checkDepth-2) p.sig.result e a p.sig.action v b xs ∧
    Check.leave.run a = .ok ((),t)

def BlockVisits (p : BodyHistory.Block) : Prop :=
  OrdinaryVisits p ∨ BodyStmt.ResultTrace p

theorem traceBlock {p} (ok : BodyStmt.BlockTrace p) : BlockVisits p := by
  rcases ok with ok | result
  · left
    obtain ⟨xs,e,sp,b,a,v,t,body,entered,run,left⟩ := ok
    exact ⟨xs,e,sp,b,a,v,t,body,entered,traceSuffixes (d := checkDepth-2) run,left⟩
  · exact .inr result

variable {st : St} {g : Graph} {model : String}

/-- No selection, table stability, translation or fuel hypothesis. The
positional occurrence and the first committed dispatch can differ. -/
theorem checkedExpressions (hc : Check.checkModel g model true = .ok st) :
    ∃ w : BodyHistory.History g model st, ∀ i v, w.visits[i]? = some v →
      ∃ k sig a, BodyHistory.lookup v = .ok (k,sig,a) ∧
        match sig with
        | none => BodyHistory.blockAt v = none
        | some sig =>
          (∃ p, BodyHistory.At w i p ∧ p.key = k ∧ p.item = v.job.item ∧
            p.sig = sig ∧ BlockVisits p) ∧
          (∃ j q, BodyHistory.At w j q ∧ q.key = k ∧
            BodyEntry.CommittedEntry st k q.start (.graph g model) ∧ BlockVisits q) := by
  obtain ⟨w,visits⟩ := Records.checkedReached hc
  refine ⟨w,?_⟩
  intro i v pos
  obtain ⟨_,k,sig,a,read,h⟩ := (visits i v).mp pos
  refine ⟨k,sig,a,read,?_⟩
  cases sig with
  | none => exact h
  | some sig =>
    obtain ⟨⟨p,hit,key,item,fn,block⟩,⟨j,q,first,eq,committed,other⟩⟩ := h
    exact ⟨⟨p,hit,key,item,fn,traceBlock block⟩,⟨j,q,first,eq,committed,traceBlock other⟩⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
