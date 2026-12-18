import Pipeline.Surface.Tr.Whole.Records.BodyRecordingPatterns
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingDomains

/-! F0019, #440. Close the recursive action calls at one recording
focus. Propagating results can call the value checker at full depth.
Action probes and refutable patterns are at least two levels down. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open Slots (Address Focus Good localMode)

/-- Calls leaving the block and action traversal. The focus fixes the
job's unit, instance key and synthetic flag throughout this recursion. -/
structure BlockCalls (policy : Policy) (k : Focus) (n : Nat) : Prop where
  expr : ∀ d, d ≤ n → ∀ e w, Good k e → Walks policy k (Check.exprAt d e w)
  ty : ∀ d, d ≤ n → ∀ a, Good k a → Walks policy k (Check.tyAt d a)
  probe : ∀ d, d+1 < n → ∀ e, Good k e → Walks policy k (Check.actionCallAt d e)

variable {policy : Policy} {r : Address} {k : Focus} {n d : Nat}

theorem BlockCalls.binding (calls : BlockCalls policy k n) (ok : Passive policy) (le : d ≤ n) :
    ∀ s, Good k s → Walks policy k (BodyStmt.binding d s) :=
  fun _ src => Walks.binding src (calls.ty d le) (calls.expr d le) (Walks.letPatternAt ok d)

theorem BlockCalls.value (calls : BlockCalls policy k n) (ok : Passive policy) (le : d ≤ n)
    (b : _root_.Surface.Block) (w) (src : Good k b) :
    Walks policy k (Check.blockAt d b w) := by
  cases d with
  | zero => rw [Check.blockAt.eq_def]; exact Walks.failure _
  | succ d =>
    exact Walks.blockAt ok src (calls.binding ok (by omega))
      (fun e => calls.expr d (by omega) e w)

theorem BlockCalls.statement (calls : BlockCalls policy k n) (ok : Passive policy)
    (pat : ∀ i, i+1 < n → ∀ p t, Walks policy k (Check.patternAt i p t none)) (lt : d < n)
    (s : SStmt) (src : Good k s) : Walks policy k (Check.stepStmtAt d s) := by
  cases d with
  | zero => rw [Check.stepStmtAt.eq_def]; exact Walks.failure _
  | succ d =>
    have le : d ≤ n := by omega
    exact Walks.stepStmtAt ok src (calls.ty d le) (calls.expr d le) (calls.probe d lt)
      (Walks.letPatternAt ok d) (pat d lt)

theorem BlockCalls.domain (calls : BlockCalls policy k n) (le : d ≤ n)
    (e : SExpr) (w seq) (src : Good k e) :
    Walks policy k (Check.valueDomainAt d e w seq) := by
  cases d with
  | zero => rw [Check.valueDomainAt.eq_def]; exact Walks.failure _
  | succ d => exact Walks.valueDomainAt (calls.expr d (by omega) _ _ src)

/-- The child of a tuple binder is a let pattern. Thus the only
recursive inputs needed at depth d are expressions and types. -/
theorem Walks.checkedDomains {bs : List SBinder} {seq : Bool} (ok : Passive policy)
    (src : Good k bs)
    (expr : ∀ e, Good k e → Walks policy k (Check.exprAt d e none))
    (ty : ∀ a, Good k a → Walks policy k (Check.tyAt d a)) :
    Walks policy k (Check.bindersAt (d+2) bs seq) :=
  Walks.binderDomains ok src expr ty (fun p t => Walks.letPatternAt ok (d+1) p t .none)

/-- At depth one the empty binder list can still succeed. Apply the
loop rule and discharge its zero-depth calls only if reached. -/
theorem BlockCalls.binders (calls : BlockCalls policy k n) (ok : Passive policy) (le : d ≤ n)
    (bs : List SBinder) (seq) (src : Good k bs) :
    Walks policy k (Check.bindersAt d bs seq) := by
  match d with
  | 0 => rw [Check.bindersAt.eq_def]; exact Walks.failure _
  | 1 =>
    refine Walks.bindersAt ok src (fun e => calls.domain (by omega) e none seq)
      ?_ (fun p t => Walks.letPatternAt ok 0 p t .none)
    intro a _
    rw [Check.domainWantAt.eq_def]
    exact Walks.failure _
  | d+2 =>
    exact Walks.checkedDomains ok src (fun e => calls.expr d (by omega) e none)
      (calls.ty d (by omega))

private structure Actions (policy : Policy) (k : Focus) (d : Nat) (ret : Check.Ty) : Prop where
  step : ∀ e, Good k e → Walks policy k (Check.stepAt d e ret)
  block : ∀ b, Good k b → Walks policy k (Check.stepBlockAt d b ret)
  branch : ∀ e, Good k e → Walks policy k (Check.stepBranchAt d e ret)

private theorem actions (calls : BlockCalls policy k n) (ok : Passive policy)
    (pat : ∀ i, i+1 < n → ∀ p t, Walks policy k (Check.patternAt i p t none)) (lt : d < n)
    (ret : Check.Ty) : Actions policy k d ret := by
  induction d with
  | zero =>
    constructor
    · intro _ _; rw [Check.stepAt.eq_def]; exact Walks.failure _
    · intro _ _; rw [Check.stepBlockAt.eq_def]; exact Walks.failure _
    · intro _ _; rw [Check.stepBranchAt.eq_def]; exact Walks.failure _
  | succ d ih =>
    have le : d ≤ n := by omega
    have prev := ih (by omega)
    constructor
    · intro e src
      exact Walks.stepAt ok src (calls.expr d le)
        (fun a => calls.domain le a none false) (fun bs => calls.binders ok le bs false)
        (fun b => calls.value ok le b (some ret)) (pat d lt) (calls.probe d lt)
        prev.block prev.branch
    · intro b src
      exact Walks.stepBlockAt ok src (calls.statement ok pat (by omega)) prev.step
    · intro e src
      exact Walks.stepBranchAt src prev.step prev.block

/-- The action tail of a statement window uses the same smaller
checks as a full block. Project just the final step, with its actual
return type, without wrapping it in another scope or branch. -/
theorem BlockCalls.actionTail (calls : BlockCalls policy k n) (ok : Passive policy)
    (pat : ∀ i, i+1 < n → ∀ p t, Walks policy k (Check.patternAt i p t none)) (lt : d < n)
    (e ret) (src : Good k e) : Walks policy k (Check.stepAt d e ret) :=
  (actions calls ok pat lt ret).step e src

/-- A lifted fairness action enters at full branch depth. Its block
or single step uses exactly the same smaller action induction as
a callable body, including negative receiver probes. -/
theorem BlockCalls.stepBranch (calls : BlockCalls policy k checkDepth) (ok : Passive policy)
    (pat : ∀ i, i+1 < checkDepth → ∀ p t, Walks policy k (Check.patternAt i p t none))
    (e ret) (src : Good k e) : Walks policy k (Check.stepBranch e ret) := by
  have prev := actions (d := checkDepth-1) calls ok pat (by decide) ret
  exact Walks.stepBranchAt src prev.step prev.block

/-- Resume an action inside the open block. The occurrence budget
splits in the same order as the committed statement checks. The
final return can itself be an action or a value. -/
theorem BlockCalls.suffix {i : Nat} {ss : List SStmt} {tail : SExpr} {ret : Check.Ty}
    (calls : BlockCalls policy k n) (ok : Passive policy)
    (pat : ∀ j, j+1 < n → ∀ p t, Walks policy k (Check.patternAt j p t none)) (lt : d < n)
    (away : Slots.Apart k.key.span (Slots.suffixSites i ss tail)) :
    Walks policy k (BodyStmt.steps d ret ss tail) := by
  induction ss with
  | nil =>
    rw [Slots.suffixNil] at away
    simp only [BodyStmt.steps,List.forIn_nil,pure_bind]
    exact calls.actionTail ok pat lt tail ret (Slots.child.expr fun _ => away)
  | cons s ss ih =>
    rw [Slots.suffixCons] at away
    obtain ⟨first,rest⟩ := away.seq Slots.growsStmt Slots.growsSuffix
    rintro b ⟨⟩ z run
    obtain ⟨_,head,more⟩ := BodyStmt.stepsCons run
    exact (calls.statement ok pat lt s (Slots.child.stmt fun _ => first) head).trans
      (ih rest more)

/-- One family of child calls gives the block rule for all jobs,
including the full-depth Result loop and nested action dispatch. -/
theorem Blocks.ofCalls (ok : Passive policy)
    (pat : ∀ j key i, i+1 < checkDepth → ∀ p t,
      Walks policy ⟨r,localMode j key⟩ (Check.patternAt i p t none))
    (calls : ∀ j key, BlockCalls policy ⟨r,localMode j key⟩ checkDepth) :
    Blocks policy r := by
  apply Blocks.ofStatements ok
  · intro j key
    exact (calls j key).statement ok (pat j key) (by decide)
  · intro j key e ret
    exact (calls j key).actionTail ok (pat j key) (by decide) e ret
  · intro j key d depth
    exact (calls j key).binding ok (by omega)
  · intro j key d depth
    exact (calls j key).expr d (by omega)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
