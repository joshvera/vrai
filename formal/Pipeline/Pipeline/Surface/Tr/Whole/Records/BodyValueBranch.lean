import Pipeline.Surface.Tr.Whole.Records.BodyArmPlan
import Pipeline.Surface.Tr.Whole.Records.BodyVisitCore

/-! F0019, #440. Values pay the recorded conversion and expression
budget before branching. A match tests a value and visits the selected
arms at their expected type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem Result ScanCx typed site budget matching splitRun)
open BodyLimits.Failure (visit expected charge valueSite)

def valueBudget (c : ScanCx) (n : Nat) (s : Span) := n - charge c s - 1

inductive ValueBranch : ExprKind → Prop where
  | block : ValueBranch (.block b)
  | branch : ValueBranch (.if_ x b (some y))
  | matching : ValueBranch (.match_ x arms)

def branchRun (d : Nat) (c : ScanCx) (n : Nat) : ExprKind → Result
  | .block b => visit d c n (.block false b)
  | .if_ x b (some y) => do
    expected d c n x
    visit d c (n-1) (.block false b)
    expected d c n y
  | .match_ x arms => matching (visit d) c n false x arms
  | _ => pure ()

variable {c : ScanCx} {n d : Nat} {s : Span} {k : ExprKind}
  {p : Problem} {child : Child}

theorem ValueBranch.run (form : ValueBranch k)
    (clean : site c s = .ok ()) (room : charge c s < n) :
    visit (d+1) c n (.value (.mk k s)) = branchRun d c (valueBudget c n s) k := by
  have paid : budget c s (n - charge c s) "expression" = .ok () := by
    simp [budget,Nat.ne_of_gt (Nat.sub_pos_of_lt room),pure,Except.pure]
  have eq : visit (d+1) c n (.value (.mk k s)) = (do
      site c s
      budget c s (n-charge c s) "expression"
      branchRun d c (valueBudget c n s) k) := by cases form <;> rfl
  rw [eq,clean,paid]
  rfl

inductive BranchChild (c : ScanCx) (n : Nat) : ExprKind → Child → Prop where
  | block : BranchChild c n (.block b) (.job c n (.block false b))
  | test : BranchChild c n (.if_ x b (some y)) (.expected c n x)
  | yes : BranchChild c n (.if_ x b (some y)) (.job c (n-1) (.block false b))
  | no : BranchChild c n (.if_ x b (some y)) (.expected c n y)
  | scrutinee : BranchChild c n (.match_ x arms) (.job c n (.value x))
  | selected {x : Expr} (read : typed c x.sp = some ty)
      (edge : ArmPlan.Reaches (ArmPlan.plan c x.sp false ty n arms) m e) :
      BranchChild c n (.match_ x arms) (.expected c m e)

inductive BranchIssue (c : ScanCx) (n : Nat) : ExprKind → Span → BodyLimits.Kind → Prop where
  | scrutinee {x : Expr} (miss : typed c x.sp = none) :
      BranchIssue c n (.match_ x arms) x.sp .missingRecord
  | arm {x : Expr} (read : typed c x.sp = some ty)
      (why : ArmPlan.Issue c ty (ArmPlan.plan c x.sp false ty n arms) z reason) :
      BranchIssue c n (.match_ x arms) z reason

theorem BranchIssue.kinds {z reason} (why : BranchIssue c n k z reason) :
    reason = .missingRecord ∨ ∃ t, reason = .limit t := by
  cases why with
  | scrutinee => exact .inl rfl
  | arm _ issue => exact issue.kinds

theorem BranchIssue.rejects {z reason} (why : BranchIssue c (valueBudget c n s) k z reason) :
    visit (d+1) c n (.value (.mk k s)) ≠ .ok () := by
  intro ok
  obtain ⟨clean,room⟩ := valueSite ok
  have form : ValueBranch k := by cases why <;> exact .matching
  rw [form.run (s := s) clean room] at ok
  cases why with
  | scrutinee miss =>
    obtain ⟨_,slot,_⟩ := (ArmPlan.passed ok).2
    rw [miss] at slot
    contradiction
  | arm read why =>
    obtain ⟨_,slot,pass⟩ := (ArmPlan.passed ok).2
    cases Option.some.inj (slot.symm.trans read)
    exact why.rejects pass

theorem BranchChild.passes (edge : BranchChild c (valueBudget c n s) k child)
    (ok : visit (d+1) c n (.value (.mk k s)) = .ok ()) : child.run d = .ok () := by
  obtain ⟨clean,room⟩ := valueSite ok
  have form : ValueBranch k := by cases edge <;> constructor
  rw [form.run (s := s) clean room] at ok
  cases edge with
  | block => exact ok
  | test =>
    rw [branchRun] at ok
    exact (splitRun ok).choose_spec.1
  | yes =>
    rw [branchRun] at ok
    exact (splitRun (splitRun ok).choose_spec.2).choose_spec.1
  | no =>
    rw [branchRun] at ok
    exact (splitRun (splitRun ok).choose_spec.2).choose_spec.2
  | scrutinee => exact (ArmPlan.passed ok).1
  | selected read edge =>
    obtain ⟨_,slot,pass⟩ := (ArmPlan.passed ok).2
    cases Option.some.inj (slot.symm.trans read)
    exact edge.passes pass

theorem branchFailure (form : ValueBranch k) (bad : branchRun d c n k = .error p) :
    (∃ z, Located c z p ∧ BranchIssue c n k z p.kind) ∨
    ∃ child, BranchChild c n k child ∧ child.run d = .error p := by
  cases form with
  | block => exact .inr ⟨_,.block,bad⟩
  | branch =>
    rw [branchRun] at bad
    rcases failedBind bad with fail | ⟨_,_,rest⟩
    · exact .inr ⟨_,.test,fail⟩
    rcases failedBind rest with fail | ⟨_,_,fail⟩
    · exact .inr ⟨_,.yes,fail⟩
    exact .inr ⟨_,.no,fail⟩
  | @matching x arms =>
    rw [branchRun, ArmPlan.matchRun] at bad
    rcases failedBind bad with child | ⟨_,_,fail⟩
    · exact .inr ⟨_,.scrutinee,child⟩
    cases read : typed c x.sp with
    | none =>
      rw [read] at fail
      cases fail
      exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.scrutinee read⟩
    | some ty =>
      rw [read] at fail
      rcases ArmPlan.failure fail with ⟨_,loc,why⟩ | ⟨_,_,edge,child⟩
      · exact .inl ⟨_,loc,.arm read why⟩
      exact .inr ⟨_,.selected read edge,child⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
