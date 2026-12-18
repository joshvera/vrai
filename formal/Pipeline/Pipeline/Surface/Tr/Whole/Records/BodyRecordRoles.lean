import Pipeline.Surface.Tr.Whole.Records.BodyRecordBranchScan
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleFrame

/-! F0019, #440. Follow the recorded pattern role across value arms in
inference order. The selected arm can write the watched keys itself. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St V IPat)
open BodyStmt.Guard.Observed (Interval unchanged shortInterval boolInterval)

variable {c : Cx} {sp pos : Span} {d i : Nat} {t : Check.Ty} {xs : Arms}
  {b a m y z : St} {order : List Nat} {rows : ArmRows} {w : Option Check.Ty}
  {p : Pattern} {body : SExpr} {pat : IPat} {v : V}

/-- Sibling induction uses the pattern result as the body's input.
The target row is exempt so its own observation can be recovered. -/
def SiblingRole (c : Cx) (sp : Span) (d : Nat) (t : Check.Ty)
    (p : Pattern) (body : SExpr) : Prop :=
  ∀ ⦃a m y pat v w⦄, (Check.patternAt d p t none).run a = .ok (pat,m) →
    (Check.exprAt d body w).run m = .ok (v,y) → Interval c sp a y

theorem SiblingRole.shortBool {path : _root_.Surface.Path} {flag : Bool} {s : Span}
    (short : path.segments.length ≤ 1) (apart : pos ≠ sp) :
    SiblingRole c sp (d+2) t (.mk (.path path) pos) (.mk (.bool flag) s) := by
  intro a m y pat v w check child
  exact .seq (shortInterval short check (.apart (.inr apart))) (boolInterval child)

private theorem SiblingRole.scoped (ih : SiblingRole c sp d t p body)
    (enter : Check.enter.run b = .ok ((),a))
    (check : (Check.patternAt d p t none).run a = .ok (pat,m))
    (child : (Check.exprAt d body w).run m = .ok (v,y))
    (leave : Check.leave.run y = .ok ((),z)) : Interval c sp b z :=
  .seq (unchanged enter (by cases enter; rfl))
    (.seq (ih check child) (unchanged leave (by cases leave; rfl)))

/-- A complete run of siblings includes both scope boundaries.
Only the indices in this run need induction hypotheses. -/
theorem ValueRuns.roleInterval (runs : ValueRuns d xs t b w order rows z)
    (siblings : ∀ j ∈ order, ∀ {p body loc}, xs[j]? = some (.mk p body loc) →
      SiblingRole c sp d t p body) : Interval c sp b z := by
  induction runs with
  | done => exact .empty
  | cons source enter check child leave _ ih =>
    exact .seq ((siblings _ (.head _) source).scoped enter check child leave)
      (ih (fun j mem => siblings j (.tail _ mem)))

/-- Split at the unique checked occurrence of a source row. The
intervals stop before its pattern and resume after its actual body.
In particular, no survival assumption is made about the target. -/
theorem ValueRuns.patternIntervals (runs : ValueRuns d xs t b w order rows z)
    (unique : order.Nodup) (row : (i,pat,v) ∈ rows)
    (index : xs[i]? = some (.mk p body pos))
    (siblings : ∀ j ∈ order, j ≠ i → ∀ {q e loc}, xs[j]? = some (.mk q e loc) →
      SiblingRole c sp d t q e) :
    ∃ q a m target y, BeforeRow d xs t i q target b w order ∧
      Check.enter.run q = .ok ((),a) ∧ Interval c sp b a ∧
      (Check.patternAt d p t none).run a = .ok (pat,m) ∧
      (Check.exprAt d body target).run m = .ok (v,y) ∧ Interval c sp y z := by
  induction runs with
  | done => contradiction
  | @cons start want j r e loc entry result u val past next rest tail finish
      source enter check child leave later ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp row with eq | mem
    · cases eq
      rw [index] at source
      cases source
      refine ⟨_,_,_,_,_,.here,enter,unchanged enter (by cases enter; rfl),check,child,
        .seq (unchanged leave (by cases leave; rfl)) (later.roleInterval ?_)⟩
      intro k hk
      exact siblings k (.tail _ hk) (by rintro rfl; contradiction)
    have ne : j ≠ i := by
      rintro rfl
      apply fresh
      rw [← later.indices]
      exact List.mem_map_of_mem (f := Prod.fst) mem
    obtain ⟨q,a,m,target,y,prior,opened,before,run,expr,after⟩ :=
      ih nd mem (fun k hk => siblings k (.tail _ hk))
    exact ⟨q,a,m,target,y,.next source enter check child leave prior,opened,
      .seq ((siblings j (.head _) ne source).scoped enter check child leave) before,
      run,expr,after⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
