import Pipeline.Surface.Tr.Whole.Records.BodyExprRecording
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingComprehensions

/-! F0019, #440. The expression lane's intrinsic checker induction
also covers the expressions reached by a lifted action. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open Slots (Address Focus Good quiet)
open BodyExpr.Ordinary (Intrinsic FairBranches Below)

variable {policy : Policy} {r : Address}

/-- At full depth a fairness action has the same block and step
cases as a callable. Its expressions use the formula's unit. -/
theorem intrinsicBranches (ok : Passive policy) (values : ValueRules policy r)
    (bodies : Intrinsic policy r) : FairBranches policy r :=
  (formulaCalls ok values (fun j => bodies (quiet r j).mode)).branch

/-- The inherited mode includes the generated and instance flags.
Neither formula entry nor branch dispatch needs its own premise. -/
theorem Rules.ofIntrinsic (ok : Passive policy) (values : ValueRules policy r)
    (bodies : Intrinsic policy r) : Rules policy r :=
  bodies.rules ok values (intrinsicBranches ok values bodies)

variable {k : Focus} {n : Nat}

/-- The expression induction ranges over every mode. In particular
it supplies the quiet calls needed by types in a nested binder. -/
theorem BlockCalls.ofBelow (ih : Below policy k.key n) (ok : Passive policy)
    (values : ValueRules policy k.key) : BlockCalls policy k n :=
  BlockCalls.ofDepth ok (fun i le u => ih.type ok values i le (quiet k.key u).mode)
    (ih.expression values k.mode) (fun i le => ih.type ok values i le k.mode)

theorem Walks.quantified {q bs body pos w}
    (ih : Below policy k.key n) (ok : Passive policy) (values : ValueRules policy k.key)
    (src : Good k (_root_.Surface.Expr.mk (.quant q bs body) pos)) :
    Walks policy k (Check.exprBodyAt (n+1) (.mk (.quant q bs body) pos) w) := by
  have calls := BlockCalls.ofBelow (k := k) ih ok values
  obtain ⟨groups,block⟩ := src.ofExpr.takeExprKind_quant
  exact Walks.quantBody ok (calls.binders ok (Nat.le_refl _) _ _ groups)
    (calls.value ok (Nat.le_refl _) _ _ block)

/-- Both comprehension forms share the same recursive calls. The
sequence flag controls the permitted domains and the projection type. -/
theorem Walks.filtered (seq : Bool) {value bs filter pos w}
    (ih : Below policy k.key n) (ok : Passive policy) (values : ValueRules policy k.key)
    (src : Good k (_root_.Surface.Expr.mk
      (if seq then .seqOf value bs filter else .setOf value bs filter) pos)) :
    Walks policy k (Check.exprBodyAt (n+1) (.mk
      (if seq then .seqOf value bs filter else .setOf value bs filter) pos) w) := by
  have calls := BlockCalls.ofBelow (k := k) ih ok values
  have parts : Good k value ∧ Good k bs ∧ Good k filter := by
    cases seq
    · exact src.ofExpr.takeExprKind_setOf
    · exact src.ofExpr.takeExprKind_seqOf
  exact Walks.comprehension seq ok (calls.binders ok (Nat.le_refl _) _ _ parts.2.1)
    (fun f eq => calls.expr n (Nat.le_refl _) f _ (parts.2.2 f eq))
    (calls.expr n (Nat.le_refl _) value _ parts.1)

/-- The singleton domain and the tuple key route each spend one
step in mapOfAt before reaching their children. -/
theorem Walks.mapContents {key value bs pos w}
    (ih : Below policy k.key n) (ok : Passive policy) (values : ValueRules policy k.key)
    (src : Good k (ExprKind.mapOf key value bs)) :
    Walks policy k (Check.exprBodyAt (n+1) (.mk (.mapOf key value bs) pos) w) := by
  have calls := BlockCalls.ofBelow (k := k) ih ok values
  rw [Check.exprBodyAt.eq_def]
  change Walks policy k (Check.mapOfAt n key value bs w pos)
  cases n with
  | zero => rw [Check.mapOfAt.eq_def]; exact Walks.failure _
  | succ d =>
    refine Walks.mapOfAt ok src ?_ (fun xs => calls.binders ok (by omega) xs false)
      (calls.expr d (by omega))
    intro dom want good
    cases d with
    | zero => rw [Check.domainWantAt.eq_def]; exact Walks.failure _
    | succ i =>
      apply Walks.domainWantAt
      cases dom with
      | in_ e => exact calls.domain (by omega) e want false good.takeDomain_in_
      | type t => exact calls.ty i (by omega) t good.takeDomain_type

theorem Walks.mapBody {key value bs pos w}
    (ih : Below policy k.key n) (ok : Passive policy) (values : ValueRules policy k.key)
    (src : Good k (_root_.Surface.Expr.mk (.mapOf key value bs) pos)) :
    Walks policy k (Check.exprBodyAt (n+1) (.mk (.mapOf key value bs) pos) w) :=
  Walks.mapContents ih ok values src.ofExpr

/-- At the map's own span, only the descendants have source separation.
Their checks preserve both ordinary slots up to the enclosing stamp. -/
theorem mapBeforeStamp {d key value bs pos w s t v}
    (ih : Below (BodyExpr.Ordinary.policy k.key.unit pos) k.key n)
    (plain : k.key.owner = none) (same : k.key.span = pos)
    (room : Slots.Room pos (BodyLimits.Occurrence.visit d (.expr (.mk (.mapOf key value bs) pos))) 1)
    (start : Active k s)
    (run : (Check.exprBodyAt (n+1) (.mk (.mapOf key value bs) pos) w).run s = .ok (v,t)) :
    BodyExpr.ordinaryPair k.key.unit pos t = BodyExpr.ordinaryPair k.key.unit pos s := by
  subst pos
  have src := Slots.children (k := k) room rfl
  exact BodyExpr.Ordinary.keep
    (Walks.mapContents ih BodyExpr.Ordinary.passive (BodyExpr.Ordinary.pairValues plain)
      src run start).2

/-- Run just the statements preceding a charged suffix. Its occurrence
leaves no room for the same span in an earlier statement. Preserve the
local type state for descent and the policy interval for observation. -/
theorem actionPrefix {ss xs : List SStmt} {tail : SExpr} {start b : Check.St}
    (ok : Passive policy) (values : ValueRules policy k.key)
    (bodies : Intrinsic policy k.key)
    (prev : Before (checkDepth-1) start ss b xs)
    (cost : Slots.Cost k.key.span (Slots.suffixSites n xs tail) 1)
    (room : Slots.Room k.key.span (Slots.suffixSites n ss tail) 1)
    (initial : Slots.State k start) :
    Slots.State k b ∧ Slots.Room k.key.span (Slots.suffixSites n xs tail) 1 ∧
      CommittedInterval policy start b := by
  have bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet k.key j) e →
      Walks policy (quiet k.key j) (Check.exprBodyAt d e (some .int)) :=
    fun d _ j e => bodies (quiet k.key j).mode d (by omega) e (some .int)
  have calls := BlockCalls.ofExpressions (k := k) ok values bound (bodies.checked values k.mode)
  induction prev with
  | here => exact ⟨initial,room,.empty⟩
  | @next _ _ s _ _ head ih =>
    obtain ⟨prior,available,interval⟩ := ih (by
      rw [Slots.suffixCons]
      exact Slots.Cost.seq Slots.growsStmt cost)
    rw [Slots.suffixCons] at available
    obtain ⟨front,rest⟩ := available.split Slots.growsStmt cost
    have good : Good k s := Slots.child.stmt (d := n) fun _ => front.none Slots.growsStmt
    have checked := calls.statement ok
      (fun i _ p t => Walks.guardPattern ok values bound i (by omega) p t none)
      (d := checkDepth-1) (by decide) s good
    exact ⟨((Slots.step _).stepStmtAt _ good prior head).1,rest,
      interval.seq (checked head (activeOfState prior)).2⟩

/-- The same intrinsic induction runs the remaining action statements
and return. Pattern checks can revisit a declaration in its home unit. -/
theorem Walks.actionSuffix {ss : List SStmt} {tail : SExpr} {ret : Check.Ty}
    (ok : Passive policy) (values : ValueRules policy k.key)
    (bodies : Intrinsic policy k.key)
    (away : Slots.Apart k.key.span (Slots.suffixSites n ss tail)) :
    Walks policy k (BodyStmt.steps (checkDepth-1) ret ss tail) := by
  have bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet k.key j) e →
      Walks policy (quiet k.key j) (Check.exprBodyAt d e (some .int)) :=
    fun d _ j e => bodies (quiet k.key j).mode d (by omega) e (some .int)
  have calls := BlockCalls.ofExpressions (k := k) ok values bound (bodies.checked values k.mode)
  apply calls.suffix ok _ (by decide) away
  intro i lt p t
  exact Walks.guardPattern ok values bound i (by omega) p t none

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
