import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingConstants
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingActions
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingProbes

/-! F0019, #440. Assemble the recording rules with the expression
lane's type traversal. The only expression calls from type declarations
are integer bounds. Initializers have their own expected type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St)
open Slots (Address Good quiet)
open BodyExpr (OrdinaryFrame ordinaryType ordinaryWant)

variable {policy : Policy} {r : Address}

/-- Model settings and declarations evaluate integer bounds with the
same two outer expression steps. A successful run pays both steps. -/
theorem Walks.rangeInput (values : ValueRules policy r)
    (bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet r j) e →
      Walks policy (quiet r j) (Check.exprBodyAt d e (some .int)))
    (d : Nat) (lt : d+1 < checkDepth) (j e) (src : Good (quiet r j) e) :
    Walks policy (quiet r j) (Check.exprAt d e (some .int)) := by
  intro s v z run
  obtain ⟨i,_,_,rfl,_⟩ := BodyExpr.traceExpr run
  exact Walks.exprAt values src (bound i (by omega) j e src) run

/-- A generic instantiation may check arguments at the use site, then
switch to a declaration site. Recur on the remaining type depth in both
cases. A successful endpoint needs a bound step and two expression steps. -/
theorem Walks.declarationType (ok : Passive policy) (values : ValueRules policy r)
    (bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet r j) e →
      Walks policy (quiet r j) (Check.exprBodyAt d e (some .int))) :
    ∀ n, n ≤ checkDepth → ∀ u t, Good (quiet r u) t →
      Walks policy (quiet r u) (Check.tyAt n t) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro le u t good
    refine BodyExpr.Ordinary.typeWalk ok ?_ ?_ good
    · intro d lt j e neg input
      cases d with
      | zero => rw [Check.boundConstAt.eq_def]; exact Walks.failure _
      | succ d =>
        exact BodyExpr.Ordinary.endpoint ok (Walks.rangeInput values bound d (by omega) j e input)
    · intro d lt j key args sp input
      cases d with
      | zero => rw [Check.instGenericAt.eq_def]; exact Walks.failure _
      | succ d =>
        apply BodyExpr.Ordinary.generic (ih d (by omega) (by omega) j) _ input
        intro ts
        cases d with
        | zero => rw [Check.instTysAt.eq_def]; exact Walks.failure _
        | succ d => exact BodyExpr.Ordinary.instanceTypes ok (ih d (by omega) (by omega))

/-- A qualified constructor can follow an alias. Its declaration runs
at the alias's home, so the same integer-bound proof used for type
registration covers it even in a generated job. -/
theorem Walks.guardPattern {k : Slots.Focus} (ok : Passive policy)
    (values : ValueRules policy k.key)
    (bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet k.key j) e →
      Walks policy (quiet k.key j) (Check.exprBodyAt d e (some .int)))
    (d : Nat) (le : d ≤ checkDepth) (p t names) :
    Walks policy k (Check.patternAt d p t names) := by
  apply Walks.patternAt ok
  intro i lt path w
  cases i with
  | zero => rw [Check.resolveCtorAt.eq_def]; exact Walks.failure _
  | succ i =>
    apply Walks.resolveCtorAt
    intro key name
    cases i with
    | zero => rw [Check.typeNamedAt.eq_def]; exact Walks.failure _
    | succ i =>
      exact BodyExpr.Ordinary.typeNamed ok
        (Walks.declarationType ok values bound i (by omega))

/-- Local annotations keep the caller's mode for range endpoints and
written type arguments. Alias targets and instance fields use their
declaration unit. Recursive expressions consume at least two steps. -/
theorem Walks.focusType {k : Slots.Focus} (ok : Passive policy) (n : Nat)
    (expr : ∀ i, i+1 < n → ∀ e, Good k e → Walks policy k (Check.exprAt i e (some .int)))
    (home : ∀ i, i+1 < n → ∀ u t, Good (quiet k.key u) t →
      Walks policy (quiet k.key u) (Check.tyAt i t)) :
    ∀ t, Good k t → Walks policy k (Check.tyAt n t) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t src
    have localTy : ∀ i, i < n → ∀ a, Good k a → Walks policy k (Check.tyAt i a) :=
      fun i lt => ih i lt (fun j h => expr j (by omega)) (fun j h => home j (by omega))
    cases n with
    | zero => rw [Check.tyAt.eq_def]; exact Walks.failure _
    | succ d =>
      refine BodyExpr.Ordinary.typeStep ok (localTy d (by omega)) ?_ ?_ ?_ ?_ src
      · intro nm
        match d with
        | 0 => rw [Check.namedTypeAt.eq_def]; exact Walks.failure _
        | 1 =>
          rw [Check.namedTypeAt.eq_def]
          dsimp only
          apply Walks.bind
          · intro _ _ _ run; cases run; exact .refl _
          intro _
          rw [Check.typeNamedAt.eq_def]
          exact Walks.failure _
        | i+2 => exact BodyExpr.Ordinary.namedType ok (home i (by omega))
      · intro key nm
        cases d with
        | zero => rw [Check.typeNamedAt.eq_def]; exact Walks.failure _
        | succ i => exact BodyExpr.Ordinary.typeNamed ok (home i (by omega))
      · intro e neg good
        cases d with
        | zero => rw [Check.boundConstAt.eq_def]; exact Walks.failure _
        | succ i => exact BodyExpr.Ordinary.endpoint ok (expr i (by omega) e good)
      · intro key ts pos good
        cases d with
        | zero => rw [Check.instGenericAt.eq_def]; exact Walks.failure _
        | succ i =>
          apply BodyExpr.Ordinary.generic (localTy i (by omega)) _ good
          intro tys
          cases i with
          | zero => rw [Check.instTysAt.eq_def]; exact Walks.failure _
          | succ j => exact BodyExpr.Ordinary.instanceTypes ok (home j (by omega))

/-- Probes under a nested block only need smaller calls. On a cache
miss the instance's fields use the declaration unit, while written
arguments use the surrounding mode. -/
theorem BlockCalls.ofDepth {k : Slots.Focus} {n : Nat} (ok : Passive policy)
    (home : ∀ i, i ≤ n → ∀ u t, Good (quiet k.key u) t →
      Walks policy (quiet k.key u) (Check.tyAt i t))
    (expr : ∀ d, d ≤ n → ∀ e w, Good k e → Walks policy k (Check.exprAt d e w))
    (ty : ∀ d, d ≤ n → ∀ t, Good k t → Walks policy k (Check.tyAt d t)) :
    BlockCalls policy k n := by
  refine ⟨expr,ty,?_⟩
  intro d lt e src
  cases d with
  | zero => rw [Check.actionCallAt.eq_def]; exact Walks.failure _
  | succ d =>
    apply Walks.actionCallAt ok src.ofExpr (fun a => expr d (by omega) a none)
    · intro as good ps name sp
      cases d with
      | zero => rw [Check.callArgsAt.eq_def]; exact Walks.failure _
      | succ d => exact Walks.callArgsAt good (expr d (by omega)) ps name sp
    · intro base ts sp good
      cases d with
      | zero => rw [Check.instGenericAt.eq_def]; exact Walks.failure _
      | succ d =>
        apply BodyExpr.Ordinary.generic (ty d (by omega)) _ good
        intro tys
        cases d with
        | zero => rw [Check.instTysAt.eq_def]; exact Walks.failure _
        | succ d => exact BodyExpr.Ordinary.instanceTypes ok (home d (by omega))
    · exact Walks.ensureMonoAt ok (fun i _ => home i (by omega))

/-- All action probes in this job use the same checks as the ordinary
block traversal. A cache miss checks the instance's fields at home,
whereas written type arguments use the surrounding job's mode. -/
theorem BlockCalls.ofChildren {k : Slots.Focus} (ok : Passive policy)
    (values : ValueRules policy k.key)
    (bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet k.key j) e →
      Walks policy (quiet k.key j) (Check.exprBodyAt d e (some .int)))
    (expr : ∀ d, d ≤ checkDepth → ∀ e w, Good k e → Walks policy k (Check.exprAt d e w))
    (ty : ∀ d, d ≤ checkDepth → ∀ t, Good k t → Walks policy k (Check.tyAt d t)) :
    BlockCalls policy k checkDepth :=
  BlockCalls.ofDepth ok (Walks.declarationType ok values bound) expr ty

/-- Local annotation checks and action probes both follow from
the job's recursive expression checks and the declaration bounds. -/
theorem BlockCalls.ofExpressions {k : Slots.Focus} (ok : Passive policy)
    (values : ValueRules policy k.key)
    (bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet k.key j) e →
      Walks policy (quiet k.key j) (Check.exprBodyAt d e (some .int)))
    (expr : ∀ d, d ≤ checkDepth → ∀ e w, Good k e → Walks policy k (Check.exprAt d e w)) :
    BlockCalls policy k checkDepth := by
  apply BlockCalls.ofChildren ok values bound expr
  intro n le
  exact Walks.focusType ok n (fun i _ e => expr i (by omega) e (some .int))
    (fun i _ => Walks.declarationType ok values bound i (by omega))

/-- Assemble the block induction with guard patterns checked at their
actual declaration units. -/
theorem Blocks.ofChildren (ok : Passive policy) (values : ValueRules policy r)
    (bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet r j) e →
      Walks policy (quiet r j) (Check.exprBodyAt d e (some .int)))
    (calls : ∀ j key, BlockCalls policy ⟨r,Slots.localMode j key⟩ checkDepth) :
    Blocks policy r := by
  refine Blocks.ofCalls ok ?_ calls
  intro j key d lt p t
  exact Walks.guardPattern ok values bound d (by omega) p t none

/-- Type, callable, constant and owner resolution use the same bounded
recursion. Values are supplied only for real rows at their assignment
units, via the source evidence of the committed definition pass. -/
theorem Rules.ofBodies (ok : Passive policy) (values : ValueRules policy r)
    (bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet r j) e →
      Walks policy (quiet r j) (Check.exprBodyAt d e (some .int)))
    (assign : ∀ j e ty, Good (quiet r j) e →
      Walks policy (quiet r j) (Check.exprBodyAt (checkDepth-2) e (some ty)))
    (blocks : Blocks policy r)
    (model : Walks policy (quiet r 0) (Check.lowerModel false)) :
    Rules policy r := by
  have ty := Walks.declarationType ok values bound
  refine ⟨ok,registrationPrefix (BodyExpr.Ordinary.preliminaryTypes ok)
    (BodyExpr.Ordinary.preliminaryConsts ok) ?_,?_,BodyExpr.Ordinary.derived ok,
    declareSpecs ok,?_,?_,blocks,Walks.inUnit ok model⟩
  · apply BodyExpr.Ordinary.definitions ok
    intro u t good n depth
    exact ty n (by rcases depth with rfl | rfl <;> omega) u t good
  · intro s t headers run
    exact BodyExpr.Ordinary.callableInterval ok
      (fun j t good n le => ty n le j t good) headers run
  · intro s t sources run
    refine definedConstants ok ?_ ?_ sources run
    · intro u key sp
      exact BodyExpr.Ordinary.constType (d := checkDepth-1) ok (ty _ (Nat.sub_le _ _))
    · intro j e expected good
      exact Walks.exprAt (d := checkDepth-2) values good (assign j e expected good)
  · intro u s t name out active run
    exact BodyExpr.Ordinary.namedType (n := checkDepth-2) (k := quiet r u) (name := name)
      ok (ty _ (Nat.sub_le _ _)) run active

/-- A fairness formula delegates to the entry checker one level
below its own depth. The final tag is a pure return. -/
theorem Walks.fairAt {k : Slots.Focus} {d e state depth}
    (entry : Walks policy k (Check.fairnessInAt d e state depth)) :
    Walks policy k (Check.fairAt (d+1) e state depth) := by
  rw [Check.fairAt.eq_def]
  exact entry.bind fun _ => Walks.pure _

/-- Build both the job and model intervals from their recursive
checks. Direct fairness entries start at full depth. A formula uses
the preceding depth, with the same source and declaration unit. -/
theorem Rules.ofChecks (ok : Passive policy) (values : ValueRules policy r)
    (bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet r j) e →
      Walks policy (quiet r j) (Check.exprBodyAt d e (some .int)))
    (assign : ∀ j e ty, Good (quiet r j) e →
      Walks policy (quiet r j) (Check.exprBodyAt (checkDepth-2) e (some ty)))
    (expr : ∀ j key d, d ≤ checkDepth → ∀ e w,
      let k : Slots.Focus := ⟨r,Slots.localMode j key⟩
      Good k e → Walks policy k (Check.exprAt d e w))
    (temporal : ∀ u e state, Good (quiet r u) e →
      Walks policy (quiet r u) (Check.temporal e state 0 false none))
    (fairness : ∀ d, d = checkDepth-1 ∨ d = checkDepth → ∀ u e state, Good (quiet r u) e →
      Walks policy (quiet r u) (Check.fairnessInAt d e state 0)) :
    Rules policy r := by
  apply Rules.ofBodies ok values bound assign
  · exact Blocks.ofChildren ok values bound fun j key =>
      BlockCalls.ofExpressions ok values bound (expr j key)
  · apply BodyExpr.Ordinary.modelLowering ok (Walks.rangeInput values bound) temporal
    · intro u e state src
      exact Walks.fairAt (fairness (checkDepth-1) (.inl rfl) u e state src)
    · exact fairness checkDepth (.inr rfl)

/-- Ordinary formulas check captured expressions at their home unit.
The same expression induction gives bounds, binder types and the
full-depth branch check of a lifted action. -/
theorem formulaCalls (ok : Passive policy) (values : ValueRules policy r)
    (body : ∀ j d, d+2 ≤ checkDepth → ∀ e w, Good (quiet r j) e →
      Walks policy (quiet r j) (Check.exprBodyAt d e w)) :
    BodyExpr.Ordinary.FormulaCalls policy r := by
  have bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet r j) e →
      Walks policy (quiet r j) (Check.exprBodyAt d e (some .int)) :=
    fun d _ j e => body j d (by omega) e (some .int)
  have calls : ∀ j, BlockCalls policy (quiet r j) checkDepth := by
    intro j
    apply BlockCalls.ofExpressions ok values bound
    intro d le e w src s v z run
    obtain ⟨i,_,_,rfl,_⟩ := BodyExpr.traceExpr run
    exact Walks.exprAt values src (body j i le e w src) run
  refine ⟨fun j => (calls j).expr,fun j => (calls j).ty,?_⟩
  intro j e state src
  apply (calls j).stepBranch ok _ e state src
  intro i lt p t
  exact Walks.guardPattern ok values bound i (by omega) p t none

/-- The temporal and fairness inductions follow quantified bodies
and registered formulas. Their calls back to the value checker run in
ordinary declaration mode, separate from callable job modes. -/
theorem Rules.ofExpressions (ok : Passive policy) (values : ValueRules policy r)
    (body : ∀ j d, d+2 ≤ checkDepth → ∀ e w, Good (quiet r j) e →
      Walks policy (quiet r j) (Check.exprBodyAt d e w))
    (expr : ∀ j key d, d ≤ checkDepth → ∀ e w,
      let k : Slots.Focus := ⟨r,Slots.localMode j key⟩
      Good k e → Walks policy k (Check.exprAt d e w)) :
    Rules policy r := by
  have calls := formulaCalls ok values body
  refine Rules.ofChecks ok values ?_ ?_ expr ?_ ?_
  · intro d lt j e
    exact body j d (by omega) e (some .int)
  · intro j e ty
    exact body j (checkDepth-2) (by decide) e (some ty)
  · intro u e state
    exact BodyExpr.Ordinary.temporalFormula ok calls checkDepth state u e 0 false none
  · intro d _ u e state
    exact BodyExpr.Ordinary.fairnessEntries ok calls d state u e 0

/-- The ordinary pair observer supplies both expression-lane projections
from one traversal, even in the presence of generated same-span jobs. -/
theorem ordinaryFrames (st : St)
    (steps : ∀ u sp, Rules (BodyExpr.Ordinary.policy u sp) ⟨u,none,sp,none,none⟩) :
    OrdinaryFrame ordinaryType st ∧ OrdinaryFrame ordinaryWant st := by
  constructor
  · intro g m w p u sp k sig registered direct
    exact congrArg Prod.fst (BodyExpr.Ordinary.keep
      ((steps u sp).ordinary (p := p) sig registered direct))
  · intro g m w p u sp k sig registered direct
    exact congrArg Prod.snd (BodyExpr.Ordinary.keep
      ((steps u sp).ordinary (p := p) sig registered direct))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
