import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSetup

/-! F0019, #440. Join the expression and formula traversals to the
shared recording rules for the two ordinary observations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Ordinary
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {pol : Policy} {a : Address}

/-- An intrinsic body entered through exprAt has already spent two
units of checker fuel. Keep its actual mode, including generated jobs. -/
def Intrinsic (pol : Policy) (a : Address) : Prop :=
  ∀ (mode : Mode) d, d+2 ≤ checkDepth → ∀ e w,
    let k : Focus := ⟨a,mode⟩
    Good k e → Walks pol k (Check.exprBodyAt d e w)

/-- Lifted actions enter at full branch depth, even inside a formula
that has consumed most of its own fuel. -/
def FairBranches (pol : Policy) (a : Address) : Prop :=
  ∀ j e state, Good (quiet a j) e → Walks pol (quiet a j) (Check.stepBranch e state)

theorem Intrinsic.checked (bodies : Intrinsic pol a) (values : ValueRules pol a)
    (mode : Mode) (d : Nat) (le : d ≤ checkDepth) (e w)
    (src : Good (⟨a,mode⟩ : Focus) e) :
    Walks pol ⟨a,mode⟩ (Check.exprAt d e w) := by
  intro s v z run
  obtain ⟨i,_,_,rfl,_⟩ := traceExpr run
  exact Walks.exprAt values src (bodies mode i le e w src) run

/-- Integer endpoints, initializers, block expressions and formula
operands all use the same intrinsic traversal. -/
theorem Intrinsic.rules (bodies : Intrinsic pol a) (ok : Passive pol)
    (values : ValueRules pol a) (branches : FairBranches pol a) :
    RecordingFrame.Rules pol a := by
  have bounds : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet a j) e →
      Walks pol (quiet a j) (Check.exprBodyAt d e (some .int)) :=
    fun d lt j e => bodies (quiet a j).mode d (by omega) e (some .int)
  have calls : FormulaCalls pol a :=
    ⟨fun j => bodies.checked values (quiet a j).mode,
     fun j d le => Walks.declarationType ok values bounds d le j,branches⟩
  apply RecordingFrame.Rules.ofChecks ok values bounds
  · intro j e ty
    exact bodies (quiet a j).mode _ (by decide) e (some ty)
  · intro j key
    exact bodies.checked values (localMode j key)
  · intro j e state
    exact temporalFormula ok calls checkDepth state j e 0 false none
  · intro d _ j e state
    exact fairnessEntries ok calls d state j e 0

/-- The same ordinary frame rules out both kinds of fallback write. -/
theorem fallbackWrites {st : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs) (state : c.st = st)
    (bodies : ∀ u sp, Intrinsic (policy u sp) ⟨u,none,sp,none,none⟩)
    (branches : ∀ u sp, FairBranches (policy u sp) ⟨u,none,sp,none,none⟩) :
    SkippedWrites rs c ∧ BooleanFallback rs c := by
  have frames := ordinaryFrames st fun u sp =>
    (bodies u sp).rules passive (pairValues (a := ⟨u,none,sp,none,none⟩) rfl)
      (branches u sp)
  exact ⟨skippedWritesOfFrame selected state frames.1,
    booleanFallbackOfTypeFrame selected state frames.1⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Ordinary
