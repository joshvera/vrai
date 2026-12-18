import Pipeline.Surface.Tr.Whole.Records.BodyRecordingPass
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleSites

/-! F0019, #440. The existing passive updates may replace the role
table. Isolate the stronger traversal rule needed by a pattern observer.
The caller must also account for resolver calls, which may visit aliases. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory.RecordingFrame
open BodyHistory.Slots
open BodyLimits.Occurrence

def RolePassive (P : Policy) : Prop :=
  ∀ f : St → St, (∀ b, (f b).tyAt = b.tyAt ∧ (f b).wantAt = b.wantAt ∧
    (f b).monoWant = b.monoWant ∧ (f b).patternRoles = b.patternRoles) →
    ∀ b, P.checked (modify f : M Unit) b

/-- Open shared traversal rule. Each write must be justified at a
source occurrence. Resolver effects have a separate induction premise. -/
def WalksPatternRoles : Prop :=
  ∀ {P : Policy} {k : Focus} {n d : Nat} {p : _root_.Surface.Pattern},
    RolePassive P →
    (∀ i, i < d → ∀ path w, Walks P k (Check.resolveCtorAt i path w)) →
    (∀ s t r, ¬ ByRole.Apart s (visit n (.pat p)) .pattern →
      Walks P k (modify (fun b => { b with patternRoles := b.observePattern s t r }) : M Unit)) →
    ∀ t bound, Walks P k (Check.patternAt d p t bound)

variable {c : Cx} {sp pos : Span} {k : Focus} {n d : Nat} {t : Check.Ty}

theorem rolePassive : RolePassive (policy c sp) := by
  intro f same b x z run
  cases run
  exact .inl (same b).2.2.2

theorem apartWrite (diff : pos ≠ sp) (role : Check.PatternRole) :
    Walks (policy c sp) k
      (modify (fun b => { b with patternRoles := b.observePattern pos t role }) : M Unit) := by
  intro b x z run active
  refine ⟨?_,.checked run ?_⟩
  · cases run
    exact ⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩
  · intro y a eq
    cases eq
    exact .inr ⟨pos,t,role,Safe.apart (.inr diff),rfl⟩

theorem apartPattern {p : _root_.Surface.Pattern} {b z : St} {ip bound}
    (walk : WalksPatternRoles)
    (resolve : ∀ i, i < d → ∀ path w, Walks (policy c sp) k (Check.resolveCtorAt i path w))
    (away : ByRole.Apart sp (visit n (.pat p)) .pattern)
    (run : (Check.patternAt d p t bound).run b = .ok (ip,z)) (start : Active k b) :
    Active k z ∧ Interval c sp b z := by
  refine walk (p := p) (n := n) rolePassive resolve ?_ t bound run start
  intro s ty r charged
  exact apartWrite (by rintro rfl; exact charged away) r

/-- Each sibling has its own temporary scope. Entering and leaving
preserve the active sources and do not record a pattern role. -/
theorem apartVisits {ps : List _root_.Surface.Pattern} {first b z : St}
    (walk : WalksPatternRoles)
    (resolve : ∀ i, i < d → ∀ path w, Walks (policy c sp) k (Check.resolveCtorAt i path w))
    (away : ∀ p ∈ ps, ByRole.Apart sp (visit n (.pat p)) .pattern)
    (runs : MatchRhs.Sibling.Visits d t first ps b z) (start : Active k b) :
    Active k z ∧ Interval c sp b z := by
  induction runs with
  | nil => exact ⟨start,.empty⟩
  | @cons b z p ps a u m ip enter run _ leave _ ih =>
    have opened : Active k a := by
      cases enter
      exact ⟨start.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,start.mode⟩
    obtain ⟨post,body⟩ := apartPattern walk resolve (away p (.head _)) run opened
    have closed : Active k m := by
      cases leave
      exact ⟨post.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,post.mode⟩
    obtain ⟨last,tail⟩ := ih (fun q mem => away q (.tail _ mem)) closed
    exact ⟨last,.seq (unchanged enter (by cases enter; rfl))
      (.seq body (.seq (unchanged leave (by cases leave; rfl)) tail))⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
