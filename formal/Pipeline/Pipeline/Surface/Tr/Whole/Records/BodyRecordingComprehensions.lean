import Pipeline.Surface.Tr.Whole.Records.BodyRecordingDomains

/-! F0019, #440. A quantifier or comprehension runs its own scoped
binder loop. The enclosing value stamp is handled by Walks.exprAt. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open Slots (Focus Good)

variable {policy : Policy} {k : Focus} {d : Nat} {bs : List SBinder}
  {sp : Span} {want : Option Check.Ty}

/-- Only sum permits sequence domains. Choose checks its predicate
against Bool just like all and exists, even when it returns an integer. -/
theorem Walks.quantBody {q : Quant} {body : _root_.Surface.Block}
    (ok : Passive policy)
    (bindings : Walks policy k (Check.bindersAt d bs (q == .sum)))
    (value : Walks policy k (Check.blockAt d body (if q == .sum then none else some .bool))) :
    Walks policy k (Check.exprBodyAt (d+1) (.mk (.quant q bs body) sp) want) := by
  rw [Check.exprBodyAt.eq_def]
  cases q <;> apply Walks.scope ok <;> apply Walks.bind bindings <;> rintro ⟨tys,parts⟩
  all_goals
    apply Walks.bind value
    intro v
    first | exact Walks.pure _ | skip
  by_cases integral : Check.isInt v.ty = true
  · simp only [integral,↓reduceIte]; exact Walks.pure _
  · simp only [integral]
    intro _ _ _ run
    obtain ⟨_,_,_,bad⟩ := bindRun run
    contradiction

/-- The optional guard sees a Boolean expectation. The projection
runs after that guard, with the element type of the requested container. -/
theorem Walks.comprehension (seq : Bool) {value : SExpr} {filter : Option SExpr}
    (ok : Passive policy) (bindings : Walks policy k (Check.bindersAt d bs seq))
    (guard : ∀ f, filter = some f → Walks policy k (Check.exprAt d f (some .bool)))
    (project : Walks policy k (Check.exprAt d value (if seq then
        match want with | some (.seq t) => some t | _ => none
      else
        match want with | some (.set t) => some t | _ => none))) :
    Walks policy k (Check.exprBodyAt (d+1) (.mk
      (if seq then .seqOf value bs filter else .setOf value bs filter) sp) want) := by
  rw [Check.exprBodyAt.eq_def]
  cases seq <;> cases filter <;> apply Walks.scope ok <;> apply Walks.bind bindings <;> intro _
  all_goals
    first
    | exact project.bind fun _ => Walks.pure _
    | exact (guard _ rfl).bind fun _ => project.bind fun _ => Walks.pure _

/-- A singleton map checks the domain against the expected key type.
The tuple route instead checks the key under the original binders and
installs the projections in a fresh scope before checking the value. -/
theorem Walks.mapOfAt {key value : SExpr}
    (ok : Passive policy) (src : Good k (ExprKind.mapOf key value bs))
    (domain : ∀ dom w, Good k dom → Walks policy k (Check.domainWantAt d dom w))
    (bindings : ∀ xs, Good k xs → Walks policy k (Check.bindersAt d xs false))
    (expr : ∀ e w, Good k e → Walks policy k (Check.exprAt d e w)) :
    Walks policy k (Check.mapOfAt (d+1) key value bs want sp) := by
  obtain ⟨a,b,groups⟩ := src.takeExprKind_mapOf
  rw [Check.mapOfAt.eq_def]
  dsimp only
  split
  case' h_1 =>
    split
    case' h_1 =>
      split
      · apply Walks.scope ok
        apply Walks.bind (domain _ _ (groups _ (.head _)).takeBinder_mk.2)
        intro t
        apply Walks.bind (Walks.notePat ok _ t)
        intro _
        apply Walks.bind (Walks.bindName ok _ t _)
        intro _
        exact (expr value _ b).bind fun _ => Walks.pure _
  all_goals
    split
    · apply Walks.scope ok
      apply Walks.bind (Walks.scope ok ((bindings _ groups).bind fun _ =>
        (expr key none a).bind fun v => Walks.pure v.ty))
      intro kt
      split
      · apply Walks.bind (Walks.bindName ok _ kt _)
        intro _
        apply Walks.bind
        · apply Walks.loop
          rintro ⟨name,t⟩ _ _
          exact (Walks.bindName ok name t .none).bind fun _ => Walks.pure _
        · intro _
          exact (expr value _ b).bind fun _ => Walks.pure _
      · intro _ _ _ run; cases run
    · intro _ _ _ run; cases run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
