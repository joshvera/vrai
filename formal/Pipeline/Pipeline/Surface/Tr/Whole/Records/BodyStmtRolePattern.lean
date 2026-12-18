import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleWalk
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingGuards

/-! F0019, #440. Follow the role writes of a pattern through the
committed checker calls, including a rolled-back constructor probe. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory.RecordingFrame BodyHistory.Slots
open BodyLimits.Occurrence

variable {P : Policy} {k : Focus} {d : Nat} {p : _root_.Surface.Pattern}
  {t : Check.Ty} {sp : Span} {bound : Option (List (String × Check.Ty))}

def RoleWrites (P : Policy) (k : Focus) (p : _root_.Surface.Pattern) : Prop :=
  ∀ s, Charged s p → ∀ t role,
    Walks P k (modify (fun b => { b with patternRoles := b.observePattern s t role }) : M Unit)

theorem RoleWrites.root (writes : RoleWrites P k p) (t role) :
    Walks P k (modify (fun b => { b with patternRoles := b.observePattern p.sp t role }) : M Unit) :=
  writes _ (fun _ => patternCost p) t role

theorem RolePassive.bindName (ok : RolePassive P) (name ty plain) :
    Walks P k (Check.bind name ty plain) := by
  unfold Check.bind
  intro b x z run active
  refine ⟨?_,.checked run ?_⟩
  · cases run
    exact ⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩
  · apply ok; intro; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem writeStep {s b : St} {role : Check.PatternRole}
    (writes : RoleWrites P k p) (h : BodyHistory.RecordingFrame.Prefix P k s b) :
    BodyHistory.RecordingFrame.Prefix P k s { b with patternRoles := b.observePattern p.sp t role } :=
  (writes.root t role).extend h (v := ()) rfl

/- Use the shared lexical traversal for control flow. Keep the
individual table updates as goals for the occurrence proof. -/
open Lean Elab Tactic in
elab "recording_role" : tactic => do
  let g ← getMainGoal
  let pending ← IO.mkRef ([] : List MVarId)
  BodyExpr.Lexical.preserveProof ``BodyHistory.RecordingFrame.Prefix (fun goal => pending.modify (goal :: ·)) g
  replaceMainGoal (← pending.get).reverse

/-- The variant probe commits its effects exactly on success. Both
the constructor and binding branches observe the source path. -/
theorem pathRoles {path : _root_.Surface.Path} (ok : RolePassive P)
    (resolve : Walks P k (Check.resolveCtorAt d path (some t)))
    (writes : RoleWrites P k (.mk (.path path) sp)) :
    Walks P k (Check.patternAt (d+1) (.mk (.path path) sp) t bound) := by
  rw [Check.patternAt.eq_def]
  dsimp only
  apply Walks.fromEmpty
  intro s
  have ctor : BodyExpr.Lexical.Keeps (BodyHistory.RecordingFrame.Prefix P k s) (Check.resolveCtorAt d path (some t)) :=
    resolve.extend
  have name : ∀ x t o, BodyExpr.Lexical.Keeps (BodyHistory.RecordingFrame.Prefix P k s) (Check.bind x t o) :=
    fun x t o => (ok.bindName _ _ _).extend
  recording_role
  all_goals exact writeStep writes (by assumption)

variable {ps : List _root_.Surface.Pattern}

/-- Zipping the payload with its types only visits children of the
source pattern. No hypothesis is needed for unrelated patterns. -/
private theorem zipRoles {α : Type} {xs : List α} {ty : α → Check.Ty}
    (children : ∀ q ∈ ps, ∀ t, Walks P k (Check.patternAt d q t bound)) :
    Walks P k ((ps.zip xs).mapM fun (q,x) => Check.patternAt d q (ty x) bound) := by
  apply Walks.fromEmpty
  intro s
  apply BodyExpr.Lexical.listMap
  rintro ⟨q,x⟩ mem
  exact (children q (List.of_mem_zip mem).1 _).extend

theorem tupleRoles (children : ∀ q ∈ ps, ∀ t, Walks P k (Check.patternAt d q t bound)) :
    Walks P k (Check.patternAt (d+1) (.mk (.tuple ps) sp) t bound) := by
  rw [Check.patternAt.eq_def]
  dsimp only
  split
  · split
    · exact Walks.failure _
    apply Walks.bind (zipRoles (ty := id) children)
    intro _; exact Walks.pure _
  apply Walks.fromEmpty
  intro s
  recording_pattern

theorem positionalRoles {path : _root_.Surface.Path}
    (resolve : Walks P k (Check.resolveCtorAt d path (some t)))
    (writes : RoleWrites P k (.mk (.positional path ps) sp))
    (children : ∀ q ∈ ps, ∀ t, Walks P k (Check.patternAt d q t bound)) :
    Walks P k (Check.patternAt (d+1) (.mk (.positional path ps) sp) t bound) := by
  rw [Check.patternAt.eq_def]
  dsimp only
  apply Walks.bind resolve
  intro ctor
  split
  · split
    · intro b v z run
      obtain ⟨_,_,_,rest⟩ := BodyHistory.bindRun run
      obtain ⟨_,_,bad,_⟩ := BodyHistory.bindRun rest
      contradiction
    apply Walks.bind
    · apply Walks.fromEmpty
      intro s
      recording_pattern
    intro cs
    split
    · exact Walks.failure _
    apply Walks.bind (zipRoles (ty := Check.Field.ty) children)
    intro _
    apply Walks.bind (writes.root _ _)
    intro _; exact Walks.pure _
  exact Walks.failure _

private theorem roleScope (ok : RolePassive P) (enter : Bool) :
    Walks P k (if enter then Check.enter else Check.leave) := by
  cases enter <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    first | unfold Check.leave | unfold Check.enter
  all_goals
    intro b v z run active
    refine ⟨?_,.checked run ?_⟩
    · cases run
      exact ⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩
    · apply ok; intro; exact ⟨rfl,rfl,rfl,rfl⟩

theorem alternativeRoles (ok : RolePassive P)
    (children : ∀ q ∈ ps, ∀ names, Walks P k (Check.patternAt d q t names)) :
    Walks P k (Check.patternAt (d+1) (.mk (.or ps) sp) t bound) := by
  have first : Walks P k (Check.patternAt d ps.head! t bound) := by
    cases ps with
    | nil =>
      change Walks P k (Check.patternAt d (.mk .wild ⟨0,0⟩) t bound)
      cases d <;> rw [Check.patternAt.eq_def]
      · exact Walks.failure _
      · exact Walks.pure _
    | cons q qs => exact children q (.head _) _
  rw [Check.patternAt.eq_def]
  dsimp only
  apply Walks.read
  intro _ _
  apply Walks.bind first
  intro _
  apply Walks.read
  intro _ _
  apply Walks.bind
  · apply Walks.fromEmpty
    intro s
    recording_pattern
  intro _
  apply Walks.bind
  · apply Walks.loop
    intro q mem acc
    unfold Check.scope
    apply Walks.fromEmpty
    intro s
    have next : ∀ names, BodyExpr.Lexical.Keeps (BodyHistory.RecordingFrame.Prefix P k s)
        (Check.patternAt d q t names) := fun names => (children q (List.mem_of_mem_tail mem) names).extend
    have enter : BodyExpr.Lexical.Keeps (BodyHistory.RecordingFrame.Prefix P k s) Check.enter :=
      (roleScope (k := k) ok true).extend
    have leave : BodyExpr.Lexical.Keeps (BodyHistory.RecordingFrame.Prefix P k s) Check.leave :=
      (roleScope (k := k) ok false).extend
    recording_pattern
  intro _; exact Walks.pure _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
