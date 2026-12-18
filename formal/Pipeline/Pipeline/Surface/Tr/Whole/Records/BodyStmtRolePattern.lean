import Pipeline.Surface.Tr.Whole.Records.BodyRecordingPass
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleSites
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingGuards

/-! F0019, #440. Follow the role writes of a pattern through the
committed checker calls, including a rolled-back constructor probe. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory.RecordingFrame BodyHistory.Slots
open BodyLimits.Occurrence

def RolePassive (P : Policy) : Prop :=
  ∀ f : St → St, (∀ b, (f b).tyAt = b.tyAt ∧ (f b).wantAt = b.wantAt ∧
    (f b).monoWant = b.monoWant ∧ (f b).patternRoles = b.patternRoles) →
    ∀ b, P.checked (modify f : M Unit) b

/-- Each write is justified at a
source occurrence. Resolver effects have a separate induction premise. -/
def WalksPatternRoles : Prop :=
  ∀ {P : Policy} {k : Focus} {n d : Nat} {p : _root_.Surface.Pattern},
    RolePassive P →
    (∀ i, i < d → ∀ path w, Walks P k (Check.resolveCtorAt i path w)) →
    (∀ s t r, ¬ ByRole.Apart s (visit n (.pat p)) .pattern →
      Walks P k (modify (fun b => { b with patternRoles := b.observePattern s t r }) : M Unit)) →
    ∀ t bound, Walks P k (Check.patternAt d p t bound)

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

open BodyHistory (bindRun)

private theorem fieldsAcc {α β : Type} {xs : List α} {init last : β}
    {body : α → β → M (ForInStep β)} {b z : St} (Q : β → Prop)
    (run : (forIn xs init body).run b = .ok (last,z)) (start : Q init)
    (step : ∀ x ∈ xs, ∀ a, Q a → ∀ u s m, (body x a).run u = .ok (s,m) →
      match s with | .done a | .yield a => Q a) : Q last := by
  induction xs generalizing init b with
  | nil => rw [List.forIn_nil] at run; cases run; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨s,m,head,tail⟩ := bindRun run
    have ok := step x (.head _) init start b s m head
    cases s with
    | done => cases tail; exact ok
    | yield => exact ih tail ok (fun y mem => step y (.tail _ mem))

variable {xs : Named} {path : _root_.Surface.Path} {rest : Bool}

/-- Every checked struct row refers to an explicit field pattern
or the implicit path at the source identifier. -/
theorem structSources {b z : St} {id fs rows}
    (run : (Check.structPattern id fs path xs rest sp).run b = .ok (rows,z)) :
    ∀ row ∈ rows, row.2.1 ∈ xs.map (fun x => shorthand x.1 x.2) := by
  unfold Check.structPattern at run
  obtain ⟨_,_,_,run⟩ := bindRun run
  obtain ⟨_,_,_,run⟩ := bindRun run
  obtain ⟨_,_,_,run⟩ := bindRun run
  dsimp -zeta only at run
  extract_lets -underBinder +onlyGivenNames name go at run
  have actual : ∃ owner a, (go owner).run a = .ok (rows,z) := by
    clear_value go
    repeat' first | contradiction | (rw [pure_bind] at run; exact ⟨_,_,run⟩) | split at run
  clear run
  obtain ⟨owner,a,run⟩ := actual
  dsimp -zeta only [go] at run
  extract_lets -underBinder +onlyGivenNames check at run
  have ready : (check ()).run a = .ok (rows,z) := by
    clear_value check
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
    exact run
  clear run
  dsimp -zeta only [check] at ready
  extract_lets -underBinder +onlyGivenNames visitFields at ready
  have visited : (visitFields ()).run a = .ok (rows,z) := by
    clear_value visitFields
    split at ready
    · exact ready
    obtain ⟨_,_,bad,_⟩ := bindRun ready; contradiction
  clear ready
  dsimp -zeta only [visitFields] at visited
  obtain ⟨last,m,loop,done⟩ := bindRun visited
  have collected := fieldsAcc (fun acc => ∀ row ∈ acc.1.toList,
    row.2.1 ∈ xs.map (fun x => shorthand x.1 x.2)) loop (by simp) (by
      intro x mem acc prev u step a h
      dsimp only at h
      repeat' first | contradiction | split at h
      all_goals
        cases h
        intro row member
        rw [Array.toList_push] at member
        rcases List.mem_append.mp member with earlier | last
        · exact prev _ earlier
        · cases List.mem_singleton.mp last
          exact List.mem_map_of_mem mem)
  dsimp only at done
  repeat' first | contradiction | split at done | (cases done; exact collected)

theorem namedRoles
    (resolve : Walks P k (Check.resolveCtorAt d path (some t)))
    (writes : RoleWrites P k (.mk (.named path xs rest) sp))
    (children : ∀ q ∈ xs.map (fun x => shorthand x.1 x.2), ∀ t,
      Walks P k (Check.patternAt d q t bound)) :
    Walks P k (Check.patternAt (d+1) (.mk (.named path xs rest) sp) t bound) := by
  rw [Check.patternAt.eq_def]
  dsimp only
  apply Walks.bind (Walks.structFields _)
  intro struct
  split
  · intro b v z run
    obtain ⟨rows,a,plan,steps⟩ := bindRun run
    apply Carries.trans (Walks.structPattern _ _ _ _ _ _ plan)
    suffices Walks P k _ from this steps
    apply Walks.bind
    · apply Walks.loop
      intro row mem acc
      apply Walks.bind (children _ (structSources plan row mem) _)
      intro _; exact Walks.pure _
    intro _; exact Walks.pure _
  apply Walks.bind resolve
  intro ctor
  split
  · split
    · intro b v z run
      obtain ⟨_,_,_,bad⟩ := bindRun run
      contradiction
    apply Walks.bind
    · apply Walks.fromEmpty
      intro s
      recording_pattern
    intro cs
    apply Walks.bind
    · apply Walks.loop
      rintro ⟨f,q⟩ mem acc
      dsimp only
      split
      · split
        · exact Walks.failure _
        have sub := children (shorthand f q) (List.mem_map_of_mem mem)
        cases q <;> apply Walks.bind (sub _) <;> intro _ <;> exact Walks.pure _
      exact Walks.failure _
    intro subs
    apply Walks.fromEmpty
    intro s
    recording_role
    all_goals exact writeStep writes (by assumption)
  exact Walks.failure _

theorem RoleWrites.child {q : _root_.Surface.Pattern} (writes : RoleWrites P k p)
    (sub : ∀ s, Charged s q → Charged s p) : RoleWrites P k q :=
  fun s cost => writes _ (sub s cost)

private theorem recordedPattern (ok : RolePassive P)
    (resolve : ∀ i, i < d → ∀ path w, Walks P k (Check.resolveCtorAt i path w))
    (writes : RoleWrites P k p) :
    Walks P k (Check.patternAt d p t bound) := by
  induction d generalizing p t bound with
  | zero => rw [Check.patternAt.eq_def]; exact Walks.failure _
  | succ d ih =>
    have next := fun {q ty names} (steps : RoleWrites P k q) =>
      ih (p := q) (t := ty) (bound := names) (fun i lt => resolve i (by omega)) steps
    obtain ⟨kind,pos⟩ := p
    cases kind with
    | wild | int | bitVec | bool =>
      rw [Check.patternAt.eq_def]
      dsimp only
      apply Walks.fromEmpty
      intro s
      recording_pattern
    | path path => exact pathRoles ok (resolve d (by omega) _ _) writes
    | named path xs rest =>
      apply namedRoles (resolve d (by omega) _ _) writes
      intro q mem ty
      exact next (writes.child (fun s cost => namedChildCharge mem cost))
    | tuple ps | positional _ ps | or ps =>
      first
      | apply tupleRoles
      | apply positionalRoles (resolve d (by omega) _ _) writes
      | apply alternativeRoles ok
      intro q mem _
      apply next
      apply writes.child
      intro s cost n
      cases n with
      | zero => intro x y run; rw [visit] at run; contradiction
      | succ n =>
        rw [visit.eq_def]
        exact ByRole.Cost.seq (i := 0) (j := 1) ByRole.growsAdd
          (chargeAt mem (fun _ => ByRole.growsVisit) (cost n))

/-- The shared walk consumes only charged role updates. Failed probes
restart their handler at the original state. -/
theorem patternRoles : WalksPatternRoles := by
  intro P k n d p ok resolve write t bound
  apply recordedPattern ok resolve
  intro s cost ty role
  apply write
  rintro ⟨x,y,run,eq⟩
  have paid := cost n x y run
  omega

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
