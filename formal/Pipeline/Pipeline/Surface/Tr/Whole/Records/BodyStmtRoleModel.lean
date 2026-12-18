import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleEntry

/-! F0019, #440. Resolve model settings at the checker depth. A path
only records a name, but a generic reference can visit range endpoints
both in its arguments and in newly registered method signatures. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {k : Focus} {e : SExpr}

theorem SiteWalk.qualify (p) : SiteWalk c sp k (Check.qualify p) :=
  atSite (Walks.fromEmpty fun _ => Prefix.qualify p)

theorem SiteWalk.plainCallable {p : _root_.Surface.Path} {what}
    (path : e.k = .path p) : SiteWalk c sp k (Check.callable e what) := by
  unfold Check.callable
  rw [path]
  dsimp only
  apply SiteWalk.bind (SiteWalk.qualify _)
  intro _
  apply SiteWalk.bind (SiteWalk.note _ _)
  intro _
  apply SiteWalk.read
  intro _ _
  split
  · exact SiteWalk.ret _
  · exact atSite (Walks.failure _)

namespace LocalChecks

theorem callable (checks : LocalChecks c sp k) (good : Good (localSite c sp k.mode) e) (what) :
    SiteWalk c sp k (Check.callable e what) := by
  have bounds := Alias.supportedBounds (k := k) (d := checkDepth+3) checks.tables (by omega)
  unfold Check.callable
  dsimp only
  split
  · rename_i p ts m eq
    have form := good.ofExpr
    rw [eq] at form
    have src : Good k ts := fun _ _ => .source fun live => (checks.off live).elim
    apply SiteWalk.bind (SiteWalk.qualify p)
    intro base
    apply SiteWalk.read
    intro _ _
    split
    · apply SiteWalk.bind (bounds.instantiate (d := checkDepth) checks.tables
        (by omega) (by omega) src form.takeExprKind_genericPath.2)
      intro ty
      split
      · apply SiteWalk.bind (bounds.ensure (d := checkDepth) checks.tables (by omega) (by omega))
        intro _
        apply SiteWalk.bind (atSite (Walks.fromEmpty fun _ => Prefix.defOf _))
        intro _
        apply SiteWalk.bind (SiteWalk.note _ _)
        intro _
        apply SiteWalk.read
        intro _ _
        split
        · exact SiteWalk.ret _
        · exact atSite (Walks.failure _)
      · rw [eq]; exact atSite (Walks.failure _)
    · rw [eq]; exact atSite (Walks.failure _)
  · split
    · rename_i p path
      have plain := SiteWalk.plainCallable (k := k) (c := c) (sp := sp) (what := what) path
      unfold Check.callable at plain
      rw [path] at plain
      exact plain
    · exact atSite (Walks.failure _)

theorem behavior {settings : Slots.Entries} (checks : LocalChecks c sp k)
    (good : Good (localSite c sp k.mode) settings) (owner name) :
    SiteWalk c sp k (Check.behavior settings owner name) := by
  unfold Check.behavior
  split
  · rename_i init first
    apply SiteWalk.bind (checks.callable (Good.lookup good _ first) _)
    intro v
    split
    · split
      · rename_i next second
        split
        · apply SiteWalk.bind (checks.callable (Good.lookup good next second) _)
          intro w
          split
          · split
            · intro s x t run; contradiction
            · exact SiteWalk.ret _
          · exact atSite (Walks.failure _)
        · intro s x t run; contradiction
      · split <;> intro s x t run <;> contradiction
    · exact atSite (Walks.failure _)
  · exact atSite (Walks.failure _)

end LocalChecks

theorem SiteWalk.actionsOf (e key init next state) :
    SiteWalk c sp k (Check.actionsOf e key init next state) := by
  unfold Check.actionsOf
  apply SiteWalk.bind
  · unfold Check.reached
    apply SiteWalk.read
    intro _ _
    exact SiteWalk.ret _
  intro reached
  apply SiteWalk.bind
  · apply SiteWalk.loop
    intro v _ ids
    split
    · rename_i p path
      apply SiteWalk.bind (SiteWalk.plainCallable path)
      rintro ⟨name,call⟩
      repeat' first | (intro s x t run; contradiction) | exact SiteWalk.ret _ | split
    · exact atSite (Walks.failure _)
  intro _; exact SiteWalk.ret _
theorem SiteWalk.withBody {α} {f : M α} {inner : Check.Body} (walk : SiteWalk c sp k f) :
    SiteWalk c sp k (Check.withBody inner f) := by
  intro b x z run
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,work,last⟩ := bindResult run
  cases last
  have inside := walk (BodyHistory.Pass.uncatch work (fun _ => ⟨_,rfl⟩))
  exact (Alias.replaceBody inner).trans (inside.trans (Alias.replaceBody b.body))

private theorem captures (body) : SiteWalk c sp k (Check.captures body) := by
  apply atSite
  apply Walks.query
  intro b
  unfold Check.captures
  lexical_effect

namespace LocalChecks
variable {ps : List _root_.Surface.Param}

theorem liftFn (checks : LocalChecks c sp k)
    (params : Good (localSite c sp k.mode) ps)
    (body : Good (localSite c sp k.mode) e) (state ret what) :
    SiteWalk c sp k (Check.liftFn ps e state ret what) := by
  unfold Check.liftFn
  split
  · intro _ _ _ run; contradiction
  apply SiteWalk.bind (captures _)
  intro caps
  apply SiteWalk.bind
  · apply SiteWalk.loop
    rintro ⟨_,t,_⟩ mem inner
    apply SiteWalk.bind (checks.ty (d := checkDepth) (by omega) (params _ mem).takeParam_mk)
    intro _
    apply SiteWalk.bind (atSite (Walks.expectTy _ _ _))
    intro _; exact SiteWalk.ret _
  intro _
  apply SiteWalk.bind
  · apply SiteWalk.loop
    rintro ⟨_,_⟩ _ _
    exact SiteWalk.ret _
  intro _
  apply SiteWalk.withBody
  apply SiteWalk.bind (checks.value (d := checkDepth) (by omega) body ret)
  intro _; exact SiteWalk.ret _

theorem liftAction (checks : LocalChecks c sp k)
    (params : Good (localSite c sp k.mode) ps)
    (body : Good (localSite c sp k.mode) e) (state) :
    SiteWalk c sp k (Check.liftAction ps e state) := by
  unfold Check.liftAction
  split
  · apply SiteWalk.bind (captures _)
    intro caps
    apply SiteWalk.bind (checks.ty (d := checkDepth) (by omega) (params _ (.head _)).takeParam_mk)
    intro _
    apply SiteWalk.bind (atSite (Walks.expectTy _ _ _))
    intro _
    apply SiteWalk.bind
    · apply SiteWalk.loop
      rintro ⟨_,_⟩ _ _
      exact SiteWalk.ret _
    intro _
    exact SiteWalk.withBody (checks.actionBranch body state)
  · intro _ _ _ run; contradiction

end LocalChecks

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed

