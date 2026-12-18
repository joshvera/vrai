import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocals

/-! F0019, #440. Locals introduced by testing patterns on an
action prefix, paired with the actual post-pattern checker state. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyHistory (bindRun)
open BodyBindings (visible)
open BodyStmt.Guard

variable {a c next : Cx} {b u z : St} {d n : Nat} {Φ : FnTyEnv}
  {t : Check.Ty} {p : Pattern} {s : Span} {pat : Check.IPat}
  {τ : Ty} {v : Open Φ τ} {r : PRes Φ}

def GuardLocals (b z : St) (c next : Cx) : Prop :=
  ∀ name, visible z name = none →
    visible b name = none ∧ next.locals.lookup name = c.locals.lookup name

theorem GuardLocals.trans {mid : Cx}
    (first : GuardLocals b u c mid) (later : GuardLocals u z mid next) :
    GuardLocals b z c next := by
  intro name absent
  obtain ⟨old,second⟩ := later name absent
  obtain ⟨prior,same⟩ := first name old
  exact ⟨prior,second.trans same⟩

private theorem barePayload {pts i tmp}
    (ok : payload n c tmp pts i [] [] τ v = .ok r) :
    r.cx.locals = c.locals := by
  cases n with
  | zero => rw [payload] at ok; contradiction
  | succ n =>
    rw [payload] at ok
    cases n <;> simp only [List.mapM_nil,List.map_nil,Bind.bind,Except.bind,pure,Except.pure,
      subPats] at ok
    · contradiction
    cases ok
    rfl

theorem guardPathLocals {path : _root_.Surface.Path}
    (checked : (Check.patternAt (d+1) (.mk (.path path) s) t none).run b = .ok (pat,z))
    (sites : Lookups a (d+1) b (.mk (.path path) s) t)
    (same : c.st = a.st) (unit : c.unit = a.unit)
    (layout : Front.lay a.st Front.layDepth t = some τ)
    (matched : matchPat .testing (n+1) c (.mk (.path path) s) t τ v = .ok r) :
    GuardLocals b z c r.cx := by
  rw [Lookups] at sites
  rw [Check.patternAt.eq_def] at checked
  obtain ⟨_,_,read,flow⟩ := bindRun checked
  dsimp only at flow
  rw [probeThen] at flow
  obtain ⟨opt,m,probe,rest⟩ := bindRun flow
  have resolved : (bare d path t).run b = .ok (opt,m) := by
    rw [bare,StateT.run_bind,read]
    exact probe
  cases opt with
  | none =>
    obtain ⟨_,_,get,rest⟩ := bindRun rest
    cases get
    split at rest
    · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    rename_i short
    have one : path.segments.length ≤ 1 := by
      apply Nat.le_of_not_lt
      intro high
      simp [show path.segments.length > 1 from high] at short
    obtain ⟨lex,miss⟩ := sites.1 one resolved
    cases rest
    rw [BodyStmt.guardName ((sameCtor same unit).trans miss) one] at matched
    cases matched
    intro name absent
    change visible (BodyBindings.push m ⟨.source (Check.pathText path),t,.none⟩) name = none at absent
    rw [BodyBindings.visiblePush] at absent
    split at absent
    · contradiction
    rename_i ne
    unfold visible at absent
    rw [lex.locals] at absent
    refine ⟨absent,?_⟩
    change name ≠ Check.pathText path at ne
    simp only [Cx.bind,Cx.bindVar,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
  | some pair =>
    obtain ⟨vt,i⟩ := pair
    obtain ⟨_,_,table,after⟩ := bindRun rest
    split at after
    · obtain ⟨_,_,_,bad⟩ := bindRun after; contradiction
    rename_i good
    have eq : vt = t := Classical.byContradiction fun diff =>
      good (Bool.or_eq_true_iff.mpr (.inr (bne_iff_ne.mpr diff)))
    subst vt
    obtain ⟨lex,look⟩ := sites.2 resolved table
    split at after
    · rename_i nil
      cases after
      obtain ⟨_,_,ctor,_⟩ := look.2 τ layout
      have hit := (sameCtor same unit).trans ctor
      rw [List.isEmpty_iff.mp nil] at hit
      rw [matchPat.eq_def] at matched
      simp only [hit,Bind.bind,Except.bind] at matched
      intro name absent
      unfold visible at absent
      rw [lex.locals] at absent
      exact ⟨absent,by rw [barePayload matched]⟩
    contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
