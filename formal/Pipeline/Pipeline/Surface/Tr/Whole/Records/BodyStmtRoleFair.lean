import Pipeline.Surface.Tr.Whole.Records.BodyRecordAbsence
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleModel

/-! F0019, #440. Follow model fairness references into their declaring
units. The two fairness primitives collect optional closure arguments
before checking them, in action then changes order. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {k : Focus}

/-- A read-only selection loop passes only supported results to its continuation. -/
theorem SiteWalk.collect {α β γ : Type} {xs : List α} {init : β}
    {step : α → β → M (ForInStep β)} {next : β → M γ}
    (P : β → Prop) (start : P init)
    (one : ∀ x ∈ xs, ∀ a, P a → ∀ b y z, (step x a).run b = .ok (y,z) →
      z = b ∧ match y with | .yield v | .done v => P v)
    (rest : ∀ v, P v → SiteWalk c sp k (next v)) :
    SiteWalk c sp k (forIn xs init step >>= next) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil,pure_bind]; exact rest _ start
  | cons x xs ih =>
    rw [List.forIn_cons,bind_assoc]
    intro b y z run
    obtain ⟨v,m,first,tail⟩ := bindRun run
    obtain ⟨rfl,good⟩ := one x (.head _) init start b v m first
    cases v with
    | done v => exact rest v good tail
    | yield v => exact ih good (fun i mem => one i (.tail _ mem)) tail

namespace Model

/-- A formula read needs its own source proof. Pattern support for
callable signatures does not extend to the bodies in the registry. -/
structure Registry (c : Cx) (sp : Span) (s : St) : Prop where
  log : BodyRecords.FormulaLog s s
  bodies : ∀ name f b j, s.callables.get? name = some (.formula f b j) →
    Good ((site c sp).home j) f.body

variable {s t : St} {α β : Type} {f : M α} {g : α → M β} {j : Nat}

theorem Registry.advance (h : Registry c sp s) (eff : Pass.Progress true s t)
    (nd : t.callableOrder.Nodup) : Registry c sp t := by
  have next := h.log.progress eff nd
  exact ⟨⟨next.ledger,next.signatures,fun _ _ _ _ => id⟩,
    fun key item fair u hit => h.bodies key item fair u (next.previous key item fair u hit)⟩

structure Walk (c : Cx) (sp : Span) (j : Nat) (f : M α) : Prop where
  effect : Pass.Safe f
  steps : ∀ ⦃s x t⦄, f.run s = .ok (x,t) → t.callableOrder.Nodup →
    Registry c sp s → Carries (policy c sp) (Ready c (modelFocus c j)) s t

namespace Walk

theorem lift (eff : Pass.Safe f) (siteWalk : SiteWalk c sp (modelFocus c j) f) :
    Walk c sp j f := ⟨eff,fun _ _ _ run _ _ => siteWalk run⟩

theorem bind (first : Walk c sp j f) (rest : ∀ a, Walk c sp j (g a)) :
    Walk c sp j (f >>= g) := by
  refine ⟨fun bit r => Pass.seq (first.effect bit r) (fun a => (rest a).effect bit r),?_⟩
  intro b x z run nd reg
  obtain ⟨a,m,left,right⟩ := bindRun run
  have mid := ((rest a).effect.run (b := true) right).order.sublist.nodup nd
  exact (first.steps left mid reg).trans
    ((rest a).steps right nd (reg.advance (first.effect.progress left) mid))

theorem read {next : St → M α} (eff : Pass.Safe (get >>= next))
    (rest : ∀ b, Registry c sp b → Walk c sp j (next b)) :
    Walk c sp j (get >>= next) := by
  refine ⟨eff,?_⟩
  intro b x z run nd reg
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  exact (rest b reg).steps run nd reg

theorem ret (x : α) : Walk c sp j (pure x) :=
  lift (fun _ _ => Pass.ret) (SiteWalk.ret _)

theorem fail {diag : Check.Diag} : Walk c sp j (throw diag : M α) :=
  lift (fun _ _ => Pass.failure) (atSite (Walks.failure _))

theorem loop {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (each : ∀ x ∈ xs, ∀ a, Walk c sp j (step x a)) :
    Walk c sp j (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x (.head _) init)
    intro out
    cases out with
    | done => exact ret _
    | yield => exact ih (fun a mem => each a (.tail _ mem))

theorem inUnit {u : Nat} (inner : Walk c sp u f) :
    Walk c sp j (Check.inUnit u f) := by
  refine ⟨fun bit r => Pass.underUnit (inner.effect bit _),?_⟩
  intro b x z run nd reg
  obtain ⟨a,call,rfl⟩ := Pass.inUnitEffect run
  have home : Registry c sp {b with cur := u} :=
    ⟨⟨reg.log.ledger,reg.log.signatures,reg.log.previous⟩,reg.bodies⟩
  exact SiteWalk.unitStep (k := modelFocus c j) (u := u) (inner.steps call nd home)

theorem qualify (p) : Walk c sp j (Check.qualify p) :=
  lift (Pass.Safe.qualify _) (SiteWalk.qualify _)

theorem note (p r) : Walk c sp j (Check.noteRes p r) :=
  lift (Pass.Safe.noteRes _ _) (SiteWalk.note _ _)

end Walk

open BodyHistory.Pass in
private theorem effects (n : Nat) : Pass.Formula n := by
  induction n with
  | zero => constructor <;> intros <;> first
      | (rw [Check.fairnessInAt.eq_def]; exact fun _ _ => Pass.failure)
      | (rw [Check.temporalAt.eq_def]; exact fun _ _ => Pass.failure)
      | (rw [Check.fairAt.eq_def]; exact fun _ _ => Pass.failure)
  | succ n ih =>
    constructor
    · intros; rw [Check.fairnessInAt.eq_def]; dsimp only; checker_effect
    · intros; rw [Check.temporalAt.eq_def]; dsimp only; checker_effect
    · intros; rw [Check.fairAt.eq_def]; dsimp only; checker_effect

open BodyHistory.Pass in
theorem fairness (tables : Tables (site c sp) c.st) (n : Nat) (state : Check.Ty)
    (j e depth) (src : Good ((site c sp).home j) e) :
    Walk c sp j (Check.fairnessInAt n e state depth) := by
  induction n generalizing j e depth with
  | zero => rw [Check.fairnessInAt.eq_def]; exact Walk.fail
  | succ n ih =>
    have eff := effects n
    have checks := modelChecks tables j
    rw [Check.fairnessInAt.eq_def]
    dsimp only
    split
    · apply Walk.lift (by checker_effect); intro _ _ _ run; contradiction
    have form := src.ofExpr
    split
    · rename_i items eq
      rw [eq] at form
      apply Walk.bind
      · apply Walk.loop
        intro x mem _
        apply Walk.bind (ih j x depth (form.takeExprKind_seq _ mem))
        intro _; exact Walk.ret _
      intro _; exact Walk.ret _
    · rename_i bs stmts tail pos eq
      rw [eq] at form
      obtain ⟨binders,body⟩ := form.takeExprKind_quant
      split
      · apply Walk.bind (Walk.lift (Pass.Safe.names _ _) (checks.names binders _))
        intro _; exact ih j tail depth body.unwrapBlock.2
      · apply Walk.lift (by checker_effect); intro _ _ _ run; contradiction
    · apply Walk.bind (Walk.qualify _)
      intro key
      apply Walk.bind (Walk.note _ _)
      intro _
      apply Walk.read (by checker_effect)
      intro s live
      split
      · rename_i item u hit
        exact Walk.inUnit (ih u _ _ (Good.blockTail (live.bodies _ _ _ _ hit)))
      · exact Walk.fail
    · rename_i p pos args eq
      rw [eq] at form
      have inputs := form.takeExprKind_call.2
      split
      case h_3 =>
        apply Walk.read (by checker_effect)
        intro s live
        apply Walk.bind (Walk.qualify _)
        intro key
        split
        · rename_i item u hit
          split
          · exact Walk.inUnit (ih u _ _ (Good.blockTail (live.bodies _ _ _ _ hit)))
          · exact Walk.fail
        · exact Walk.fail
      all_goals
        apply Walk.lift (by checker_effect)
        apply SiteWalk.collect
          (fun pair => Good ((site c sp).home j) pair.1 ∧ Good ((site c sp).home j) pair.2)
          ⟨Good.none,Good.none⟩
        · rintro ⟨name,value⟩ mem ⟨first,second⟩ ⟨one,two⟩ b y t hit
          have val := (inputs _ mem).takeArg_mk
          dsimp only at hit
          repeat' first | split at hit | contradiction | (cases hit; exact ⟨rfl,Good.some val,two⟩)
                        | (cases hit; exact ⟨rfl,one,Good.some val⟩)
        rintro ⟨act,view⟩ ⟨action,changes⟩
        dsimp only at action changes ⊢
        split
        · have valid := action.unsome.ofExpr
          split
          case' h_1 =>
            apply SiteWalk.bind (SiteWalk.qualify _)
            intro key
            apply SiteWalk.bind (SiteWalk.note _ _)
            intro _
            apply SiteWalk.read
            intro s _
            split
            case' h_1 =>
              split
              case isFalse => intro _ _ _ run; contradiction
            case h_2 => intro _ _ _ run; contradiction
          case' h_2 ps body shape =>
            rw [shape] at valid
            obtain ⟨params,source⟩ := valid.takeExprKind_closure
            apply SiteWalk.bind (checks.liftAction params source state)
            intro _
          case h_3 => intro _ _ _ run; contradiction
          all_goals
            split
            · split
              · rename_i ps body shape
                have valid := changes.unsome.ofExpr
                rw [shape] at valid
                obtain ⟨params,source⟩ := valid.takeExprKind_closure
                split
                · intro _ _ _ run; contradiction
                · exact SiteWalk.withBody (checks.liftFn params source state none _)
              · exact atSite (Walks.failure _)
            · exact SiteWalk.ret _
        · exact atSite (Walks.failure _)
    all_goals exact Walk.fail

theorem fair (tables : Tables (site c sp) c.st) (n : Nat) (state : Check.Ty)
    (j e depth) (src : Good ((site c sp).home j) e) :
    Walk c sp j (Check.fairAt n e state depth) := by
  rw [Check.fairAt.eq_def]
  cases n with
  | zero => exact Walk.fail
  | succ n =>
    apply Walk.bind (fairness tables n state j e depth src)
    intro _; exact Walk.ret _

end Model

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed

