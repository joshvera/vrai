import Discipline.Faithful

/-!
# Meeting the hypotheses of `accepted_discipline`

`accepted_discipline` assumes facts the front end gives (`OpsPair`, `WellCalled`), that the IR
action has no failing run (`hIR`), and the hypotheses of `Composed.Source.discipline` on a
driver: it simulates the model's handler (`HSim`), its operations return (`Total`), and its run
halts (`SHalts`). This file discharges them from checks the kernel can run, so that an instance
on a concrete model is a list of `decide +kernel` facts (`Discipline.TokenRing`):

* `opsPair_of_pairY`: every handler action with a result yields a pair literal (`pairY`);
* `hIR_of_runAction`: the evaluator lists the action's successors without error;
* the driver `orGiveUp hd`: the model's handler, or a harness failure. It simulates `hd`
  through equality (`hsim_orGiveUp`), it is total (`total_orGiveUp`), and since no program here
  loops (`noLoop_hd`, `sNoLoop_toTm`) every run of an accepted term halts (`shalts_accepted`).

`accepted_discipline_checked` packages them.
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Source (SEval SPrefix SVia SHalts initEnv)

/-! ## No loops -/

/-- A program of the IR's image has no loop. -/
theorem noLoop_of_img : ∀ {α : Type} {x : Act Val Err α}, Img x → x.NoLoop
  | _, .step _, _ => trivial
  | _, .bind _ _, h => ⟨noLoop_of_img h.1, fun a => noLoop_of_img (h.2 a)⟩
  | _, .loop _ _, h => h.elim

theorem noLoop_det {σ ε α : Type} {g : σ → Out σ ε α} : (Act.det g).NoLoop := trivial

/-- The handler action's program on the handle has no loop. -/
theorem noLoop_opProg (K : Den) (o : ActionId) (args : List Val) : (opProg K o args).NoLoop := by
  refine ⟨trivial, fun t => ⟨noLoop_of_img (img_actionD _ _ _ _), fun _ => ⟨trivial, fun y => ?_⟩⟩⟩
  unfold splitOut
  split
  · dsimp only
    split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial
  · exact ⟨trivial, fun _ => trivial⟩

/-- **The model's handler has no loop.** -/
theorem noLoop_hd (K : Den) : ∀ β (c : OpE β), (hd K β c).NoLoop := by
  intro β c
  cases c with
  | call n key args =>
    simp only [hd]
    split
    · trivial
    · split
      · exact noLoop_opProg _ _ _
      · refine ⟨trivial, fun m => ?_⟩
        dsimp only
        split
        · trivial
        · refine ⟨trivial, fun _ => ⟨noLoop_opProg _ _ _, fun _ => ⟨trivial, fun t' => ?_⟩⟩⟩
          dsimp only
          split
          · trivial
          · exact ⟨trivial, fun _ => trivial⟩
  | fill m =>
    refine ⟨trivial, fun t => ?_⟩
    dsimp only
    split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial

/-- The steps of a translated term have no loop. -/
theorem noLoop_adesc (K : Den) (d : ADesc) (ds : List Val) : (d.run K ds).NoLoop := by
  cases d <;> simp only [ADesc.run, liftM] <;> (try split) <;> (try split) <;> trivial

/-- **A translated term has no loop.** -/
theorem sNoLoop_toTm (K : Den) : ∀ t : ITm, Source.SNoLoop (t.toTm K)
  | .ret _ _ => trivial
  | .act _ d _ k => ⟨noLoop_adesc K d, sNoLoop_toTm K k⟩
  | .op _ _ _ _ _ _ k => sNoLoop_toTm K k
  | .ite _ _ e₁ e₂ => ⟨sNoLoop_toTm K e₁, sNoLoop_toTm K e₂⟩
  | .bnd _ _ e₁ e₂ => ⟨sNoLoop_toTm K e₁, sNoLoop_toTm K e₂⟩
  | .fill _ _ _ _ k => sNoLoop_toTm K k

/-! ## A driver -/

/-- A driver from a handler: each operation runs the handler, or the harness gives up (a
failure). Its good runs are the handler's, and every operation returns. -/
def orGiveUp {σ : Type} (h : Handler OpE σ Err) : Handler OpE σ Err := fun β c =>
  Act.bind (Act.pick (.list [true, false])) fun b =>
    if b then h β c else Act.fail (.unsupported "the driver gave up")

theorem run_orGiveUp {σ : Type} {h : Handler OpE σ Err} {β : Type} {c : OpE β} {s : σ}
    {o : Out σ Err β} :
    (orGiveUp h β c).Run s o ↔ (h β c).Run s o ∨ o = .err (.unsupported "the driver gave up") s := by
  unfold orGiveUp
  rw [Act.run_pick_bind]
  constructor
  · rintro ⟨b, hb, hr⟩
    cases b with
    | true => exact Or.inl hr
    | false => exact Or.inr (Act.run_fail.1 hr)
  · rintro (hr | rfl)
    · exact ⟨true, by simp [Dom.Mem], hr⟩
    · exact ⟨false, by simp [Dom.Mem], Act.run_fail.2 rfl⟩

/-- The driver simulates the handler, through equality. -/
theorem hsim_orGiveUp {σ : Type} (h : Handler OpE σ Err) : Prog.HSim Eq (orGiveUp h) h := by
  intro β c s₁ s₂ b s₁' hR hr
  subst hR
  rcases run_orGiveUp.1 hr with hr | he
  · exact ⟨s₁', hr, rfl⟩
  · cases he

/-- Every operation of the driver returns. -/
theorem total_orGiveUp {σ : Type} (h : Handler OpE σ Err) : Prog.Total (orGiveUp h) :=
  fun _ _ s => ⟨_, run_orGiveUp.2 (Or.inr rfl)⟩

/-- The driver has no loop when the handler has none. -/
theorem noLoop_orGiveUp {σ : Type} {h : Handler OpE σ Err} (hn : ∀ β (c : OpE β), (h β c).NoLoop) :
    ∀ β (c : OpE β), (orGiveUp h β c).NoLoop := fun β c =>
  ⟨trivial, fun b => by cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    first | exact hn β c | trivial⟩

/-! ## Operations with a result yield pairs -/

mutual
/-- Every `yield` of the step is a pair literal `(h, r)`, and the step calls no action. -/
def pairY : Step → Bool
  | .yield (.mk (.tuple [_, _]) _) => true
  | .yield _ => false
  | .stop => true
  | .let_ _ _ k => pairY k
  | .oneOf _ _ k => pairY k
  | .any bs => pairYs bs
  | .ite _ t f => pairY t && pairY f
  | .match_ _ arms => pairYa arms
  | .bind .. => false
  | .random .. => false

def pairYs : List Step → Bool
  | [] => true
  | b :: bs => pairY b && pairYs bs

def pairYa : List (Pattern × Step) → Bool
  | [] => true
  | (_, k) :: arms => pairY k && pairYa arms
end

theorem pairYs_mem : ∀ {bs : List Step} {b : Step}, pairYs bs = true → b ∈ bs → pairY b = true
  | b' :: bs, b, h, hm => by
    simp only [pairYs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact pairYs_mem h.2 hm

theorem pairYa_findArm {v : Val} {env env' : SpockIR.Env} {k : Step} :
    ∀ {arms : List (Pattern × Step)}, pairYa arms = true → findArm v env arms = some (env', k) →
      pairY k = true
  | (p, k') :: arms, h, hf => by
    simp only [pairYa, Bool.and_eq_true] at h
    simp only [findArm] at hf
    split at hf
    · cases hf; exact h.1
    · exact pairYa_findArm h.2 hf

/-- A pair literal evaluates to a pair. -/
theorem eval_pair {c : Ctx} {fuel : Nat} {env : SpockIR.Env} {e₁ e₂ : Expr} {ty : TyId} {v : Val}
    (h : (sem c fuel).eval env (.mk (.tuple [e₁, e₂]) ty) = .ok v) : ∃ a b, v = .tuple [a, b] := by
  rw [sem_eval] at h
  simp only [evalF] at h
  obtain ⟨vs, hvs, rfl⟩ : ∃ vs, evalsF (budget - 4 + 2) c fuel env [e₁, e₂] = .ok vs ∧
      v = .tuple vs := by
    revert h
    cases evalsF (budget - 4 + 2) c fuel env [e₁, e₂] with
    | error e => intro h; cases h
    | ok vs => intro h; cases h; exact ⟨_, rfl, rfl⟩
  simp only [evalsF, List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at hvs
  revert hvs
  cases evalF (budget - 4 + 1) c fuel env e₁ <;> cases evalF (budget - 4 + 1) c fuel env e₂ <;>
    intro hvs <;> cases hvs
  exact ⟨_, _, rfl⟩

/-- A step whose yields are pair literals ends in a pair. -/
theorem steps_pair {c : Ctx} {fuel : Nat} {env : SpockIR.Env} {st : Step} {r : M Val}
    (h : Steps (sem c fuel) env st r) : pairY st = true → ∀ y, r = .ok y → ∃ a b, y = .tuple [a, b] := by
  induction h with
  | @yield env e v hv =>
    intro hp y hy
    cases hy
    obtain ⟨kind, ty⟩ := e
    cases kind with
    | tuple es =>
      match es, hp with
      | [_, _], _ => exact eval_pair hv
    | _ => simp [pairY] at hp
  | let_ _ _ ih => intro hp; exact ih (by simpa [pairY] using hp)
  | oneOf _ _ _ ih => intro hp; exact ih (by simpa [pairY] using hp)
  | any hb _ ih => intro hp; exact ih (pairYs_mem (by simpa [pairY] using hp) hb)
  | @ite env cnd t f b r _ _ ih =>
    intro hp
    simp only [pairY, Bool.and_eq_true] at hp
    cases b
    · exact ih hp.2
    · exact ih hp.1
  | match_ _ hf _ ih => intro hp; exact ih (pairYa_findArm (by simpa [pairY] using hp) hf)
  | bind => intro hp; simp [pairY] at hp
  | random => intro hp; simp [pairY] at hp
  | _ => intro _ y hy; cases hy

/-- The check that the handler actions with a result yield pair literals. -/
def opsPairB (L : Layout) : Bool :=
  (List.range L.marks.size).all fun o =>
    !(((L.mark o).map (·.res)).getD false) || match L.prog.actions[o]? with
      | some act => pairY act.body
      | none => false

/-- **`OpsPair` from the check.** -/
theorem opsPair_of_check {L : Layout} {c : Ctx} {fuel : Nat} (hc : c.prog = L.prog)
    (h : opsPairB L = true) : OpsPair (L.den c fuel) := by
  intro o t args y s₀ hr hrun
  have hr' : ((L.mark o).map (·.res)).getD false = true := hr
  have ho : o < L.marks.size := by
    rcases Nat.lt_or_ge o L.marks.size with h1 | h1
    · exact h1
    · simp [Layout.mark, Array.getElem?_eq_none h1] at hr'
  have := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [hr'] at this
  simp only [Bool.not_true, Bool.false_or] at this
  cases hact : L.prog.actions[o]? with
  | none => rw [hact] at this; cases this
  | some act =>
    rw [hact] at this
    have hact' : (L.den c fuel).c.prog.actions[o]? = some act := by
      show c.prog.actions[o]? = _; rw [hc]; exact hact
    obtain ⟨-, hst⟩ := (actionProg_ok hact').1 hrun
    exact steps_pair hst this y rfl

/-! ## No failing run -/

/-- When the evaluator lists the action's successors, no run of the action fails. -/
theorem hIR_of_runAction {c : Ctx} {fuel : Nat} {a : ActionId} {args : List Val}
    (h : (runAction c fuel a args).isOk = true) :
    ∀ e s', ¬ (actionProg c fuel a args).Run default (.err e s') := by
  cases hr : runAction c fuel a args with
  | error e => rw [hr] at h; cases h
  | ok l => exact (runAction_ok hr).2.1

/-! ## The instance -/

variable {L : Layout} {c : Ctx} {fuel : Nat}

/-- **The discipline on an accepted action, from kernel checks.** For an action the checker
accepts, whose handler actions with a result yield pair literals (`opsPairB`), called on a
state whose carrier holds `t₀` and on which the evaluator lists the successors: the driver that
runs the model's handler or gives up, started on `t₀`, goes on from every prefix of its run to an
end, and each good end replays the log from `t₀` and is a successor of the IR action, the
returned handle in the carrier field. -/
theorem accepted_discipline_checked (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false)
    (hok : disciplineB [t.fr] t.ℓ t.term = true) (hpair : opsPairB L = true)
    {self t₀ : Val} {args : List Val} (hs : carrier L.cf self = some t₀)
    (ha : WellCalled L.prog a (args.length + 1))
    (hrun : (runAction c fuel a (self :: args)).isOk = true)
    {log : List (Event OpE)} {w : Unit × Val}
    (hpre : SPrefix (orGiveUp (hd (L.den c fuel))) (fun v => v) (t.term.toTm (L.den c fuel))
      (env0 t (frame0 L a self args) t₀) () log w) :
    ∃ log' o, SVia (orGiveUp (hd (L.den c fuel))) (fun v => v) (t.term.toTm (L.den c fuel))
        (env0 t (frame0 L a self args) t₀) () log w log' o ∧
      ∀ d t', o = .ok (d, t') () → Prog.Replay (orGiveUp (hd (L.den c fuel))) (log ++ log') t₀ t' ∧
        (actionProg c fuel a (self :: args)).Run default (.ok () (plug L.cf d t')) := by
  obtain ⟨_, _, hfr, hl, _, _⟩ := translate_spec ht hi
  have hnot : t.ℓ ∉ [t.fr] := by rw [hfr, hl]; decide
  have hwt := disciplineB_sound (L.den c fuel) hok
  have hhalt : SHalts (orGiveUp (hd (L.den c fuel))) (fun v => v) (t.term.toTm (L.den c fuel))
      (env0 t (frame0 L a self args) t₀) () :=
    Source.shalts_of_noLoop (fun v => v) (noLoop_orGiveUp (noLoop_hd _)) hwt.1
      (sNoLoop_toTm _ _) () (Source.rel_initEnv (fun _ => frame0 L a self args) t₀ hnot)
  obtain ⟨log', o, hv, hgood⟩ := accepted_discipline hc ht hi hok (opsPair_of_check hc hpair) hs ha
    (hIR_of_runAction hrun) (hsim_orGiveUp _) (total_orGiveUp _) (fun v => v) rfl hhalt hpre
  refine ⟨log', o, hv, fun d t' ho => ?_⟩
  obtain ⟨hrep, t₂', hrun', rfl⟩ := hgood d t' ho
  exact ⟨hrep, hrun'⟩

end Discipline
