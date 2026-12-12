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

`accepted_discipline_driver` packages them for any driver with `HSim`, `Total` and no loop, and
`accepted_discipline_checked` is its instance at `orGiveUp hd`. `WellCalled` is a check too
(`wellCalledB`). A driver with its own state is in `Discipline.Driver`.

The conclusion of `accepted_discipline` is about the driver runs there are; a driver that may
give up has failing runs only, for all that theorem says. `accepted_good_run` is the other
half: every successor the evaluator lists is the end of a good run of the driver, which
replays its log. And `ReachIn` with `layer` moves the instance from one state to every state
the model reaches within a number of steps (`mem_layer`), and, where the layers are closed
(`closedB`, an equality of values the kernel checks with `valEq`), to every state the model
reaches (`reach_upTo`).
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

/-- An operation on the handle's part at a path has no loop. -/
theorem noLoop_opAt (K : Den) (o : ActionId) (p : List PathV) (args : List Val) :
    (opAt K o p args).NoLoop := by
  refine ⟨trivial, fun m => ?_⟩
  dsimp only
  split
  · trivial
  · refine ⟨trivial, fun _ => ⟨noLoop_opProg _ _ _, fun _ => ⟨trivial, fun t' => ?_⟩⟩⟩
    dsimp only
    split
    · trivial
    · exact ⟨trivial, fun _ => trivial⟩

/-- **The model's handler has no loop.** -/
theorem noLoop_hd (K : Den) : ∀ β (c : OpE β), (hd K β c).NoLoop := by
  intro β c
  cases c with
  | call n path args =>
    simp only [hd]
    split
    · trivial
    · split
      · exact noLoop_opProg _ _ _
      · exact noLoop_opAt _ _ _ _
  | fill pre m =>
    simp only [hd]
    split
    · split
      · exact ⟨trivial, fun t => ⟨trivial, fun _ => trivial⟩⟩
      · refine ⟨trivial, fun m => ?_⟩
        dsimp only
        split
        · trivial
        · split
          · trivial
          · exact ⟨trivial, fun _ => trivial⟩
    · trivial
  | read n p args =>
    simp only [hd]
    refine ⟨trivial, fun m => ?_⟩
    dsimp only
    split <;> trivial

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
  | .fill _ _ _ _ _ k => sNoLoop_toTm K k
  | .rd _ _ _ _ _ k => sNoLoop_toTm K k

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

/-! ## Called with its number of parameters -/

/-- The check of `WellCalled`. -/
def wellCalledB (p : Program) (a : ActionId) (n : Nat) : Bool :=
  match p.actions[a]? with
  | some act => act.params == n && decide (act.params ≤ act.locals.length)
  | none => false

/-- **`WellCalled` from the check.** -/
theorem wellCalled_of_check {p : Program} {a : ActionId} {n : Nat}
    (h : wellCalledB p a n = true) : WellCalled p a n := by
  unfold wellCalledB at h
  cases hact : p.actions[a]? with
  | none => rw [hact] at h; cases h
  | some act =>
    rw [hact] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨act, hact, h.1, h.2⟩

/-! ## Runs of a driver with more runs -/

/-- A term's runs under a handler are its runs under any handler that has the first one's
runs. -/
theorem seval_mono {E : Type → Type} {ρ ε D τ : Type} {h h' : Handler E τ ε}
    (hm : ∀ β (c : E β) t o, (h β c).Run t o → (h' β c).Run t o) {ob : τ → D}
    {e : Source.Tm E ρ ε D} {env : Source.Env D τ} {s : ρ} {tr : List (Event E)}
    {o : Out ρ ε (D × τ)} (hs : SEval h ob e env s tr o) : SEval h' ob e env s tr o := by
  induction hs with
  | ret hh => exact .ret hh
  | actOk ha _ ih => exact .actOk ha ih
  | actErr ha => exact .actErr ha
  | opOk hh hc _ ih => exact .opOk hh (hm _ _ _ _ hc) ih
  | opErr hh hc => exact .opErr hh (hm _ _ _ _ hc)
  | cp _ ih => exact .cp ih
  | iteT hp _ ih => exact .iteT hp ih
  | iteF hp _ ih => exact .iteF hp ih
  | bndOk _ _ ih₁ ih₂ => exact .bndOk ih₁ ih₂
  | bndErr _ ih => exact .bndErr ih
  | iterAgain _ hdec _ ih₁ ih₂ => exact .iterAgain ih₁ hdec ih₂
  | iterDone _ hdec ih => exact .iterDone ih hdec
  | iterErr _ ih => exact .iterErr ih
  | forge _ ih => exact .forge ih

/-- The handle in the carrier field of a state made by `plug`. -/
theorem carrier_plug {cf : Nat} {d t x : Val} (h : carrier cf (plug cf d t) = some x) :
    x = t := by
  cases d with
  | struct T fs =>
    have h' : (fs.set cf t)[cf]? = some x := h
    by_cases hlt : cf < fs.length
    · simpa [hlt] using h'.symm
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hlt)] at h'; cases h'
  | _ => cases h

/-! ## The states of the model within a number of steps -/

/-- The model reaches `s` in `k` steps of `next` from a state of `init`, by runs of the IR
actions. -/
inductive ReachIn (c : Ctx) (fuel : Nat) : Nat → Val → Prop
  | init {s : Val} : (actionProg c fuel c.prog.model.init []).Run default (.ok () s) →
      ReachIn c fuel 0 s
  | step {k : Nat} {s s' : Val} : ReachIn c fuel k s →
      (actionProg c fuel c.prog.model.next [s]).Run default (.ok () s') → ReachIn c fuel (k + 1) s'

/-- The successors the evaluator lists, none on an error. -/
def succs (c : Ctx) (fuel : Nat) (a : ActionId) (args : List Val) : List Val :=
  match runAction c fuel a args with
  | .ok l => l
  | .error _ => []

/-- The states the evaluator lists at `k` steps of `next` from `init`, with repeats. -/
def layer (c : Ctx) (fuel : Nat) : Nat → List Val
  | 0 => succs c fuel c.prog.model.init []
  | k + 1 => (layer c fuel k).flatMap fun s => succs c fuel c.prog.model.next [s]

theorem mem_succs {c : Ctx} {fuel : Nat} {a : ActionId} {args : List Val} {s : Val}
    (h : (runAction c fuel a args).isOk = true)
    (hr : (actionProg c fuel a args).Run default (.ok () s)) : s ∈ succs c fuel a args := by
  unfold succs
  cases hl : runAction c fuel a args with
  | error e => rw [hl] at h; cases h
  | ok l => exact ((runAction_ok hl).2.2 s).2 hr

/-- The check that the evaluator lists `init` and every `next` below step `k` without error. -/
def layersOkB (c : Ctx) (fuel : Nat) (k : Nat) : Bool :=
  (runAction c fuel c.prog.model.init []).isOk &&
    (List.range k).all fun j =>
      (layer c fuel j).all fun s => (runAction c fuel c.prog.model.next [s]).isOk

/-- **The layers hold every state the model reaches**, where the evaluator lists them without
error. -/
theorem mem_layer {c : Ctx} {fuel : Nat} {K : Nat} (hok : layersOkB c fuel K = true) :
    ∀ {k : Nat} {s : Val}, ReachIn c fuel k s → k ≤ K → s ∈ layer c fuel k := by
  simp only [layersOkB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  intro k s hr
  induction hr with
  | init h => intro _; exact mem_succs hok.1 h
  | @step k s s' _ h ih =>
    intro hk
    have hs := ih (by omega)
    exact List.mem_flatMap.2 ⟨s, hs, mem_succs (hok.2 k (by omega) s hs) h⟩

/-! ## Equality of values, as a check -/

mutual
/-- Whether two values are the same term. `Val.cmp` is coarser: it ignores type ids. -/
def valEq : Val → Val → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .atom t i, .atom u j => t == u && i == j
  | .struct t xs, .struct u ys => t == u && valEqL xs ys
  | .ctor t i xs, .ctor u j ys => t == u && i == j && valEqL xs ys
  | .tuple xs, .tuple ys => valEqL xs ys
  | .set xs, .set ys => valEqL xs ys
  | .seq xs, .seq ys => valEqL xs ys
  | .map xs, .map ys => valEqP xs ys
  | _, _ => false

def valEqL : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => valEq a b && valEqL as bs
  | _, _ => false

def valEqP : List (Val × Val) → List (Val × Val) → Bool
  | [], [] => true
  | (a, x) :: as, (b, y) :: bs => valEq a b && valEq x y && valEqP as bs
  | _, _ => false
end

mutual
theorem valEq_sound : ∀ {a b : Val}, valEq a b = true → a = b
  | .bool a, .bool b, h => by simp only [valEq, beq_iff_eq] at h; rw [h]
  | .int a, .int b, h => by simp only [valEq, beq_iff_eq] at h; rw [h]
  | .atom t i, .atom u j, h => by
    simp only [valEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .struct t xs, .struct u ys, h => by
    simp only [valEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, valEqL_sound h.2]
  | .ctor t i xs, .ctor u j ys, h => by
    simp only [valEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, valEqL_sound h.2]
  | .tuple xs, .tuple ys, h => by simp only [valEq] at h; rw [valEqL_sound h]
  | .set xs, .set ys, h => by simp only [valEq] at h; rw [valEqL_sound h]
  | .seq xs, .seq ys, h => by simp only [valEq] at h; rw [valEqL_sound h]
  | .map xs, .map ys, h => by simp only [valEq] at h; rw [valEqP_sound h]

theorem valEqL_sound : ∀ {as bs : List Val}, valEqL as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [valEqL, Bool.and_eq_true] at h; rw [valEq_sound h.1, valEqL_sound h.2]

theorem valEqP_sound : ∀ {as bs : List (Val × Val)}, valEqP as bs = true → as = bs
  | [], [], _ => rfl
  | (a, x) :: as, (b, y) :: bs, h => by
    simp only [valEqP, Bool.and_eq_true] at h
    rw [valEq_sound h.1.1, valEq_sound h.1.2, valEqP_sound h.2]
end

/-! ## Every state the model reaches -/

/-- The states the evaluator lists within `K` steps. -/
def upTo (c : Ctx) (fuel : Nat) (K : Nat) : List Val :=
  (List.range (K + 1)).flatMap (layer c fuel)

/-- The check that the layers are closed at `K`: every state at step `K + 1` is, as a term, a
state within `K` steps. -/
def closedB (c : Ctx) (fuel : Nat) (K : Nat) : Bool :=
  (layer c fuel (K + 1)).all fun s => (upTo c fuel K).any (valEq s)

/-- **Every state the model reaches, in any number of steps, is listed within `K` steps**, where
the layers are closed at `K` and the evaluator lists them without error. -/
theorem reach_upTo {c : Ctx} {fuel : Nat} {K : Nat} (hok : layersOkB c fuel (K + 1) = true)
    (hcl : closedB c fuel K = true) : ∀ {k : Nat} {s : Val}, ReachIn c fuel k s →
      s ∈ upTo c fuel K := by
  simp only [layersOkB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  simp only [closedB, List.all_eq_true, List.any_eq_true] at hcl
  intro k s hr
  induction hr with
  | init h => exact List.mem_flatMap.2 ⟨0, List.mem_range.2 (Nat.succ_pos _), mem_succs hok.1 h⟩
  | @step k s s' _ h ih =>
    obtain ⟨j, hj, hs⟩ := List.mem_flatMap.1 ih
    have hj' : j < K + 1 := List.mem_range.1 hj
    have hs' : s' ∈ layer c fuel (j + 1) :=
      List.mem_flatMap.2 ⟨s, hs, mem_succs (hok.2 j hj' s hs) h⟩
    rcases Nat.lt_or_ge (j + 1) (K + 1) with hlt | hge
    · exact List.mem_flatMap.2 ⟨j + 1, List.mem_range.2 hlt, hs'⟩
    · have hjK : j = K := by omega
      subst hjK
      obtain ⟨t, ht, he⟩ := hcl s' hs'
      exact valEq_sound he ▸ ht

/-! ## The instance -/

variable {L : Layout} {c : Ctx} {fuel : Nat}

/-- **The discipline, for a driver with its own state, from checks.** As
`accepted_discipline_checked`, for any driver `h₁` that simulates the model's handler through
`R`, is total and has no loop: from every prefix of a driver run the run goes on to an end, and
a good end replays its log under the driver and is a successor of the IR action, the carrier a
model handle `R` relates to the driver's. -/
theorem accepted_discipline_driver (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false)
    (hok : disciplineB [t.fr] t.ℓ t.term = true) (hpair : opsPairB L = true)
    {self t₀ : Val} {args : List Val} (hs : carrierL L.cf self = some t₀)
    (ha : wellCalledB L.prog a (args.length + 1) = true)
    (hrun : (runAction c fuel a (self :: args)).isOk = true)
    {τ₁ : Type} {R : τ₁ → Val → Prop} {h₁ : Handler OpE τ₁ Err}
    (hh : Prog.HSim R h₁ (hd (L.den c fuel))) (htot : Prog.Total h₁)
    (hnl : ∀ β (cmd : OpE β), (h₁ β cmd).NoLoop) (ob₁ : τ₁ → Val) {t₁ : τ₁} (hR : R t₁ t₀)
    {log : List (Event OpE)} {w : Unit × τ₁}
    (hpre : SPrefix h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ()
      log w) :
    ∃ log' o, SVia h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ()
        log w log' o ∧
      ∀ d t₁', o = .ok (d, t₁') () → Prog.Replay h₁ (log ++ log') t₁ t₁' ∧
        ∃ t₂', (actionProg c fuel a (self :: args)).Run default (.ok () (plugL L.cf d t₂')) ∧
          R t₁' t₂' := by
  obtain ⟨_, _, hfr, hl, _, _⟩ := translate_spec ht hi
  have hnot : t.ℓ ∉ [t.fr] := by rw [hfr, hl]; decide
  have hwt := disciplineB_sound (L.den c fuel) hok
  have hhalt : SHalts h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) () :=
    Source.shalts_of_noLoop ob₁ hnl hwt.1 (sNoLoop_toTm _ _) ()
      (Source.rel_initEnv (fun _ => frame0 L a self args) t₁ hnot)
  exact accepted_discipline hc ht hi hok (opsPair_of_check hc hpair) hs (wellCalled_of_check ha)
    (hIR_of_runAction hrun) hh htot ob₁ hR hhalt hpre

/-- **The discipline on an accepted action, from kernel checks.** For an action the checker
accepts, whose handler actions with a result yield pair literals (`opsPairB`), called on a
state whose carrier holds `t₀` and on which the evaluator lists the successors: the driver that
runs the model's handler or gives up, started on `t₀`, goes on from every prefix of its run to an
end, and each good end replays the log from `t₀` and is a successor of the IR action, the
returned handle in the carrier field. -/
theorem accepted_discipline_checked (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false)
    (hok : disciplineB [t.fr] t.ℓ t.term = true) (hpair : opsPairB L = true)
    {self t₀ : Val} {args : List Val} (hs : carrierL L.cf self = some t₀)
    (ha : wellCalledB L.prog a (args.length + 1) = true)
    (hrun : (runAction c fuel a (self :: args)).isOk = true)
    {log : List (Event OpE)} {w : Unit × Val}
    (hpre : SPrefix (orGiveUp (hd (L.den c fuel))) (fun v => v) (t.term.toTm (L.den c fuel))
      (env0 t (frame0 L a self args) t₀) () log w) :
    ∃ log' o, SVia (orGiveUp (hd (L.den c fuel))) (fun v => v) (t.term.toTm (L.den c fuel))
        (env0 t (frame0 L a self args) t₀) () log w log' o ∧
      ∀ d t', o = .ok (d, t') () → Prog.Replay (orGiveUp (hd (L.den c fuel))) (log ++ log') t₀ t' ∧
        (actionProg c fuel a (self :: args)).Run default (.ok () (plugL L.cf d t')) := by
  obtain ⟨log', o, hv, hgood⟩ := accepted_discipline_driver hc ht hi hok hpair hs ha hrun
    (hsim_orGiveUp _) (total_orGiveUp _) (noLoop_orGiveUp (noLoop_hd _)) (fun v => v) rfl hpre
  refine ⟨log', o, hv, fun d t' ho => ?_⟩
  obtain ⟨hrep, t₂', hrun', rfl⟩ := hgood d t' ho
  exact ⟨hrep, hrun'⟩

/-- **A good run for every successor.** Under the checks of `accepted_discipline_checked`,
each successor `s'` of the IR action that the evaluator lists is the end of a good run of the
driver: the term runs under the driver to a datum `d` and a handle `t'` with
`s' = plugL L.cf d t'`, and `t'` is `t₀` after the run's log. So the good ends that
`accepted_discipline_checked` speaks of exist whenever the action has a successor. -/
theorem accepted_good_run (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false)
    (hok : disciplineB [t.fr] t.ℓ t.term = true) (hpair : opsPairB L = true)
    {self t₀ : Val} {args : List Val} (hs : carrierL L.cf self = some t₀)
    (ha : wellCalledB L.prog a (args.length + 1) = true)
    (hrun : (runAction c fuel a (self :: args)).isOk = true) {s' : Val}
    (hmem : s' ∈ succs c fuel a (self :: args)) :
    ∃ log d t', SEval (orGiveUp (hd (L.den c fuel))) (fun v => v) (t.term.toTm (L.den c fuel))
        (env0 t (frame0 L a self args) t₀) () log (.ok (d, t') ()) ∧
      s' = plugL L.cf d t' ∧ Prog.Replay (orGiveUp (hd (L.den c fuel))) log t₀ t' := by
  obtain ⟨_, _, hfr, hl, _, _⟩ := translate_spec ht hi
  have hnot : t.ℓ ∉ [t.fr] := by rw [hfr, hl]; decide
  have hwt := disciplineB_sound (L.den c fuel) hok
  have hsucc : (actionProg c fuel a (self :: args)).Run default (.ok () s') := by
    unfold succs at hmem
    cases hl : runAction c fuel a (self :: args) with
    | error e => rw [hl] at hmem; cases hmem
    | ok l => rw [hl] at hmem; exact ((runAction_ok hl).2.2 s').1 hmem
  obtain ⟨log, d, t', hse, rfl⟩ := (faithful hc ht hi (opsPair_of_check hc hpair) hs
    (wellCalled_of_check ha) (fun v => v) (hIR_of_runAction hrun) s').1 hsucc
  have hse' := seval_mono (fun _ _ _ _ hr => run_orGiveUp.2 (Or.inl hr)) hse
  exact ⟨log, d, t', hse', rfl,
    Source.frame hwt.1 (Source.rel_initEnv (fun _ => frame0 L a self args) t₀ hnot) hse'⟩

/-- The handle in the carrier fields of a state made by `plugL`. -/
theorem carrierL_plugL {cf : List Nat} (hn : cf.Nodup) {d t x : Val} (ht : TupOK cf t)
    (h : carrierL cf (plugL cf d t) = some x) : x = t := by
  match cf, hn, ht, h with
  | [i], _, _, h =>
    rw [carrierL_one, plugL_one] at h
    exact carrier_plug h
  | [], _, ⟨xs, hx, hl⟩, h =>
    cases d with
    | struct T fs =>
      cases h
      rw [hx, List.eq_nil_of_length_eq_zero hl]; rfl
    | _ => cases h
  | i :: j :: cf, hn, ht, h =>
    have hm : 1 < (i :: j :: cf).length := by simp
    obtain ⟨xs, rfl, hl⟩ := ht.multi hm
    cases d with
    | struct T fs =>
      have h' : ((i :: j :: cf).mapM ((plugF (i :: j :: cf) fs (.tuple xs))[·]?)).map Val.tuple =
        some x := h
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h'
      obtain ⟨hyl, hg⟩ := mapM_getElem? _ hy
      congr 1
      refine List.ext_getElem? fun c => ?_
      by_cases hc : c < (i :: j :: cf).length
      · rw [← hg c hc, plugF_at hm hn _ _ hc, List.getElem?_eq_getElem (show c < xs.length by rw [hl]; exact hc)]
        have := hg c hc
        rw [plugF_at hm hn _ _ hc, List.getElem?_eq_getElem (show c < ys.length by rw [hyl]; exact hc)] at this
        cases hf : fs[(i :: j :: cf)[c]]? with
        | none => rw [hf] at this; cases this
        | some _ => simp [part_multi_get hm (show c < xs.length by rw [hl]; exact hc)]
      · rw [List.getElem?_eq_none (by rw [hyl]; omega), List.getElem?_eq_none (by rw [hl]; omega)]
    | _ => cases h

/-- **A good run that performs an operation.** As `accepted_good_run`, for a successor whose
carrier is not the handle the run started with: its log is not empty, since a run with no
operation returns the handle it was given (`Prog.Replay.nil_eq`). -/
theorem accepted_good_run_moved (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false)
    (hok : disciplineB [t.fr] t.ℓ t.term = true) (hpair : opsPairB L = true)
    {self t₀ : Val} {args : List Val} (hs : carrierL L.cf self = some t₀)
    (ha : wellCalledB L.prog a (args.length + 1) = true)
    (hrun : (runAction c fuel a (self :: args)).isOk = true) {s' : Val}
    (hmem : s' ∈ succs c fuel a (self :: args))
    (hmoved : (match carrierL L.cf s' with
      | some x => Val.cmp x t₀ != .eq
      | none => false) = true) :
    ∃ log d t', SEval (orGiveUp (hd (L.den c fuel))) (fun v => v) (t.term.toTm (L.den c fuel))
        (env0 t (frame0 L a self args) t₀) () log (.ok (d, t') ()) ∧
      s' = plugL L.cf d t' ∧ Prog.Replay (orGiveUp (hd (L.den c fuel))) log t₀ t' ∧ log ≠ [] := by
  obtain ⟨log, d, t', hse, heq, hrep⟩ := accepted_good_run hc ht hi hok hpair hs ha hrun hmem
  refine ⟨log, d, t', hse, heq, hrep, fun hnil => ?_⟩
  subst hnil
  have ht' : t' = t₀ := hrep.nil_eq
  obtain ⟨hne, hnd, -⟩ := translate_layout ht
  obtain ⟨-, -, -, -, -, htup⟩ := carrierL_struct hne hnd hs
  cases hcar : carrierL L.cf s' with
  | none => rw [hcar] at hmoved; cases hmoved
  | some x =>
    rw [hcar] at hmoved
    have hx : x = t' := carrierL_plugL hnd (ht' ▸ htup) (heq ▸ hcar)
    subst hx ht'
    simp [Val.cmp_self] at hmoved

end Discipline
