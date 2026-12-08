import Composed.Lentil
import Composed.System
import TypedTLA.Refinement

/-!
# TLA on Lentil: stutter-insensitive fairness and refinement

Lentil (Veil's LTL) counts stuttering steps: its `⟨a⟩` and `Enabled a` hold on `s → s`
when `a s s`. TLA counts only steps that change the subscript `v`. This file adds TLA's two
step operators to Lentil as abbreviations and nothing else:

* `square v a` is `[a]_v`, `a ∨ v' = v`, and `angle v a` is `⟨a⟩_v`, `a ∧ v' ≠ v`.
* `wf v a` and `sf v a` are Lentil's own `weak_fairness`/`strong_fairness` applied to
  `angle v a`. This is TLA's definition `WF_v(A) ≜ □(□ENABLED⟨A⟩_v ⇒ ◇⟨A⟩_v)`, so no new
  fairness operator is introduced; `wf_iff`/`sf_iff` show it is Typed TLA's, `wf_eq_wf_id`
  reduces any subscript to `id`, and `wf_id_of_irrefl` says when Veil's `𝒲ℱ a` already is it.
* `spec init next` is `⌜init⌝ ∧ □⟨[next]_id⟩` in Lentil. A Veil spec `□⟨next⟩` is included
  in it (`veil_spec_le`) but closure does not give it (`veil_spec_not_closed`): a Veil spec
  gets TLA semantics by adding a `skip` action (`Act.toTransition_orSkip` in the step layer).
* `refines`: a pointwise refinement mapping carries any Lentil property of the fair abstract
  spec to the image of the fair concrete one. Its only use of stuttering is that `spec` is
  `[next]`-closed (`spec_refines`); no closure operator or new equivalence is defined.
  `wf_refine`/`sf_refine` discharge the fairness obligation in the simple case.
* `TemporalFormula.toLentil` sends Typed TLA's stutter-invariant fragment into Lentil
  (`toLentil_iff`), so Typed TLA's Theorem 3.3 transports to its image (`toLentil_stutter`,
  `wf_stutter`, `spec_stutter`). `refines` does not need these; they are for stuttering
  variables and one concrete step mapped to several abstract steps, which reindex behaviours.
* Everything is stated at index 0: `spec` anchors `init` at the index it is read at.
-/

namespace Composed.Lentil

variable {σ τ : Type}

/-- `[a]_v`: an `a` step, or a step that leaves `v` unchanged. -/
def square (v : σ → τ) (a : σ → σ → Prop) : σ → σ → Prop := fun s s' => a s s' ∨ v s' = v s

/-- `⟨a⟩_v`: an `a` step that changes `v`. -/
def angle (v : σ → τ) (a : σ → σ → Prop) : σ → σ → Prop := fun s s' => a s s' ∧ v s' ≠ v s

/-- `WF_v(a)`: Lentil's weak fairness of `⟨a⟩_v`. -/
def wf (v : σ → τ) (a : σ → σ → Prop) : pred σ := weak_fairness (angle v a)

/-- `SF_v(a)`: Lentil's strong fairness of `⟨a⟩_v`. -/
def sf (v : σ → τ) (a : σ → σ → Prop) : pred σ := strong_fairness (angle v a)

/-- `Init ∧ □[Next]_id`, written in Lentil. -/
def spec (init : σ → Prop) (next : σ → σ → Prop) : pred σ :=
  fun e i => state_pred init e i ∧ always (action_pred (square id next)) e i

/-- A change of subscript is a change of state, so `⟨⟨a⟩_v⟩_id = ⟨a⟩_v`: every subscript is
the identity subscript of a smaller action, and Typed TLA's `NonStutterStep` covers it. -/
theorem angle_id_angle (v : σ → τ) (a : σ → σ → Prop) :
    angle id (angle v a) = angle v a := by
  funext s s'
  apply propext
  simp only [angle, id, ne_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, fun heq => h.2 (congrArg v heq)⟩⟩

theorem angle_id (a : σ → σ → Prop) : angle id a = TypedTLA.NonStutterStep a := rfl

/-- An action with no self-loops already is its own `⟨a⟩_id`. -/
theorem angle_id_of_irrefl {a : σ → σ → Prop} (h : ∀ s, ¬ a s s) : angle id a = a := by
  funext s s'; apply propext
  exact ⟨fun x => x.1, fun x => ⟨x, fun (e : s' = s) => h s (e ▸ x)⟩⟩

/-- **When Veil's fairness is TLA's.** For an action with no self-loops, Lentil's
`weak_fairness a` (what Veil's `𝒲ℱ a` unfolds to) is `WF_id(a)`. -/
theorem wf_id_of_irrefl {a : σ → σ → Prop} (h : ∀ s, ¬ a s s) : wf id a = weak_fairness a := by
  rw [wf, angle_id_of_irrefl h]

theorem sf_id_of_irrefl {a : σ → σ → Prop} (h : ∀ s, ¬ a s s) : sf id a = strong_fairness a := by
  rw [sf, angle_id_of_irrefl h]

/-- Every subscript reduces to `id`: `WF_v(a) = WF_id(⟨a⟩_v)`. -/
theorem wf_eq_wf_id (v : σ → τ) (a : σ → σ → Prop) : wf v a = wf id (angle v a) := by
  rw [wf, wf, angle_id_angle]

theorem sf_eq_sf_id (v : σ → τ) (a : σ → σ → Prop) : sf v a = sf id (angle v a) := by
  rw [sf, sf, angle_id_angle]

end Composed.Lentil

namespace Composed

open TypedTLA Lentil

variable {S S_c S_a τ : Type}

/-- Typed TLA's stutter-invariant formulas as Lentil predicates. -/
def _root_.TypedTLA.TemporalFormula.toLentil : TemporalFormula S → pred S
  | .state P => state_pred P
  | .neg φ => tl_not φ.toLentil
  | .and φ ψ => tl_and φ.toLentil ψ.toLentil
  | .or φ ψ => tl_or φ.toLentil ψ.toLentil
  | .always φ => always φ.toLentil
  | .eventually φ => eventually φ.toLentil
  | .leadsTo φ ψ => leads_to φ.toLentil ψ.toLentil
  | .alwaysStep A ψ => always (tl_or (action_pred (square id A)) ψ.toLentil)
  | .eventuallyStep A ψ => eventually (tl_and (action_pred (angle id A)) ψ.toLentil)

private theorem drop_drop (e : Behavior S) (i k : Nat) : (e.drop i).drop k = e.drop (i + k) := by
  funext j; simp only [Behavior.drop, Nat.add_assoc]

/-- The translation means what Typed TLA's `Satisfies` means, at every point. -/
theorem toLentil_iff (φ : TemporalFormula S) (e : Behavior S) (i : Nat) :
    φ.toLentil e i ↔ Satisfies (e.drop i) φ := by
  induction φ generalizing i with
  | state P => simp [TemporalFormula.toLentil, state_pred, Satisfies, Behavior.drop]
  | neg φ ih => simp only [TemporalFormula.toLentil, tl_not, Satisfies, ih]
  | and φ ψ ih1 ih2 => simp only [TemporalFormula.toLentil, tl_and, Satisfies, ih1, ih2]
  | or φ ψ ih1 ih2 => simp only [TemporalFormula.toLentil, tl_or, Satisfies, ih1, ih2]
  | always φ ih => simp only [TemporalFormula.toLentil, always, Satisfies, ih, drop_drop]
  | eventually φ ih => simp only [TemporalFormula.toLentil, eventually, Satisfies, ih, drop_drop]
  | leadsTo φ ψ ih1 ih2 =>
    simp only [TemporalFormula.toLentil, leads_to, always, tl_implies, eventually, Satisfies,
      ih1, ih2, drop_drop]
    constructor
    · intro h k hp
      obtain ⟨j, hj⟩ := h k hp
      exact ⟨k + j, Nat.le_add_right k j, by rwa [← Nat.add_assoc]⟩
    · intro h k hp
      obtain ⟨m, hm, hq⟩ := h k hp
      exact ⟨m - k, by rwa [Nat.add_assoc, Nat.add_sub_of_le hm]⟩
  | alwaysStep A ψ ih =>
    simp only [TemporalFormula.toLentil, always, tl_or, action_pred, square, id, Satisfies,
      StepOrStutter, ih, drop_drop, Behavior.drop, Nat.add_assoc]
  | eventuallyStep A ψ ih =>
    simp only [TemporalFormula.toLentil, eventually, tl_and, action_pred, Satisfies,
      ih, drop_drop, Behavior.drop, Nat.add_assoc]
    exact Iff.rfl

theorem toLentil_zero (φ : TemporalFormula S) (e : Behavior S) :
    φ.toLentil e 0 ↔ Satisfies e φ := by
  have hd : e.drop 0 = e := by funext j; simp [Behavior.drop]
  rw [toLentil_iff, hd]

/-- **Stuttering invariance, transported.** Every Lentil predicate in the image of
`toLentil` takes the same value on stuttering-equivalent behaviours (Typed TLA Thm 3.3). -/
theorem toLentil_stutter (φ : TemporalFormula S) {e₁ e₂ : Behavior S}
    (h : StutterEquiv e₁ e₂) : φ.toLentil e₁ 0 ↔ φ.toLentil e₂ 0 := by
  have hd : ∀ e : Behavior S, e.drop 0 = e := fun e => by funext j; simp [Behavior.drop]
  rw [toLentil_iff, toLentil_iff, hd, hd]
  exact (stuttering_invariance (R := fun _ _ => True) (A := fun _ _ => True) h φ).2.2.1

/-- `WF_v(A)` in Lentil is Typed TLA's `WF(⟨A⟩_v)`; with `v = id`, Typed TLA's `WF(A)`. -/
theorem wf_iff (v : S → τ) (A : S → S → Prop) (e : Behavior S) :
    wf v A e 0 ↔ WeakFair (angle v A) e := by
  have h := weak_fairness_iff (angle v A) e
  rw [← angle_id, angle_id_angle] at h
  exact h

theorem sf_iff (v : S → τ) (A : S → S → Prop) (e : Behavior S) :
    sf v A e 0 ↔ StrongFair (angle v A) e := by
  have h := strong_fairness_iff (angle v A) e
  rw [← angle_id, angle_id_angle] at h
  exact h

/-- With `v = id`, Lentil's `wf id A` is Typed TLA's `WF(A)` itself. -/
theorem wf_id_iff (A : S → S → Prop) (e : Behavior S) : wf id A e 0 ↔ WeakFair A e :=
  weak_fairness_iff A e

theorem sf_id_iff (A : S → S → Prop) (e : Behavior S) : sf id A e 0 ↔ StrongFair A e :=
  strong_fairness_iff A e

/-- `WF_v(A)` and `SF_v(A)` are stutter-invariant. -/
theorem wf_stutter (v : S → τ) (A : S → S → Prop) {e₁ e₂ : Behavior S}
    (h : StutterEquiv e₁ e₂) : wf v A e₁ 0 ↔ wf v A e₂ 0 := by
  rw [wf_iff, wf_iff]
  exact (stuttering_invariance (R := fun _ _ => True) (A := angle v A) h (.state fun _ => True)).2.2.2.1

theorem sf_stutter (v : S → τ) (A : S → S → Prop) {e₁ e₂ : Behavior S}
    (h : StutterEquiv e₁ e₂) : sf v A e₁ 0 ↔ sf v A e₂ 0 := by
  rw [sf_iff, sf_iff]
  exact (stuttering_invariance (R := fun _ _ => True) (A := angle v A) h (.state fun _ => True)).2.2.2.2

/-- `spec init next` holds of exactly the behaviours of the transition system. -/
theorem spec_iff (init : S → Prop) (next : S → S → Prop) (e : Behavior S) :
    spec init next e 0 ↔ init (e 0) ∧ NextOrStutter next e := by
  simp only [spec, state_pred, always, action_pred, square, id, Nat.zero_add, NextOrStutter]

/-- A Veil spec (`□⟨next⟩`, every step an action) is included in `spec`. -/
theorem veil_spec_le (init : S → Prop) (next : S → S → Prop) (e : Behavior S) :
    state_pred init e 0 → always (action_pred next) e 0 → spec init next e 0 :=
  fun hi hn => ⟨hi, fun k => Or.inl (hn k)⟩

/-- The inclusion is strict and stuttering closure does not repair it: the constant run of
`spec` is stutter-equivalent to no Veil run when `next` has no self-loops. Veil specs get TLA
semantics by adding a `skip` action, not by closure. -/
theorem veil_spec_not_closed :
    spec (fun _ : Bool => True) (fun s s' => s' ≠ s) (fun _ => false) 0 ∧
    ¬ ∃ e', StutterEquiv (fun _ => false) e' ∧
        always (action_pred (fun (s s' : Bool) => s' ≠ s)) e' 0 := by
  refine ⟨⟨trivial, fun _ => Or.inr rfl⟩, ?_⟩
  rintro ⟨e', ⟨t, ⟨f, hf, h1⟩, ⟨g, hg, h2⟩⟩, hn⟩
  obtain ⟨i, hi, hi1⟩ := hg.last 0
  have := hn i
  simp only [action_pred, Nat.zero_add, h2, hi, hi1] at this
  obtain ⟨j, hj, hj1⟩ := hf.last 0
  have a := h1 j; have b := h1 (j+1)
  rw [hj] at a; rw [hj1] at b
  exact this (b.symm.trans a)

/-- The spec is stutter-closed. -/
theorem spec_stutter (init : S → Prop) (next : S → S → Prop) {e₁ e₂ : Behavior S}
    (h : StutterEquiv e₁ e₂) : spec init next e₁ 0 ↔ spec init next e₂ 0 := by
  obtain ⟨h0, hn, -, -, -⟩ :=
    stuttering_invariance (R := next) (A := next) h (.state fun _ => True)
  rw [spec_iff, spec_iff, h0, hn]

/-- A Lentil predicate about abstract behaviours, read on concrete ones through `f`. -/
def comap (f : S_c → S_a) (P : pred S_a) : pred S_c := fun e i => P (mapBehavior f e) i

/-- The image of a concrete behaviour is an abstract one. A concrete step that `f` maps to
an abstract stutter is a `[next]` step because `spec` is `[next]`-closed: this is all the
stuttering closure refinement needs. -/
theorem spec_refines {M_c : TransitionSystem S_c} {M_a : TransitionSystem S_a} {f : S_c → S_a}
    (href : RefinementMapping M_c M_a f) (e : Behavior S_c) :
    spec M_c.init M_c.next e 0 → spec M_a.init M_a.next (mapBehavior f e) 0 := by
  intro h
  rw [spec_iff] at h ⊢
  exact ⟨href.init_map _ h.1, refinement_preserves_nextOrStutter href h.2⟩

/-- **Refinement, in Lentil.** Any Lentil property `P` of the fair abstract spec, `later` and
bare actions included, holds of the image of every fair concrete behaviour. -/
theorem refines {M_c : TransitionSystem S_c} {M_a : TransitionSystem S_a} {f : S_c → S_a}
    (href : RefinementMapping M_c M_a f) {Fair_c : pred S_c} {Fair_a P : pred S_a}
    (hFair : ∀ e, spec M_c.init M_c.next e 0 → Fair_c e 0 → comap f Fair_a e 0)
    (hA : ∀ e, spec M_a.init M_a.next e 0 → Fair_a e 0 → P e 0) :
    ∀ e, spec M_c.init M_c.next e 0 → Fair_c e 0 → comap f P e 0 :=
  fun e hs hf => hA _ (spec_refines href e hs) (hFair e hs hf)

/-- `refines` for Typed TLA formulas, read back through `toLentil`. Let `f` be a refinement mapping from `M_c` to `M_a`, and let
concrete fairness give abstract fairness of the image. A Lentil proof that the abstract spec
and its fairness imply `⟦φ⟧` gives that the concrete spec and its fairness imply
`⟦φ.pullback f⟧`. Abstract stutters in the image (`f s' = f s`) are allowed because `spec`
is `[next]`-closed; nothing else about stuttering is needed. -/
theorem refines_formula {M_c : TransitionSystem S_c} {M_a : TransitionSystem S_a} {f : S_c → S_a}
    (href : RefinementMapping M_c M_a f)
    {Fair_c : pred S_c} {Fair_a : pred S_a}
    (hFair : ∀ e, spec M_c.init M_c.next e 0 → Fair_c e 0 → Fair_a (mapBehavior f e) 0)
    {φ : TemporalFormula S_a}
    (hA : ∀ e, spec M_a.init M_a.next e 0 → Fair_a e 0 → φ.toLentil e 0) :
    ∀ e, spec M_c.init M_c.next e 0 → Fair_c e 0 → (φ.pullback f).toLentil e 0 := by
  intro e hs hf
  have h := refinement_temporal href (Fair_c := fun e => Fair_c e 0) (Fair_a := fun e => Fair_a e 0)
    (φ := φ) (fun e hi hn hfc => hFair e ((spec_iff _ _ e).2 ⟨hi, hn⟩) hfc)
    (fun e hi hn hfa => by
      exact (toLentil_zero φ e).1 (hA e ((spec_iff _ _ e).2 ⟨hi, hn⟩) hfa))
    e ((spec_iff _ _ e).1 hs).1 ((spec_iff _ _ e).1 hs).2 hf
  exact (toLentil_zero _ e).2 h

/-- **Fairness through a refinement mapping**, the simple case. If each concrete `⟨A_c⟩` step
maps to an abstract `⟨A_a⟩` step, and the abstract action enabled at `f s` means the concrete
one is enabled at `s`, then `WF(A_c)` gives `WF(A_a)` of the image. Enabledness does not pull
back along `f` in general (it is an `∃` over abstract states), which is why this is a
hypothesis and not a lemma; when it fails, prove `hFair` of `refines` by a WF1 argument.
`Inv` is any invariant of the concrete spec (`Spec.reachable_inv`). -/
theorem wf_refine {f : S_c → S_a} {A_c : S_c → S_c → Prop} {A_a : S_a → S_a → Prop}
    {Inv : S_c → Prop}
    (hstep : ∀ s s', Inv s → NonStutterStep A_c s s' → NonStutterStep A_a (f s) (f s'))
    (hen : ∀ s, Inv s → Enabled A_a (f s) → Enabled A_c s) (e : Behavior S_c)
    (hinv : ∀ k, Inv (e k)) :
    wf id A_c e 0 → wf id A_a (mapBehavior f e) 0 := by
  rw [wf_id_iff, wf_id_iff]
  rintro (h | h)
  · exact Or.inl fun k => (h k).imp fun m ⟨hm, hn⟩ => ⟨hm, fun ha => hn (hen _ (hinv m) ha)⟩
  · exact Or.inr fun k => (h k).imp fun m ⟨hm, hs⟩ => ⟨hm, hstep _ _ (hinv m) hs⟩

theorem sf_refine {f : S_c → S_a} {A_c : S_c → S_c → Prop} {A_a : S_a → S_a → Prop}
    {Inv : S_c → Prop}
    (hstep : ∀ s s', Inv s → NonStutterStep A_c s s' → NonStutterStep A_a (f s) (f s'))
    (hen : ∀ s, Inv s → Enabled A_a (f s) → Enabled A_c s) (e : Behavior S_c)
    (hinv : ∀ k, Inv (e k)) :
    sf id A_c e 0 → sf id A_a (mapBehavior f e) 0 := by
  rw [sf_id_iff, sf_id_iff]
  rintro (⟨k, h⟩ | h)
  · exact Or.inl ⟨k, fun m hm ha => h m hm (hen _ (hinv m) ha)⟩
  · exact Or.inr fun k => (h k).imp fun m ⟨hm, hs⟩ => ⟨hm, hstep _ _ (hinv m) hs⟩

end Composed

namespace Composed.Act

variable {σ ε : Type}

/-- In the step layer, `[a]_id` is `a` or `skip`: a stutter is the effect-free action, so no
new effect is needed for it. -/
theorem toTransition_orSkip (a : Act σ ε Unit) (s s' : σ) :
    (Act.bind (Act.pick (.list [true, false])) fun b => cond b a (Act.pure ())).toTransition s s' ↔
      Lentil.square id a.toTransition s s' := by
  unfold toTransition Lentil.square
  constructor
  · rintro ⟨u, hr⟩
    obtain ⟨b, _, hb⟩ := run_pick_bind.1 hr
    cases b with
    | true => exact Or.inl ⟨u, hb⟩
    | false =>
      have h := run_pure.1 hb
      cases h
      exact Or.inr rfl
  · rintro (⟨u, hx⟩ | h)
    · have hm : true ∈ [true, false] := by simp
      exact ⟨u, run_pick_bind.2 ⟨true, hm, hx⟩⟩
    · have hm : false ∈ [true, false] := by simp
      refine ⟨(), run_pick_bind.2 ⟨false, hm, ?_⟩⟩
      show (Act.pure () : Act σ ε Unit).Run s (.ok () s')
      rw [show s' = s from h]
      exact run_pure.2 rfl

end Composed.Act
