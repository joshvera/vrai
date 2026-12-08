import Composed.Lawful
import Std.WP

/-!
# `Std.WP` for the semantic monad

Lean 4.36 ships two weakest-precondition frameworks. `Composed.Lawful` instantiates `Std.Do`
(post shapes, `mvcgen`). This file instantiates `Std.WP` (assertion lattices, `vcgen`) at the
assertion lattice of core's `EStateM ε σ` instance: state predicates `σ → Prop` for results
and `ε → σ → Prop` for errors. This is not Velvet's lattice: Velvet's error postcondition is
`Unit → Prop` and its `wp E` is our `wpD E` (divergence allowed when `E` holds), so this
instance matches Velvet only in its `E = False` mode.

The interpretation is the semantic total-correctness `wp` (`Sem.wp = wpD False`), and
`Std.WP`'s two soundness inequalities for `pure` and `bind` hold as equalities
(`wp_pure_eq`, `wp_bind_eq`).
-/

namespace Composed.Sem

open Lean.Order Std.WP

variable {σ ε α β : Type}

/-- `Sem.wp` as a monotone `Std.WP` predicate transformer. -/
instance wpInst : Std.WP.WP (Sem σ ε α) α (σ → Prop) (ε → σ → Prop) where
  trans q := ⟨fun post eposts s => q.wp post eposts s⟩
  trans_monotone q := by
    intro _ _ _ _ hE hQ s h
    induction q using ind with
    | h x => exact Act.wpD_mono (fun a t => hQ a t) (fun e t => hE e t) h

/-- **`Std.WP.WPMonad`**: the monad laws (`Sem.instLawfulMonad`) and soundness for `pure` and
`bind`. -/
instance instStdWPMonad : Std.WP.WPMonad (Sem σ ε) (σ → Prop) (ε → σ → Prop) where
  toWP _ := inferInstance
  pure_le_wp_pure _ _ _ := fun _ h => wpD_pure.2 h
  bind_le_wp_bind _ _ _ _ := fun _ h => wpD_bind.2 h

/-- **Adequacy.** `Std.WP`'s `wp` is the semantic total-correctness `wp`. -/
theorem stdWP_wp_iff {q : Sem σ ε α} {post : α → σ → Prop} {eposts : ε → σ → Prop}
    {s : σ} : Std.WP.WP.wp q post eposts s ↔ q.wp post eposts s := Iff.rfl

theorem stdWP_wp_pure_eq (a : α) (post : α → σ → Prop) (eposts : ε → σ → Prop) :
    Std.WP.WP.wp (Pure.pure a : Sem σ ε α) post eposts = post a := by
  funext s
  exact propext wpD_pure

theorem stdWP_wp_bind_eq (q : Sem σ ε α) (f : α → Sem σ ε β) (post : β → σ → Prop)
    (eposts : ε → σ → Prop) :
    Std.WP.WP.wp (q >>= f) post eposts =
      Std.WP.WP.wp q (fun a => Std.WP.WP.wp (f a) post eposts) eposts := by
  funext s
  exact propext wpD_bind

/-! ## Specifications of the primitives, for `vcgen` -/

namespace StdWPSpec

@[spec] theorem get (post : σ → σ → Prop) (eposts : ε → σ → Prop) :
    Std.WP.Triple (Sem.get : Sem σ ε σ) (fun s => post s s) post eposts :=
  ⟨fun _ h => wpD_get.2 h⟩

@[spec] theorem set (s' : σ) (post : Unit → σ → Prop) (eposts : ε → σ → Prop) :
    Std.WP.Triple (Sem.set s' : Sem σ ε Unit) (fun _ => post () s') post eposts :=
  ⟨fun _ h => wpD_set.2 h⟩

@[spec] theorem modify (f : σ → σ) (post : Unit → σ → Prop) (eposts : ε → σ → Prop) :
    Std.WP.Triple (Sem.modify f : Sem σ ε Unit) (fun s => post () (f s)) post eposts :=
  ⟨fun _ h => wpD_modify.2 h⟩

@[spec] theorem fail (e : ε) (post : α → σ → Prop) (eposts : ε → σ → Prop) :
    Std.WP.Triple (Sem.fail e : Sem σ ε α) (eposts e) post eposts :=
  ⟨fun _ h => wpD_fail.2 h⟩

@[spec] theorem pick (d : Dom α) (post : α → σ → Prop) (eposts : ε → σ → Prop) :
    Std.WP.Triple (Sem.pick d : Sem σ ε α) (fun s => ∀ x, d.Mem x → post x s) post eposts :=
  ⟨fun _ h => wpD_pick.2 h⟩

@[spec] theorem assume (c : Prop) [Decidable c] (post : Unit → σ → Prop)
    (eposts : ε → σ → Prop) :
    Std.WP.Triple (Sem.assume c : Sem σ ε Unit) (fun s => c → post () s) post eposts :=
  ⟨fun _ h => wpD_assume.2 h⟩

end StdWPSpec

end Composed.Sem
