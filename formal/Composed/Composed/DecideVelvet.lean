import Composed.Decide

/-!
# Velvet programs over finite state and finite loop variables, decided

`Decide.lean` decides the readings of a finitary step program over an enumerated state type.
This file transfers that to the image of a Velvet program. All statements are proved.

| | |
|---|---|
| `Velvet.Listing.FinLoops w` | the witness over a `Listing`: an `Enum` of each loop's variable type |
| `FinLoops.finitary` | the listed image `ofVelvetL w` is `Act.Finitary` |
| `halts_ofVelvet_iff_evalF`, `run_ofVelvet_iff_evalF` | the original image `ofVelvet x`, by the search without fuel |
| `FinLoops.decHalts`, `decDiverges`, `decWlp`, `decWpD`, `decWpA`, `decToTransition` | every reading of the original image is decidable |
| `FinLoops.decWp` | Velvet's own `wp E x Q s`, where `E` holds or `x` is loop-free |
| `wp_false_incomplete_fin` | Velvet's own `wp False` is not the image's total correctness, also over a finite state |

What is decided, and what is not. With a `Listing`, `FinLoops` and `[Enum σ]`, total
correctness, partial correctness, divergence and the angelic readings of the image
`ofVelvet x` are decided, loops included. Velvet's own `wp E` is decided where it equals the
image's `wpD E` (`Velvet.wp_iff`): at `E = True`, and for loop-free programs at any `E`.
Velvet's own `wp False` of a program with loops is not decided here: it implies the image's
total correctness (`Velvet.wp_sound`), which refutes it when the decision is negative, but
the converse fails (`wp_false_incomplete_fin`), because Velvet's measure cannot read the
state.

Veil actions have no loop, and `Finite.lean` already decides their readings at any fuel
(`Veil.decWpD`, `Veil.decWpAng`, `Veil.decToTransition`) with no finiteness hypothesis on the
state; nothing is added for Veil.

The examples `Velvet.tosses` and `Velvet.coin` of `Finite.lean` have state `Nat` (and
`tosses` a loop variable in `Nat`), so they are outside the hypotheses; `coin` diverges
through infinitely many configurations, with no cycle. The examples here are their
counterparts over `Fin`.
-/

namespace Composed

namespace Velvet

variable {σ α β τ : Type}

/-- A witness over a listing that every loop variable type is enumerated. It refines
`Listing` and repeats none of its data. -/
inductive Listing.FinLoops {σ : Type} : {α : Type} → {x : Prog σ α} → Listing x → Type 1 where
  | pure {α : Type} {a : α} : FinLoops (Listing.pure : Listing (Prog.pure a : Prog σ α))
  | vis {α β : Type} {c : σ → Option (β × σ)} {f : β → Prog σ α} {h : ∀ b, Listing (f b)}
      (hl : ∀ b, FinLoops (h b)) : FinLoops (Listing.vis (c := c) h)
  | pickCont {α τ : Type} {p : τ → Prop} {f : τ → Prog σ α} {xs : List τ}
      {hxs : ∀ a, p a ↔ a ∈ xs} {h : ∀ a, Listing (f a)} (hl : ∀ a, FinLoops (h a)) :
      FinLoops (Listing.pickCont xs hxs h)
  | repeatCont {α β : Type} [e : Enum β] {init : β} {f : β → Prog σ (ForInStep β)}
      {cont : β → Prog σ α} {hf : ∀ b, Listing (f b)} {hc : ∀ b, Listing (cont b)}
      (hlf : ∀ b, FinLoops (hf b)) (hlc : ∀ b, FinLoops (hc b)) :
      FinLoops (Listing.repeatCont (init := init) hf hc)

namespace Listing.FinLoops

/-- The listed image of a program with enumerated loop variables is finitary. -/
def finitary {σ : Type} : {α : Type} → {x : Prog σ α} → {w : Listing x} → w.FinLoops →
    Act.Finitary (ofVelvetL w)
  | _, _, _, .pure => Act.Finitary.det
  | _, _, _, .vis hl => .bind Act.Finitary.det fun b => (hl b).finitary
  | _, _, _, .pickCont hl => .bind (.step fun _ => ⟨_, rfl⟩) fun a => (hl a).finitary
  | _, _, _, .repeatCont (e := e) hlf hlc =>
      .bind (.loop (e := e) fun b => .bind (hlf b).finitary fun _ => Act.Finitary.det) fun b =>
        (hlc b).finitary

end Listing.FinLoops

section image
variable [Enum σ] {x : Prog σ α} {w : Listing x} (fw : w.FinLoops) {s : σ}

/-- **The image halts iff the search of the listed image never gives up.** No fuel. -/
theorem halts_ofVelvet_iff_evalF : (ofVelvet x).Halts s ↔ none ∉ Act.evalF fw.finitary s :=
  (same_ofVelvetL w).halts.symm.trans (Act.halts_iff_evalF fw.finitary)

/-- **The outcomes of the image are those the search of the listed image lists.** -/
theorem run_ofVelvet_iff_evalF {o : Out σ Unit α} :
    (ofVelvet x).Run s o ↔ some o ∈ Act.evalF fw.finitary s :=
  (same_ofVelvetL w).run.symm.trans (Act.run_iff_evalF fw.finitary)

end image

namespace Listing.FinLoops

variable [Enum σ] {x : Prog σ α} {w : Listing x} (fw : w.FinLoops) {s : σ}

/-- **Halting of the image is decidable.** -/
def decHalts : Decidable ((ofVelvet x).Halts s) :=
  haveI : Decidable ((ofVelvetL w).Halts s) := fw.finitary.decHalts
  decidable_of_iff _ (same_ofVelvetL w).halts

/-- **Divergence of the image is decidable.** -/
def decDiverges : Decidable ((ofVelvet x).Diverges s) :=
  haveI : Decidable ((ofVelvetL w).Diverges s) := fw.finitary.decDiverges
  decidable_of_iff _ (same_ofVelvetL w).diverges_iff

variable {Q : α → σ → Prop} [∀ a t, Decidable (Q a t)]

section
variable {F : Unit → σ → Prop} [∀ e t, Decidable (F e t)]

/-- **Partial correctness of the image is decidable.** -/
def decWlp : Decidable ((ofVelvet x).wlp Q F s) :=
  haveI : Decidable ((ofVelvetL w).wlp Q F s) := fw.finitary.decWlp
  decidable_of_iff _ (same_ofVelvetL w).wlp_iff

/-- **The demonic precondition of the image is decidable**, loops included; total
correctness `(ofVelvet x).wp` is `D = False`. -/
def decWpD {D : Prop} [Decidable D] : Decidable ((ofVelvet x).wpD D Q F s) :=
  haveI : Decidable ((ofVelvetL w).wpD D Q F s) := fw.finitary.decWpD
  decidable_of_iff _ (same_ofVelvetL w).wpD_iff

/-- **The angelic precondition of the image is decidable.** -/
def decWpA : Decidable ((ofVelvet x).wpA Q F s) :=
  haveI : Decidable ((ofVelvetL w).wpA Q F s) := fw.finitary.decWpA
  decidable_of_iff _ (same_ofVelvetL w).wpA_iff

end

/-- **The transition relation of the image is decidable.** -/
def decToTransition [DecidableEq σ] {s' : σ} : Decidable ((ofVelvet x).toTransition s s') :=
  haveI : Decidable ((ofVelvetL w).toTransition s s') := fw.finitary.decToTransition
  decidable_of_iff _ (same_ofVelvetL w).toTransition_iff

/-- **Velvet's own `wp` is decidable where it is the image's `wpD`** (`Velvet.wp_iff`): at
`E = True` with loops, and at any decidable `E` for a loop-free program. Velvet's `wp False`
of a program with loops is not covered (`wp_false_incomplete_fin`). -/
def decWp {E : Prop} [Decidable E] (hx : E ∨ LoopFree x) : Decidable (wp E x Q s) :=
  haveI : Decidable ((ofVelvet x).wpD E Q (fun _ _ => E) s) := fw.decWpD
  decidable_of_iff _ (wp_iff x E hx Q s).symm

end Listing.FinLoops

/-! ## Examples -/

/-- One round of `tossesF`: stop at `0`; otherwise pick a `Bool`, add one to the state when
it is `true`, and count down. `Finite.lean`'s `tossBody`, over `Fin 3`. -/
def tossBodyF : Fin 3 → Prog (Fin 3) (ForInStep (Fin 3))
  | ⟨0, _⟩ => Prog.pure (ForInStep.done 0)
  | ⟨k + 1, h⟩ => Prog.pickCont Bool (fun _ => True) fun b =>
      Prog.vis (fun s => some ((), if b then s + 1 else s)) fun _ =>
        Prog.pure (ForInStep.yield ⟨k, Nat.lt_of_succ_lt h⟩)

/-- Two tosses of a coin; the state counts the `true`s. A loop that halts. -/
def tossesF : Prog (Fin 3) Unit := Prog.repeatCont 2 tossBodyF fun _ => Prog.pure ()

def tossesFL : Listing tossesF :=
  .repeatCont (fun k => match k with
    | ⟨0, _⟩ => .pure
    | ⟨_ + 1, _⟩ => Listing.pick fun _ => .vis fun _ => .pure) fun _ => .pure

def tossesFin : tossesFL.FinLoops :=
  .repeatCont (fun k => match k with
    | ⟨0, _⟩ => .pure
    | ⟨_ + 1, _⟩ => .pickCont fun _ => .vis fun _ => .pure) fun _ => .pure

instance {s : Fin 3} : Decidable ((ofVelvet tossesF).Halts s) := tossesFin.decHalts

instance {D : Prop} [Decidable D] {Q : Unit → Fin 3 → Prop} [∀ a t, Decidable (Q a t)]
    {F : Unit → Fin 3 → Prop} [∀ e t, Decidable (F e t)] {s : Fin 3} :
    Decidable ((ofVelvet tossesF).wpD D Q F s) := tossesFin.decWpD

/-- The search, with no fuel: the four runs. -/
theorem evalFin_tossesF : Act.evalFin tossesFin.finitary 0 =
    some [.ok () 0, .ok () 1, .ok () 1, .ok () 2] := by decide

/-- `tossesF` halts from every state: decided. `Velvet.halts_tosses` names fuel 3. -/
theorem halts_tossesF : ∀ s, (ofVelvet tossesF).Halts s := by decide

/-- Total correctness of the image, decided both ways. -/
theorem wp_tossesF :
    (ofVelvet tossesF).wp (fun _ t => t.val ≤ 2) (fun _ _ => False) 0 ∧
      ¬ (ofVelvet tossesF).wp (fun _ t => t.val ≤ 1) (fun _ _ => False) 0 := by decide

/-- One round of `coinF`: on `true` stop; on `false` add one to the state and go round.
`Finite.lean`'s `coinBody`, with the count in `Fin 2`. -/
def coinBodyF : Bool → Prog (Fin 2) (ForInStep Unit)
  | true => Prog.pure (ForInStep.done ())
  | false => Prog.vis (fun s => some ((), s + 1)) fun _ => Prog.pure (ForInStep.yield ())

/-- Toss a coin until it shows `true`; the state is the parity of the `false`s. -/
def coinF : Prog (Fin 2) Unit :=
  Prog.repeatCont () (fun _ => Prog.pickCont Bool (fun _ => True) coinBodyF) fun _ =>
    Prog.pure ()

def coinFL : Listing coinF :=
  .repeatCont (fun _ => Listing.pick fun b => match b with
    | true => .pure
    | false => .vis fun _ => .pure) fun _ => .pure

def coinFin : coinFL.FinLoops :=
  .repeatCont (fun _ => .pickCont fun b => match b with
    | true => .pure
    | false => .vis fun _ => .pure) fun _ => .pure

instance {s : Fin 2} : Decidable ((ofVelvet coinF).Diverges s) := coinFin.decDiverges

instance {E : Prop} [Decidable E] {Q : Unit → Fin 2 → Prop} [∀ a t, Decidable (Q a t)]
    {F : Unit → Fin 2 → Prop} [∀ e t, Decidable (F e t)] {s : Fin 2} :
    Decidable ((ofVelvet coinF).wpD E Q F s) := coinFin.decWpD

instance {Q : Unit → Fin 2 → Prop} [∀ a t, Decidable (Q a t)] {s : Fin 2} :
    Decidable (wp True coinF Q s) := coinFin.decWp (Or.inl True.intro)

/-- **`coinF` diverges from every state: decided.** The search finds the cycle of
configurations `((), 0) → ((), 1) → ((), 0)`. `Velvet.diverges_coin` is an induction over all
fuel; over `Nat` the configurations of `coin` never repeat and nothing here applies. -/
theorem diverges_coinF : ∀ s, (ofVelvet coinF).Diverges s := by decide

/-- The exact evaluator returns `none`. -/
theorem evalFin_coinF : Act.evalFin coinFin.finitary 0 = none := by decide

/-- The outcomes of a diverging program are still listed exactly, so partial correctness is
decided both ways: of the image, and of Velvet's own `wp True`. -/
theorem wlp_coinF :
    (ofVelvet coinF).wpD True (fun _ t => t.val ≤ 1) (fun _ _ => False) 0 ∧
      ¬ (ofVelvet coinF).wp (fun _ _ => True) (fun _ _ => False) 0 ∧
      wp True coinF (fun _ t => t.val ≤ 1) 0 ∧ ¬ wp True coinF (fun _ t => t = 0) 0 := by
  decide

/-! ### Nested loops, with loop variables of different types -/

/-- One round of the inner loop: flip the state and stop when it was `true`. The loop
variable is `Unit`. -/
def flipBody : Prog Bool (ForInStep Unit) :=
  Prog.vis (fun s => some (s, !s)) fun b =>
    Prog.pure (if b then ForInStep.done () else ForInStep.yield ())

/-- One round of the outer loop, with variable in `Fin 3`: at `0` stop; at `1` spin when the
state is `true`; otherwise run the inner loop and count down. -/
def outerBody : Fin 3 → Prog Bool (ForInStep (Fin 3))
  | ⟨0, _⟩ => Prog.pure (ForInStep.done 0)
  | ⟨1, _⟩ => Prog.vis (fun s => some (s, s)) fun b =>
      Prog.pure (ForInStep.yield (if b then 1 else 0))
  | ⟨_ + 2, _⟩ => Prog.repeatCont () (fun _ => flipBody) fun _ =>
      Prog.pure (ForInStep.yield 1)

/-- A loop in a loop. The inner loop leaves the state `false`, so from `2` the outer loop
halts; started at `1` it spins from state `true`. -/
def nested (i : Fin 3) : Prog Bool Unit := Prog.repeatCont i outerBody fun _ => Prog.pure ()

def nestedL (i : Fin 3) : Listing (nested i) :=
  .repeatCont (fun k => match k with
    | ⟨0, _⟩ => .pure
    | ⟨1, _⟩ => .vis fun _ => .pure
    | ⟨_ + 2, _⟩ => .repeatCont (fun _ => .vis fun _ => .pure) fun _ => .pure) fun _ => .pure

def nestedFin (i : Fin 3) : (nestedL i).FinLoops :=
  .repeatCont (fun k => match k with
    | ⟨0, _⟩ => .pure
    | ⟨1, _⟩ => .vis fun _ => .pure
    | ⟨_ + 2, _⟩ => .repeatCont (fun _ => .vis fun _ => .pure) fun _ => .pure) fun _ => .pure

instance {i : Fin 3} {s : Bool} : Decidable ((ofVelvet (nested i)).Halts s) :=
  (nestedFin i).decHalts

instance {i : Fin 3} {D : Prop} [Decidable D] {Q : Unit → Bool → Prop}
    [∀ a t, Decidable (Q a t)] {F : Unit → Bool → Prop} [∀ e t, Decidable (F e t)] {s : Bool} :
    Decidable ((ofVelvet (nested i)).wpD D Q F s) := (nestedFin i).decWpD

/-- **Halting of a nested loop, decided at every start**: it diverges exactly from loop
variable `1` in state `true`. -/
theorem halts_nested :
    ∀ i s, (ofVelvet (nested i)).Halts s ↔ ¬ (i = 1 ∧ s = true) := by decide

/-- Total correctness of the nested loop from `2`, decided both ways. -/
theorem wp_nested :
    (∀ s, (ofVelvet (nested 2)).wp (fun _ t => t = false) (fun _ _ => False) s) ∧
      ¬ (ofVelvet (nested 2)).wp (fun _ t => t = true) (fun _ _ => False) true := by decide

/-! ### Velvet's own `wp False`, over a finite state -/

/-- Whether to go round again, from the state read. -/
def drainStep : Bool → ForInStep Unit
  | true => .yield ()
  | false => .done ()

/-- `while state do state := false`, with loop variable `Unit`: `Velvet.countState` over
`Bool`. -/
def drain : Prog Bool Unit :=
  Prog.repeatCont () (fun _ => Prog.vis (fun s => some (s, false)) fun b =>
    Prog.pure (drainStep b)) fun b => Prog.pure b

def drainL : Listing drain := .repeatCont (fun _ => .vis fun _ => .pure) fun _ => .pure

def drainFin : drainL.FinLoops := .repeatCont (fun _ => .vis fun _ => .pure) fun _ => .pure

instance {D : Prop} [Decidable D] {Q : Unit → Bool → Prop} [∀ a t, Decidable (Q a t)]
    {F : Unit → Bool → Prop} [∀ e t, Decidable (F e t)] {s : Bool} :
    Decidable ((ofVelvet drain).wpD D Q F s) := drainFin.decWpD

/-- **Deciding the image does not decide Velvet's `wp False`**, also over a finite state.
The image of `drain` is totally correct from every state (decided). Velvet's `wp False` fails
from `true`: its total loop rule takes `measure : Unit → Nat`, and one round asks for
`measure () < measure ()`. -/
theorem wp_false_incomplete_fin :
    (∀ s, (ofVelvet drain).wp (fun _ t => t = false) (fun _ _ => False) s) ∧
      ¬ wp False drain (fun _ _ => True) true := by
  refine ⟨by decide, ?_⟩
  intro h
  rcases h with ⟨inv, sp, h1, h2, h3, h4, h5⟩ | ⟨inv, m, h1, h2, h3⟩
  · exact h5 () true h2
  · have hp : inv (ForInStep.yield ()) false ∧ m () < m () := h1 () true h2
    exact Nat.lt_irrefl _ hp.2

end Velvet

end Composed
