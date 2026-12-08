import Composed.Decide

/-!
# Velvet programs with finite reach, decided

`Decide.lean` decides the readings of a finitary step program. This file transfers that to the
image of a Velvet program. All statements are proved.

| | |
|---|---|
| `Velvet.Listing.FinLoops w` | what a `Listing` lacks: for each loop, `DecidableEq` on its variable type and an `Act.Bound`; a type computed from `w` |
| `FinLoops.loopEnum`, `FinLoops.loop` | its value at a loop: from `Enum` instances, or from a bound with its proof |
| `FinLoops.finitary` | the listed image `ofVelvetL w` is `Act.Finitary` |
| `FinLoops.exact` | the search of the listed image is an `Act.Exact` list of the original image `ofVelvet x`; every reading of it is decided by `Act.Exact.decHalts` and the like |
| `halts_ofVelvet_iff_evalF`, `run_ofVelvet_iff_evalF`, `diverges_ofVelvet_iff_evalFin` | its parts |
| `wp_ofVelvet_iff_evalFin` | total correctness of the image, by the exact evaluator |
| `FinLoops.decWp` | Velvet's own `wp E x Q s`, where `E` holds or `x` is loop-free |
| `wp_false_incomplete_fin` | Velvet's own `wp False` is not the image's total correctness, also over a finite state |

What is decided, and what is not. With a `Listing`, its `FinLoops` and `[DecidableEq σ]`,
total correctness, partial correctness, divergence and the angelic readings of the image
`ofVelvet x` are decided, loops included. Divergence is may-divergence (some run is infinite),
and the outcome list is exact as a set (`Decide.lean`). Velvet's own `wp E` is decided where it
equals the image's `wpD E` (`Velvet.wp_iff`): at `E = True`, and for loop-free programs at any
`E`. Velvet's own `wp False` of a program with loops is not decided here: it implies the
image's total correctness (`Velvet.wp_sound`), which refutes it when the decision is negative,
but the converse fails (`wp_false_incomplete_fin`), because Velvet's measure cannot read the
state.

The hypothesis and its limits. Each loop needs a bound on the configurations
`(loop variable, state)` it reaches. Over a finite state type and a finite loop variable type
`FinLoops.loopEnum` supplies it. Velvet programs usually count in `Nat` or `Int`: then there is
no `Enum`, and `FinLoops.loop` takes a list for each start state with a proof that it is
closed under one round of the body (`Act.Bound.closed`); `DecideScale.lean` does this for
`Velvet.tosses`. The proof is by hand and per program. A loop that reaches infinitely many
configurations (`Velvet.coin` over `Nat`: it diverges with no cycle) has no bound and is not
decided.

Veil actions have no loop, and `Finite.lean` already decides their readings at any fuel
(`Veil.decWpD`, `Veil.decWpAng`, `Veil.decToTransition`) with no finiteness hypothesis on the
state; nothing is added for Veil.

The examples here are the counterparts over `Fin` of `Velvet.tosses` and `Velvet.coin`, a
nested loop, and `drain` for Velvet's own `wp False`.
-/

namespace Composed

namespace Velvet

variable {σ α β τ : Type}

/-- What a `Listing` lacks for the search without fuel: for each loop, decidable equality on
its variable type and a `Bound` on the configurations it reaches. It is a type computed from
the listing and repeats none of its data; at a leaf it is `Unit`, and under `vis` and
`pickCont` it is a function. `FinLoops.loop` and `FinLoops.loopEnum` build the value at a
loop. -/
def Listing.FinLoops {σ : Type} : {α : Type} → {x : Prog σ α} → Listing x → Type
  | _, _, .pure => Unit
  | _, _, .vis h => ∀ b, FinLoops (h b)
  | _, _, .pickCont _ _ h => ∀ a, FinLoops (h a)
  | _, _, .repeatCont (β := β) (init := init) hf hc =>
      (DecidableEq β × Act.Bound (fun b => body (ofVelvetL (hf b))) init) ×
        (∀ b, FinLoops (hf b)) × (∀ b, FinLoops (hc b))

namespace Listing.FinLoops

variable {init : β} {f : β → Prog σ (ForInStep β)} {cont : β → Prog σ α}
  {hf : ∀ b, Listing (f b)} {hc : ∀ b, Listing (cont b)}

/-- A loop with a bound on the configurations it reaches; the types may be infinite. -/
def loop [d : DecidableEq β] (bd : Act.Bound (fun b => body (ofVelvetL (hf b))) init)
    (hlf : ∀ b, (hf b).FinLoops) (hlc : ∀ b, (hc b).FinLoops) :
    (Listing.repeatCont (init := init) hf hc).FinLoops :=
  ((d, bd), hlf, hlc)

/-- A loop over a finite state type and a finite loop variable type. -/
def loopEnum [Enum σ] [Enum β] [DecidableEq β] (hlf : ∀ b, (hf b).FinLoops)
    (hlc : ∀ b, (hc b).FinLoops) : (Listing.repeatCont (init := init) hf hc).FinLoops :=
  loop .enum hlf hlc

/-- The listed image of a program with bounded loops is finitary. -/
def finitary {σ : Type} : {α : Type} → {x : Prog σ α} → {w : Listing x} → w.FinLoops →
    Act.Finitary (ofVelvetL w)
  | _, _, .pure, _ => Act.Finitary.det
  | _, _, .vis h, fl => .bind Act.Finitary.det fun b => finitary (w := h b) (fl b)
  | _, _, .pickCont _ _ h, fl =>
      .bind (.step fun _ => ⟨_, rfl⟩) fun a => finitary (w := h a) (fl a)
  | _, _, .repeatCont hf hc, fl =>
      .bind (.loop (d := fl.1.1)
        (fun b => .bind (finitary (w := hf b) (fl.2.1 b)) fun _ => Act.Finitary.det) fl.1.2)
        fun b => finitary (w := hc b) (fl.2.2 b)

variable [DecidableEq σ] {x : Prog σ α} {w : Listing x} (fw : w.FinLoops) {s : σ}

/-- **The search of the listed image is an exact list of the original image** `ofVelvet x`.
Every reading is then decided by `Act.Exact`: `fw.exact.decHalts`, `decDiverges`, `decWlp`,
`decWpD`, `decWpA`, `decToTransition`. -/
theorem exact : Act.Exact (ofVelvet x) s (Act.evalF fw.finitary s) :=
  (Act.evalF_exact fw.finitary s).congr (same_ofVelvetL w)

/-- **Velvet's own `wp` is decidable where it is the image's `wpD`** (`Velvet.wp_iff`): at
`E = True` with loops, and at any decidable `E` for a loop-free program. Velvet's `wp False`
of a program with loops is not covered (`wp_false_incomplete_fin`). -/
def decWp {E : Prop} [Decidable E] {Q : α → σ → Prop} [∀ a t, Decidable (Q a t)]
    (hx : E ∨ LoopFree x) : Decidable (wp E x Q s) :=
  haveI : Decidable ((ofVelvet x).wpD E Q (fun _ _ => E) s) := fw.exact.decWpD
  decidable_of_iff _ (wp_iff x E hx Q s).symm

end Listing.FinLoops

section image
variable [DecidableEq σ] {x : Prog σ α} {w : Listing x} (fw : w.FinLoops) {s : σ}

/-- **The image halts iff the search of the listed image never gives up.** No fuel. -/
theorem halts_ofVelvet_iff_evalF : (ofVelvet x).Halts s ↔ none ∉ Act.evalF fw.finitary s :=
  fw.exact.halts.symm

/-- **The outcomes of the image are those the search of the listed image lists.** -/
theorem run_ofVelvet_iff_evalF {o : Out σ Unit α} :
    (ofVelvet x).Run s o ↔ some o ∈ Act.evalF fw.finitary s :=
  fw.exact.run.symm

/-- **The image diverges iff the exact evaluator returns `none`.** -/
theorem diverges_ofVelvet_iff_evalFin :
    (ofVelvet x).Diverges s ↔ Act.evalFin fw.finitary s = none :=
  fw.exact.collect_eq_none.symm

/-- **Total correctness of the image by the exact evaluator**: it returns a list, and every
outcome in the list satisfies the postcondition. -/
theorem wp_ofVelvet_iff_evalFin {Q : α → σ → Prop} {F : Unit → σ → Prop} :
    (ofVelvet x).wp Q F s ↔
      ∃ l, Act.evalFin fw.finitary s = some l ∧ ∀ o, o ∈ l → o.post Q F :=
  fw.exact.wp_iff

end image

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
  .loopEnum (fun k => match k with
    | ⟨0, _⟩ => ()
    | ⟨_ + 1, _⟩ => fun _ _ => ()) fun _ => ()

instance {s : Fin 3} : Decidable ((ofVelvet tossesF).Halts s) := tossesFin.exact.decHalts

instance {D : Prop} [Decidable D] {Q : Unit → Fin 3 → Prop} [∀ a t, Decidable (Q a t)]
    {F : Unit → Fin 3 → Prop} [∀ e t, Decidable (F e t)] {s : Fin 3} :
    Decidable ((ofVelvet tossesF).wpD D Q F s) := tossesFin.exact.decWpD

/-- The search, with no fuel. The four runs end in three configurations, and the list has one
outcome for each. -/
theorem evalFin_tossesF : Act.evalFin tossesFin.finitary 0 =
    some [.ok () 2, .ok () 1, .ok () 0] := by decide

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
  .loopEnum (fun _ b => match b with
    | true => ()
    | false => fun _ => ()) fun _ => ()

instance {s : Fin 2} : Decidable ((ofVelvet coinF).Diverges s) := coinFin.exact.decDiverges

instance {E : Prop} [Decidable E] {Q : Unit → Fin 2 → Prop} [∀ a t, Decidable (Q a t)]
    {F : Unit → Fin 2 → Prop} [∀ e t, Decidable (F e t)] {s : Fin 2} :
    Decidable ((ofVelvet coinF).wpD E Q F s) := coinFin.exact.decWpD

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
  .loopEnum (fun k => match k with
    | ⟨0, _⟩ => ()
    | ⟨1, _⟩ => fun _ => ()
    | ⟨_ + 2, _⟩ => .loopEnum (fun _ _ => ()) fun _ => ()) fun _ => ()

instance {i : Fin 3} {s : Bool} : Decidable ((ofVelvet (nested i)).Halts s) :=
  (nestedFin i).exact.decHalts

instance {i : Fin 3} {D : Prop} [Decidable D] {Q : Unit → Bool → Prop}
    [∀ a t, Decidable (Q a t)] {F : Unit → Bool → Prop} [∀ e t, Decidable (F e t)] {s : Bool} :
    Decidable ((ofVelvet (nested i)).wpD D Q F s) := (nestedFin i).exact.decWpD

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

def drainFin : drainL.FinLoops := .loopEnum (fun _ _ => ()) fun _ => ()

instance {D : Prop} [Decidable D] {Q : Unit → Bool → Prop} [∀ a t, Decidable (Q a t)]
    {F : Unit → Bool → Prop} [∀ e t, Decidable (F e t)] {s : Bool} :
    Decidable ((ofVelvet drain).wpD D Q F s) := drainFin.exact.decWpD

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
