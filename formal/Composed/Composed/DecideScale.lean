import Composed.DecideVelvet

/-!
# The search on larger graphs, and on a program over `Nat`

Examples for `Decide.lean` and `DecideVelvet.lean`. Each is decided by `decide`; the larger
ones by `decide +kernel`, which has the kernel evaluate the `Decidable` instance and adds no
axiom. `native_decide` is not used. All statements are proved.

| | |
|---|---|
| `halts_walk16`, `evalFin_walk16` | an acyclic graph, two branches a round, 17 values of the loop variable (33 configurations, `2 ^ 16` runs): halts |
| `diverges_round17`, `evalFin_round17` | a cycle of 18 configurations, two branches a round: diverges |
| `halts_walk49`, `diverges_round199` | the same with 99 and with 200 configurations |
| `halts_tosses_decided`, `wp_tosses_decided` | `Velvet.tosses`, with state and loop variable in `Nat`, by a bound on its reach |

Measurements (Lean 4.36, one core, kernel check of one theorem). The search that unfolded a
loop to depth `|α × σ|` visits every path: `2 ^ 16` leaves for `walk 16`, and `2 ^ 18` for
`round 17`, where no path ends before the depth. The graph search takes 1.0 s for `walk 16`
and 0.2 s for `round 17`. For `walk n` with 25, 51, 101 and 199 configurations it takes 0.5 s,
2.1 s, 8.6 s and 41 s, and for `round n` with 50, 100 and 200 configurations 0.8 s, 2.4 s and
8.9 s. The growth is quadratic, from membership in lists, and the constant is that of
reduction in the kernel. These are small models, and this is not a model checker.
-/

namespace Composed

namespace Velvet

/-! ## A halting graph with two branches at each round -/

/-- One step forward, at most to `n`. -/
def fwd {n : Nat} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨min (i.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

/-- One round of `walk`: while below `n`, pick a `Bool`, store it, and go one step forward. -/
def walkStep {n : Nat} (i : Fin (n + 1)) : Bool → Prog Bool (ForInStep (Fin (n + 1)))
  | true => Prog.pickCont Bool (fun _ => True) fun b =>
      Prog.vis (fun _ => some ((), b)) fun _ => Prog.pure (ForInStep.yield (fwd i))
  | false => Prog.pure (ForInStep.done i)

/-- Walk from `0` to `n`, with a coin tossed into the state at each step. The loop has
`2 ^ n` runs through `2 * n + 1` configurations: the start, and `(i, b)` for `0 < i ≤ n`. The
graph is acyclic, with two edges out of each configuration below `n`. -/
def walk (n : Nat) : Prog Bool Unit :=
  Prog.repeatCont (0 : Fin (n + 1)) (fun i => walkStep i (decide (i.val < n))) fun _ =>
    Prog.pure ()

def walkStepL {n : Nat} (i : Fin (n + 1)) : (go : Bool) → Listing (walkStep i go)
  | true => Listing.pick fun _ => .vis fun _ => .pure
  | false => .pure

def walkL (n : Nat) : Listing (walk n) := .repeatCont (fun i => walkStepL i _) fun _ => .pure

def walkStepFin {n : Nat} (i : Fin (n + 1)) : (go : Bool) → (walkStepL i go).FinLoops
  | true => fun _ _ => ()
  | false => ()

def walkFin (n : Nat) : (walkL n).FinLoops := .loopEnum (fun i => walkStepFin i _) fun _ => ()

instance {n : Nat} {s : Bool} : Decidable ((ofVelvet (walk n)).Halts s) :=
  (walkFin n).exact.decHalts

/-- **17 values of the loop variable, two branches a round, `2 ^ 16` runs: decided.** The
search visits 33 configurations. -/
theorem halts_walk16 : (ofVelvet (walk 16)).Halts false := by decide +kernel

/-- The exact evaluator returns the two outcomes, one for each configuration at `16`. -/
theorem evalFin_walk16 : Act.evalFin (walkFin 16).finitary false =
    some [.ok () true, .ok () false] := by decide +kernel

/-- **99 configurations and `2 ^ 49` runs: decided.** -/
theorem halts_walk49 : (ofVelvet (walk 49)).Halts false := by decide +kernel

/-! ## A cycle with two branches at each round -/

/-- Go round `Fin (n + 1)` for ever, in steps of one or two. -/
def round (n : Nat) : Prog Unit Unit :=
  Prog.repeatCont (0 : Fin (n + 1))
    (fun i => Prog.pickCont Bool (fun _ => True) fun b =>
      Prog.pure (ForInStep.yield (i + if b then 2 else 1))) fun _ => Prog.pure ()

def roundL (n : Nat) : Listing (round n) :=
  .repeatCont (fun _ => Listing.pick fun _ => .pure) fun _ => .pure

def roundFin (n : Nat) : (roundL n).FinLoops := .loopEnum (fun _ _ => ()) fun _ => ()

instance {n : Nat} : Decidable ((ofVelvet (round n)).Diverges ()) :=
  (roundFin n).exact.decDiverges

/-- **18 configurations on a cycle, two branches a round: divergence decided.** -/
theorem diverges_round17 : (ofVelvet (round 17)).Diverges () := by decide +kernel

/-- The exact evaluator returns `none`. -/
theorem evalFin_round17 : Act.evalFin (roundFin 17).finitary () = none := by decide +kernel

/-- **200 configurations on a cycle: divergence decided**, by reduction in the kernel. -/
theorem diverges_round199 : (ofVelvet (round 199)).Diverges () := by decide +kernel

/-! ## Finite reach over an infinite state type -/

/-- The configurations that `tosses` (`Finite.lean`, state and loop variable in `Nat`) reaches
from state `s`: `(k, s + j)` with `k + j ≤ 2`. -/
def tossesCs (s : Nat) : List (Nat × Nat) :=
  [(2, s), (1, s), (1, s + 1), (0, s), (0, s + 1), (0, s + 2)]

/-- One round of `tosses` counts down and adds at most one to the state. -/
theorem tossBody_next {a t a' t' : Nat}
    (hn : Act.Next (fun b => body (ofVelvetL (tossBodyL b))) (a, t) (a', t')) :
    a = a' + 1 ∧ (t' = t ∨ t' = t + 1) := by
  cases a with
  | zero =>
    have h : some (Out.ok (Sum.inl a') t') ∈
        [some (Out.ok (Sum.inr 0) t : Out Nat Unit (Nat ⊕ Nat))] :=
      (run_body_iff_eval (tossBodyL 0) .pure).1 hn
    simp at h
  | succ k =>
    have h : some (Out.ok (Sum.inl a') t') ∈
        [some (Out.ok (Sum.inl k) (t + 0) : Out Nat Unit (Nat ⊕ Nat)),
          some (Out.ok (Sum.inl k) (t + 1))] :=
      (run_body_iff_eval (tossBodyL (k + 1)) (.pickCont fun _ => .vis fun _ => .pure)).1 hn
    simp at h
    omega

/-- The witness for `tosses`: `tossesCs s` holds the start and is closed under one round. -/
def tossesBound : tossesL.FinLoops :=
  .loop (.closed tossesCs (fun _ => List.mem_cons_self ..) (by
    intro s c c' hc hn
    obtain ⟨a, t⟩ := c
    obtain ⟨a', t'⟩ := c'
    have h := tossBody_next hn
    simp only [tossesCs, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hc ⊢
    omega)) (fun k => match k with
      | 0 => ()
      | _ + 1 => fun _ _ => ()) fun _ => ()

instance {s : Nat} : Decidable ((ofVelvet tosses).Halts s) := tossesBound.exact.decHalts

instance {D : Prop} [Decidable D] {Q : Unit → Nat → Prop} [∀ a t, Decidable (Q a t)]
    {F : Unit → Nat → Prop} [∀ e t, Decidable (F e t)] {s : Nat} :
    Decidable ((ofVelvet tosses).wpD D Q F s) := tossesBound.exact.decWpD

/-- **`tosses` over `Nat` halts: decided**, from two starts. `Velvet.halts_tosses` names
fuel 3; here the bound is the list `tossesCs`. -/
theorem halts_tosses_decided : (ofVelvet tosses).Halts 0 ∧ (ofVelvet tosses).Halts 40 := by
  decide

/-- Total correctness of `tosses` over `Nat`, decided both ways. -/
theorem wp_tosses_decided :
    (ofVelvet tosses).wp (fun _ t => t ≤ 2) (fun _ _ => False) 0 ∧
      ¬ (ofVelvet tosses).wp (fun _ t => t ≤ 1) (fun _ _ => False) 0 := by decide

end Velvet

end Composed
