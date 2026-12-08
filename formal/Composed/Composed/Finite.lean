import Composed.Act
import Composed.Velvet
import Composed.Veil

/-!
# Finite models are evaluable

`Act.eval` gives up at a choice over a predicate (`Dom.pred`), and the images of Velvet and
Veil programs choose that way at every `pickCont`. A decidable predicate over a finite type
has the same candidates as a list (`Dom.ofPred`), a step with the same candidates has the
same runs (`Act.Same`), and every reading is a function of `Run` and `Halts`. So a program
whose choices all have a listing has a `Listed` image with the same readings, and `eval`
decides them. All statements below are proved.

| | |
|---|---|
| `Dom.mem_ofPred` | the list `Dom.ofPred p` has the candidates of `.pred p` |
| `Act.Same.bind`, `Act.Same.loop`, `Act.same_pick` | `Same` is a congruence; equal candidates give `Same` picks |
| `Act.Same.wpD`, `.wlp`, `.wpA`, `.toTransition` | `Same` programs have the same readings |
| `Act.eval_stable` | a search that never gave up returns the same list with more fuel |
| `Act.halts_iff_eval` | a listed program halts iff the search with some fuel never gives up |
| `Act.wp_iff_exists_eval`, `Act.wlp_iff_forall_eval`, `Act.wpA_iff_eval` | the readings of a listed program, by `eval` |
| `Act.eval_noLoop` | a listed program without loops: the search never gives up, at any fuel |
| `Velvet.same_ofVelvetL`, `Velvet.listed_ofVelvetL` | the listed image of a Velvet program with a `Listing` |
| `Velvet.wp_iff_eval`, `Velvet.wp_iff_eval_loopFree`, `Velvet.wp_true_iff_eval`, `Velvet.wp_false_eval` | Velvet's `wp`, by `eval` |
| `Veil.same_ofVeilL`, `Veil.eval_fuel` | the listed image of a Veil action; its `eval` does not depend on fuel |
| `Veil.wpD_iff_eval`, `Veil.wpAng_iff_eval`, `Veil.toTransition_iff_eval` | Veil's readings, by `eval` at any fuel |
| `Velvet.no_listing_pickThenCount` | a choice over all of `Nat` has no listing |

What is not claimed: `eval` does not decide divergence of a listed program with loops
(`Act.diverges_iff_eval` quantifies over all fuel), and for a Velvet program with loops at
`E = False` only one direction holds (`Velvet.wp_false_eval`), since Velvet's loop rule is
incomplete there (`Velvet.wp_false_incomplete_state`, which has no `pickCont`).
-/

namespace Composed

/-- A type with all its elements in a list. Duplicates are allowed. -/
class Enum (τ : Type) where
  /-- The elements. -/
  elems : List τ
  /-- Every element is listed. -/
  complete : ∀ x : τ, x ∈ elems

namespace Enum

variable {τ υ : Type}

instance : Enum Unit := ⟨[()], fun _ => List.mem_singleton.2 rfl⟩

instance : Enum Bool := ⟨[false, true], fun b => by cases b <;> simp⟩

instance {n : Nat} : Enum (Fin n) := ⟨List.finRange n, fun i => List.mem_finRange i⟩

instance [Enum τ] : Enum (Option τ) :=
  ⟨none :: (elems : List τ).map some, fun x => by cases x <;> simp [complete]⟩

instance [Enum τ] [Enum υ] : Enum (τ × υ) :=
  ⟨(elems : List τ).flatMap fun a => (elems : List υ).map fun b => (a, b), fun x =>
    List.mem_flatMap.2 ⟨x.1, complete x.1, List.mem_map.2 ⟨x.2, complete x.2, rfl⟩⟩⟩

instance [Enum τ] [Enum υ] : Enum (τ ⊕ υ) :=
  ⟨(elems : List τ).map Sum.inl ++ (elems : List υ).map Sum.inr, fun x => by
    cases x <;> simp [complete]⟩

end Enum

/-- The candidates of a decidable predicate over a finite type, as a list. -/
def Dom.ofPred {τ : Type} (p : τ → Prop) [DecidablePred p] [Enum τ] : Dom τ :=
  .list ((Enum.elems : List τ).filter fun x => decide (p x))

/-- `Dom.ofPred p` has the candidates of `Dom.pred p`. -/
theorem Dom.mem_ofPred {τ : Type} {p : τ → Prop} [DecidablePred p] [Enum τ] {x : τ} :
    (Dom.ofPred p).Mem x ↔ p x := by
  show x ∈ (Enum.elems : List τ).filter (fun x => decide (p x)) ↔ p x
  rw [List.mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨Enum.complete x, decide_eq_true h⟩⟩

namespace Act

variable {σ ε α β : Type}

/-! ## Programs with the same runs -/

/-- `x` and `y` have the same outcomes and halt from the same states. Every reading in
`Act.lean` is defined from `Run` and `Halts`, so `Same` programs have the same readings.
`Halts` does not follow from `Run`: `diverge` and an empty choice both have no outcome. -/
def Same (x y : Act σ ε α) : Prop :=
  ∀ s, (∀ o, x.Run s o ↔ y.Run s o) ∧ (x.Halts s ↔ y.Halts s)

namespace Same

theorem refl (x : Act σ ε α) : Same x x := fun _ => ⟨fun _ => Iff.rfl, Iff.rfl⟩

theorem symm {x y : Act σ ε α} (h : Same x y) : Same y x :=
  fun s => ⟨fun o => ((h s).1 o).symm, (h s).2.symm⟩

theorem trans {x y z : Act σ ε α} (h : Same x y) (h' : Same y z) : Same x z :=
  fun s => ⟨fun o => ((h s).1 o).trans ((h' s).1 o), (h s).2.trans (h' s).2⟩

section readings
variable {x y : Act σ ε α} {Q : α → σ → Prop} {E : ε → σ → Prop} {s : σ}

theorem run (h : Same x y) {o : Out σ ε α} : x.Run s o ↔ y.Run s o := (h s).1 o

theorem halts (h : Same x y) : x.Halts s ↔ y.Halts s := (h s).2

theorem diverges (h : Same x y) : x.Diverges s ↔ y.Diverges s := not_congr h.halts

theorem wlp (h : Same x y) : x.wlp Q E s ↔ y.wlp Q E s :=
  ⟨fun hw o ho => hw o (h.run.2 ho), fun hw o ho => hw o (h.run.1 ho)⟩

/-- `Same` programs have the same demonic precondition, at any divergence postcondition. -/
theorem wpD (h : Same x y) {D : Prop} : x.wpD D Q E s ↔ y.wpD D Q E s :=
  ⟨fun hw => ⟨hw.1.imp_right h.halts.1, h.wlp.1 hw.2⟩,
   fun hw => ⟨hw.1.imp_right h.halts.2, h.wlp.2 hw.2⟩⟩

theorem wp (h : Same x y) : x.wp Q E s ↔ y.wp Q E s := h.wpD

theorem wpA (h : Same x y) : x.wpA Q E s ↔ y.wpA Q E s :=
  ⟨fun ⟨o, ho, hp⟩ => ⟨o, h.run.1 ho, hp⟩, fun ⟨o, ho, hp⟩ => ⟨o, h.run.2 ho, hp⟩⟩

theorem toTransition (h : Same x y) {s' : σ} : x.toTransition s s' ↔ y.toTransition s s' :=
  ⟨fun ⟨a, ha⟩ => ⟨a, h.run.1 ha⟩, fun ⟨a, ha⟩ => ⟨a, h.run.2 ha⟩⟩

theorem errs (h : Same x y) : x.Errs s ↔ y.Errs s :=
  ⟨fun ⟨e, s', he⟩ => ⟨e, s', h.run.1 he⟩, fun ⟨e, s', he⟩ => ⟨e, s', h.run.2 he⟩⟩

end readings

/-- Steps with the same candidates in every state. -/
theorem step {f g : σ → Dom (Out σ ε α)} (h : ∀ s o, (f s).Mem o ↔ (g s).Mem o) :
    Same (Act.step f) (Act.step g) :=
  fun s => ⟨fun o => run_step.trans ((h s o).trans run_step.symm),
    ⟨fun _ => Halts.step, fun _ => Halts.step⟩⟩

/-- `Same` is a congruence for `bind`. -/
theorem bind {x y : Act σ ε α} {f g : α → Act σ ε β} (hx : Same x y)
    (hf : ∀ a, Same (f a) (g a)) : Same (Act.bind x f) (Act.bind y g) := by
  intro s
  constructor
  · intro o
    rw [run_bind, run_bind]
    constructor
    · intro h
      rcases h with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
      · exact Or.inl ⟨a, s', hx.run.1 h1, (hf a).run.1 h2⟩
      · exact Or.inr ⟨e, s', hx.run.1 h1, h2⟩
    · intro h
      rcases h with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
      · exact Or.inl ⟨a, s', hx.run.2 h1, (hf a).run.2 h2⟩
      · exact Or.inr ⟨e, s', hx.run.2 h1, h2⟩
  · rw [halts_bind, halts_bind]
    exact ⟨fun h => ⟨hx.halts.1 h.1, fun a s' hr => (hf a).halts.1 (h.2 a s' (hx.run.2 hr))⟩,
      fun h => ⟨hx.halts.2 h.1, fun a s' hr => (hf a).halts.2 (h.2 a s' (hx.run.1 hr))⟩⟩

end Same

private theorem run_loop_le_aux : ∀ {α : Type} {x : Act σ ε α} {s : σ} {o : Out σ ε α},
    x.Run s o →
    ∀ {γ : Type} (k k' : γ → Act σ ε (γ ⊕ α)),
      (∀ a s o, (k a).Run s o → (k' a).Run s o) →
      ∀ a, (x = Act.loop k a ∨ x = Act.bind (k a) (again k)) →
        (Act.bind (k' a) (again k')).Run s o := by
  intro α x s o h
  induction h with
  | step h =>
    intro γ k k' _ a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
  | @bindOk _ _ _ _ _ s' r _ hx hf ihx ihf =>
    intro γ k k' hk a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      refine Run.bindOk (hk _ _ _ hx) ?_
      cases r with
      | inl a' => exact Run.loop (ihf _ k' hk a' (Or.inl rfl))
      | inr b => exact hf
  | bindErr hx ihx =>
    intro γ k k' hk a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      exact Run.bindErr (hk _ _ _ hx)
  | loop h ih =>
    intro γ k k' hk a heq
    rcases heq with heq | heq
    · cases heq
      exact ih _ k' hk _ (Or.inr rfl)
    · cases heq

private theorem halts_loop_le_aux : ∀ {α : Type} {x : Act σ ε α} {s : σ}, x.Halts s →
    ∀ {γ : Type} (k k' : γ → Act σ ε (γ ⊕ α)),
      (∀ a s, (k a).Halts s → (k' a).Halts s) →
      (∀ a s o, (k' a).Run s o → (k a).Run s o) →
      ∀ a, (x = Act.loop k a ∨ x = Act.bind (k a) (again k)) →
        (Act.bind (k' a) (again k')).Halts s := by
  intro α x s h
  induction h with
  | step =>
    intro γ k k' _ _ a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
  | bind hx hf ihx ihf =>
    intro γ k k' hh hr a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      refine Halts.bind (hh _ _ hx) ?_
      intro r s' hr'
      cases r with
      | inl a' =>
        exact Halts.loop (ihf (Sum.inl a') s' (hr _ _ _ hr') _ k' hh hr a' (Or.inl rfl))
      | inr b => exact Halts.step
  | loop h ih =>
    intro γ k k' hh hr a heq
    rcases heq with heq | heq
    · cases heq
      exact ih _ k' hh hr _ (Or.inr rfl)
    · cases heq

/-- `Same` is a congruence for `loop`: loops with pointwise `Same` bodies are `Same`. -/
theorem Same.loop {k k' : α → Act σ ε (α ⊕ β)} (hk : ∀ a, Same (k a) (k' a)) (a : α) :
    Same (Act.loop k a) (Act.loop k' a) := by
  intro s
  refine ⟨fun o => ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Run.loop (run_loop_le_aux h k k' (fun a _ _ => (hk a).run.1) a (Or.inl rfl))
  · exact Run.loop (run_loop_le_aux h k' k (fun a _ _ => (hk a).run.2) a (Or.inl rfl))
  · exact Halts.loop (halts_loop_le_aux h k k' (fun a _ => (hk a).halts.1)
      (fun a _ _ => (hk a).run.2) a (Or.inl rfl))
  · exact Halts.loop (halts_loop_le_aux h k' k (fun a _ => (hk a).halts.2)
      (fun a _ _ => (hk a).run.1) a (Or.inl rfl))

/-- Choices with the same candidates are `Same`. -/
theorem same_pick {d d' : Dom α} (h : ∀ x, d.Mem x ↔ d'.Mem x) :
    Same (Act.pick d : Act σ ε α) (Act.pick d') :=
  fun _ => ⟨fun _ => ⟨fun hr => by
        obtain ⟨x, hx, ho⟩ := run_pick.1 hr
        exact run_pick.2 ⟨x, (h x).1 hx, ho⟩,
      fun hr => by
        obtain ⟨x, hx, ho⟩ := run_pick.1 hr
        exact run_pick.2 ⟨x, (h x).2 hx, ho⟩⟩,
    ⟨fun _ => Halts.step, fun _ => Halts.step⟩⟩

/-- **A decidable choice over a finite type is a list choice.** -/
theorem same_pick_ofPred {p : α → Prop} [DecidablePred p] [Enum α] :
    Same (Act.pick (.pred p) : Act σ ε α) (Act.pick (Dom.ofPred p)) :=
  same_pick (d := .pred p) (d' := Dom.ofPred p) fun _ => (Dom.mem_ofPred (p := p)).symm

theorem listed_pick_ofPred {p : α → Prop} [DecidablePred p] [Enum α] :
    (Act.pick (Dom.ofPred p) : Act σ ε α).Listed := listed_pick

/-! ## The search stabilises -/

/-- A continued search gives up where the first search did, or after one of its results. -/
theorem none_mem_flatMap_evalK {l : List (Option (Out σ ε α))}
    {k : α → σ → List (Option (Out σ ε β))} :
    none ∈ l.flatMap (evalK k) ↔
      none ∈ l ∨ ∃ a s', some (.ok a s') ∈ l ∧ none ∈ k a s' := by
  constructor
  · intro h
    obtain ⟨y, hy, hny⟩ := List.mem_flatMap.1 h
    cases y with
    | none => exact Or.inl hy
    | some o1 =>
      cases o1 with
      | ok a s' => exact Or.inr ⟨a, s', hy, hny⟩
      | err e s' =>
        have h1 : none ∈ [some (Out.err e s' : Out σ ε β)] := hny
        have h2 := List.mem_singleton.1 h1
        cases h2
  · intro h
    rcases h with hy | ⟨a, s', hy, hk⟩
    · have h0 : (none : Option (Out σ ε β)) ∈ [(none : Option (Out σ ε β))] :=
        List.mem_singleton.2 rfl
      exact List.mem_flatMap.2 ⟨none, hy, h0⟩
    · exact List.mem_flatMap.2 ⟨some (.ok a s'), hy, hk⟩

theorem flatMap_evalK_congr {k k' : α → σ → List (Option (Out σ ε β))} :
    ∀ {l : List (Option (Out σ ε α))},
      (∀ a s', some (.ok a s') ∈ l → k' a s' = k a s') →
      l.flatMap (evalK k') = l.flatMap (evalK k) := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons y l ih =>
    intro h
    rw [List.flatMap_cons, List.flatMap_cons,
      ih (fun a s' hm => h a s' (List.mem_cons_of_mem _ hm))]
    have hy : evalK k' y = evalK k y := by
      cases y with
      | none => rfl
      | some o =>
        cases o with
        | ok a s' => exact h a s' (List.mem_cons_self ..)
        | err e s' => rfl
    rw [hy]

theorem evalLoop_stable {body body' : α → σ → List (Option (Out σ ε (α ⊕ β)))}
    (hb : ∀ a s, none ∉ body a s → body' a s = body a s) :
    ∀ (n m : Nat), n ≤ m → ∀ (a : α) (s : σ),
      none ∉ evalLoop body n a s → evalLoop body' m a s = evalLoop body n a s := by
  intro n
  induction n with
  | zero =>
    intro m _ a s h
    exact False.elim (h (List.mem_singleton.2 rfl))
  | succ n ih =>
    intro m hm a s h
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero n)
    | succ m =>
      have h1 : none ∉ (body a s).flatMap (evalK (evalAgain (evalLoop body n))) := h
      show (body' a s).flatMap (evalK (evalAgain (evalLoop body' m))) =
        (body a s).flatMap (evalK (evalAgain (evalLoop body n)))
      rw [hb a s (fun hn => h1 (none_mem_flatMap_evalK.2 (Or.inl hn)))]
      refine flatMap_evalK_congr ?_
      intro r s' hr
      cases r with
      | inl a' =>
        exact ih m (Nat.le_of_succ_le_succ hm) a' s'
          (fun hn => h1 (none_mem_flatMap_evalK.2 (Or.inr ⟨_, s', hr, hn⟩)))
      | inr b => rfl

/-- **The search stabilises.** Once a search never gave up, more fuel returns the same list. -/
theorem eval_stable {n m : Nat} (hnm : n ≤ m) :
    ∀ {α : Type} (x : Act σ ε α) (s : σ), none ∉ eval n x s → eval m x s = eval n x s := by
  intro α x
  induction x with
  | step f =>
    intro s _
    rfl
  | bind x f ihx ihf =>
    intro s h
    have h1 : none ∉ (eval n x s).flatMap (evalK fun a s' => eval n (f a) s') := h
    show (eval m x s).flatMap (evalK fun a s' => eval m (f a) s') =
      (eval n x s).flatMap (evalK fun a s' => eval n (f a) s')
    rw [ihx s (fun hn => h1 (none_mem_flatMap_evalK.2 (Or.inl hn)))]
    refine flatMap_evalK_congr ?_
    intro a s' hr
    exact ihf a s' (fun hn => h1 (none_mem_flatMap_evalK.2 (Or.inr ⟨a, s', hr, hn⟩)))
  | loop k a ih =>
    intro s h
    exact evalLoop_stable (fun a s hn => ih a s hn) n m hnm a s h

/-! ## Listed programs: halting is found with some fuel -/

theorem none_not_mem_enum_list {τ : Type} {xs : List τ} : none ∉ (Dom.list xs).enum := by
  intro h
  have h1 : none ∈ xs.map some := h
  obtain ⟨_, _, he⟩ := List.mem_map.1 h1
  cases he

private theorem exists_fuel {ι : Type} (P : Nat → ι → Prop)
    (hmono : ∀ n m y, n ≤ m → P n y → P m y) :
    ∀ l : List ι, (∀ y, y ∈ l → ∃ n, P n y) → ∃ n, ∀ y, y ∈ l → P n y := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨0, fun _ hy => nomatch hy⟩
  | cons z l ih =>
    intro h
    obtain ⟨n1, h1⟩ := h z (List.mem_cons_self ..)
    obtain ⟨n2, h2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨max n1 n2, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with hyz | hyl
    · subst hyz
      exact hmono n1 _ _ (Nat.le_max_left n1 n2) h1
    · exact hmono n2 _ _ (Nat.le_max_right n1 n2) (h2 y hyl)

/-- **Termination is found.** If a listed program halts, the search with some fuel never
gives up. A listed program branches finitely, so one fuel serves all branches (König). -/
theorem eval_halts : ∀ {α : Type} {x : Act σ ε α} {s : σ},
    x.Halts s → x.Listed → ∃ n, none ∉ eval n x s := by
  intro α x s h
  induction h with
  | @step _ f s =>
    intro hfin
    have hfin' : ∀ s, ∃ xs, f s = Dom.list xs := hfin
    obtain ⟨xs, hxs⟩ := hfin' s
    refine ⟨0, ?_⟩
    show none ∉ (f s).enum
    rw [hxs]
    exact none_not_mem_enum_list
  | @bind _ _ x f s hx hf ihx ihf =>
    intro hfin
    have hfin' : x.Listed ∧ ∀ a, (f a).Listed := hfin
    obtain ⟨n1, h1⟩ := ihx hfin'.1
    have hmono : ∀ n m (y : Option (Out σ ε _)), n ≤ m →
        none ∉ evalK (fun a s' => eval n (f a) s') y →
        none ∉ evalK (fun a s' => eval m (f a) s') y := by
      intro n m y hnm hy
      cases y with
      | none => exact hy
      | some o =>
        cases o with
        | err e s' => exact hy
        | ok a s' =>
          have hy' : none ∉ eval n (f a) s' := hy
          show none ∉ eval m (f a) s'
          rw [eval_stable hnm (f a) s' hy']
          exact hy'
    obtain ⟨n2, h2⟩ := exists_fuel
      (fun n y => none ∉ evalK (fun a s' => eval n (f a) s') y) hmono (eval n1 x s) (by
        intro y hy
        cases y with
        | none => exact absurd hy h1
        | some o =>
          cases o with
          | err e s' =>
            refine ⟨0, fun hn => ?_⟩
            have h3 : none ∈ [some (Out.err e s' : Out σ ε _)] := hn
            have h4 := List.mem_singleton.1 h3
            cases h4
          | ok a s' => exact ihf a s' (eval_sound hy) (hfin'.2 a))
    refine ⟨max n1 n2, ?_⟩
    show none ∉ (eval (max n1 n2) x s).flatMap (evalK fun a s' => eval (max n1 n2) (f a) s')
    rw [eval_stable (Nat.le_max_left n1 n2) x s h1]
    intro hmem
    obtain ⟨y, hy, hny⟩ := List.mem_flatMap.1 hmem
    exact hmono n2 _ y (Nat.le_max_right n1 n2) (h2 y hy) hny
  | @loop _ _ k a s h ih =>
    intro hfin
    have hfin' : ∀ a, (k a).Listed := hfin
    have hb : (Act.bind (k a) (again k)).Listed := by
      have hr : ∀ r, (again k r).Listed := by
        intro r
        cases r with
        | inl a' => exact hfin
        | inr b => exact fun s => ⟨[Out.ok b s], rfl⟩
      exact ⟨hfin' a, hr⟩
    obtain ⟨n, hn⟩ := ih hb
    have hfun : (fun r s' => eval n (again k r) s') =
        evalAgain (evalLoop (fun a s => eval n (k a) s) n) := by
      funext r s'
      cases r with
      | inl a' => rfl
      | inr b => rfl
    have hn' : none ∉ evalLoop (fun a s => eval n (k a) s) (n + 1) a s := by
      show none ∉ (eval n (k a) s).flatMap
        (evalK (evalAgain (evalLoop (fun a s => eval n (k a) s) n)))
      rw [← hfun]
      exact hn
    refine ⟨n + 1, ?_⟩
    show none ∉ evalLoop (fun a s => eval (n + 1) (k a) s) (n + 1) a s
    rw [evalLoop_stable (fun a s h => eval_stable (Nat.le_succ n) (k a) s h) (n + 1) (n + 1)
      (Nat.le_refl _) a s hn']
    exact hn'

section listed
variable {x : Act σ ε α} {Q : α → σ → Prop} {E : ε → σ → Prop} {s : σ}

/-- **A listed program halts iff the search with some fuel never gives up.** The search then
lists exactly its outcomes (`eval_exact`), and so does every search with more fuel
(`eval_stable`). -/
theorem halts_iff_eval (hx : x.Listed) : x.Halts s ↔ ∃ n, none ∉ eval n x s :=
  ⟨fun h => eval_halts h hx, fun ⟨_, h⟩ => halts_of_eval h⟩

/-- A listed program diverges iff the search gives up with every fuel. This is not a
decision procedure. -/
theorem diverges_iff_eval (hx : x.Listed) : x.Diverges s ↔ ∀ n, none ∈ eval n x s := by
  constructor
  · intro h n
    exact Classical.byContradiction fun hn => h (halts_of_eval hn)
  · intro h hh
    obtain ⟨n, hn⟩ := eval_halts hh hx
    exact hn (h n)

/-- After a search that never gave up, the demonic precondition is a check of the listed
outcomes, at any divergence postcondition; `wp_iff_eval` is the case `D = False`. -/
theorem wpD_iff_eval {n : Nat} (h : none ∉ eval n x s) {D : Prop} :
    x.wpD D Q E s ↔ ∀ o, some o ∈ eval n x s → o.post Q E :=
  ⟨fun hw o ho => hw.2 o (eval_sound ho),
   fun hl => ⟨Or.inr (halts_of_eval h), fun o ho => hl o ((eval_exact h o).2 ho)⟩⟩

/-- **Total correctness of a listed program is decided by `eval` with some fuel**: `wp` holds
iff some search never gives up and all its outcomes satisfy the postcondition. -/
theorem wp_iff_exists_eval (hx : x.Listed) :
    x.wp Q E s ↔ ∃ n, none ∉ eval n x s ∧ ∀ o, some o ∈ eval n x s → o.post Q E := by
  constructor
  · intro hw
    obtain ⟨n, hn⟩ := eval_halts (wp_halts hw) hx
    exact ⟨n, hn, (wp_iff_eval hn).1 hw⟩
  · intro h
    obtain ⟨n, hn, hl⟩ := h
    exact (wp_iff_eval hn).2 hl

/-- **Partial correctness of a listed program**: `wlp` holds iff every outcome found with any
fuel satisfies the postcondition. One fuel suffices when the search never gave up
(`wpD_iff_eval`); a listed program that diverges needs them all. -/
theorem wlp_iff_forall_eval (hx : x.Listed) :
    x.wlp Q E s ↔ ∀ n o, some o ∈ eval n x s → o.post Q E := by
  constructor
  · intro hw _ o ho
    exact hw o (eval_sound ho)
  · intro h o ho
    obtain ⟨n, hn⟩ := eval_complete ho hx
    exact h n o hn

/-- A found outcome that satisfies the postcondition proves the angelic precondition, for any
program and any fuel. -/
theorem wpA_of_eval {n : Nat} {o : Out σ ε α} (ho : some o ∈ eval n x s) (hp : o.post Q E) :
    x.wpA Q E s := ⟨o, eval_sound ho, hp⟩

/-- **The angelic precondition of a listed program is found by `eval` with some fuel.** The
program need not halt. -/
theorem wpA_iff_eval (hx : x.Listed) :
    x.wpA Q E s ↔ ∃ n o, some o ∈ eval n x s ∧ o.post Q E := by
  constructor
  · intro h
    obtain ⟨o, ho, hp⟩ := h
    obtain ⟨n, hn⟩ := eval_complete ho hx
    exact ⟨n, o, hn, hp⟩
  · intro h
    obtain ⟨n, o, ho, hp⟩ := h
    exact wpA_of_eval ho hp

/-- The transitions of a listed program are the results `eval` finds. -/
theorem toTransition_iff_eval (hx : x.Listed) {s' : σ} :
    x.toTransition s s' ↔ ∃ n a, some (Out.ok a s') ∈ eval n x s := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    obtain ⟨n, hn⟩ := eval_complete ha hx
    exact ⟨n, a, hn⟩
  · intro h
    obtain ⟨n, a, ha⟩ := h
    exact ⟨a, eval_sound ha⟩

end listed

/-! ## Without loops, any fuel -/

/-- `x` has no `loop`. -/
def NoLoop {σ ε : Type} : {α : Type} → Act σ ε α → Prop
  | _, .step _ => True
  | _, .bind x f => NoLoop x ∧ ∀ a, NoLoop (f a)
  | _, .loop _ _ => False

/-- **A listed program without loops is evaluated with any fuel**: the search never gives up,
so it lists exactly the outcomes (`eval_exact`) and `wpD_iff_eval` applies. -/
theorem eval_noLoop (n : Nat) : ∀ {α : Type} (x : Act σ ε α), x.Listed → x.NoLoop →
    ∀ s, none ∉ eval n x s := by
  intro α x
  induction x with
  | step f =>
    intro hfin _ s
    have hfin' : ∀ s, ∃ xs, f s = Dom.list xs := hfin
    obtain ⟨xs, hxs⟩ := hfin' s
    show none ∉ (f s).enum
    rw [hxs]
    exact none_not_mem_enum_list
  | bind x f ihx ihf =>
    intro hfin hnl s
    have hfin' : x.Listed ∧ ∀ a, (f a).Listed := hfin
    have hnl' : x.NoLoop ∧ ∀ a, (f a).NoLoop := hnl
    show none ∉ (eval n x s).flatMap (evalK fun a s' => eval n (f a) s')
    intro h
    rcases none_mem_flatMap_evalK.1 h with h1 | ⟨a, s', _, h1⟩
    · exact ihx hfin'.1 hnl'.1 s h1
    · exact ihf a (hfin'.2 a) (hnl'.2 a) s' h1
  | loop k a _ =>
    intro _ hnl
    exact False.elim hnl

/-- The search through the loop that never ends gives up, with any fuel. -/
theorem eval_diverge (n : Nat) (s : σ) :
    eval n (Act.diverge : Act σ ε α) s = [none] := by
  have h : ∀ m s, evalLoop
      (fun (_ : Unit) s => eval n (Act.pure (Sum.inl ()) : Act σ ε (Unit ⊕ α)) s) m () s =
      [none] := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro s
      show [some (Out.ok (Sum.inl ()) s)].flatMap (evalK (evalAgain (evalLoop
        (fun (_ : Unit) s => eval n (Act.pure (Sum.inl ()) : Act σ ε (Unit ⊕ α)) s) m))) =
        [none]
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact ih s
  exact h n s

end Act

/-! ## Velvet -/

namespace Velvet

variable {σ α β τ : Type}

/-- A listing of a Velvet program: at every `pickCont`, a list with exactly the witnesses of
the predicate. `Prog.pickCont` carries no instance, so the lists are data over the program
tree. `Listing.pick` builds one from `Enum` and `DecidablePred`. -/
inductive Listing {σ : Type} : {α : Type} → Prog σ α → Type 1 where
  | pure {α : Type} {a : α} : Listing (Prog.pure a : Prog σ α)
  | vis {α β : Type} {c : σ → Option (β × σ)} {f : β → Prog σ α} (h : ∀ b, Listing (f b)) :
      Listing (Prog.vis c f)
  | pickCont {α τ : Type} {p : τ → Prop} {f : τ → Prog σ α} (xs : List τ)
      (hxs : ∀ a, p a ↔ a ∈ xs) (h : ∀ a, Listing (f a)) : Listing (Prog.pickCont τ p f)
  | repeatCont {α β : Type} {init : β} {f : β → Prog σ (ForInStep β)} {cont : β → Prog σ α}
      (hf : ∀ b, Listing (f b)) (hc : ∀ b, Listing (cont b)) :
      Listing (Prog.repeatCont init f cont)

/-- A decidable predicate over a finite type has a listing. -/
def Listing.pick [Enum τ] {p : τ → Prop} [DecidablePred p] {f : τ → Prog σ α}
    (h : ∀ a, Listing (f a)) : Listing (Prog.pickCont τ p f) :=
  .pickCont ((Enum.elems : List τ).filter fun a => decide (p a))
    (fun a => (Dom.mem_ofPred (p := p) (x := a)).symm) h

/-- `pickOrFail` over a list: choose an element, or fail when the list is empty. -/
def pickOrFailL (xs : List τ) : Act σ Unit τ := .step fun s => .list
  (match xs with
   | [] => [.err () s]
   | x :: xs => (x :: xs).map fun a => .ok a s)

theorem same_pickOrFailL {p : τ → Prop} {xs : List τ} (hxs : ∀ a, p a ↔ a ∈ xs) :
    Act.Same (pickOrFailL xs : Act σ Unit τ) (pickOrFail p) := by
  refine Act.Same.step ?_
  intro s o
  cases xs with
  | nil =>
    show o ∈ [Out.err () s] ↔ (∃ x, p x ∧ o = .ok x s) ∨ ((¬ ∃ x, p x) ∧ o = .err () s)
    constructor
    · intro h
      exact Or.inr ⟨fun ⟨x, hx⟩ => (nomatch (hxs x).1 hx), List.mem_singleton.1 h⟩
    · intro h
      rcases h with ⟨x, hx, _⟩ | ⟨_, ho⟩
      · exact nomatch (hxs x).1 hx
      · exact List.mem_singleton.2 ho
  | cons y ys =>
    show o ∈ (y :: ys).map (fun a => (Out.ok a s : Out σ Unit τ)) ↔
      (∃ x, p x ∧ o = .ok x s) ∨ ((¬ ∃ x, p x) ∧ o = .err () s)
    constructor
    · intro h
      obtain ⟨x, hx, ho⟩ := List.mem_map.1 h
      exact Or.inl ⟨x, (hxs x).2 hx, ho.symm⟩
    · intro h
      rcases h with ⟨x, hx, ho⟩ | ⟨hne, _⟩
      · exact List.mem_map.2 ⟨x, (hxs x).1 hx, ho.symm⟩
      · exact absurd ⟨y, (hxs y).2 (List.mem_cons_self ..)⟩ hne

/-- The listed image of a Velvet program: `ofVelvet` with each choice over a predicate
replaced by the choice over its list. -/
def ofVelvetL {σ : Type} : {α : Type} → {x : Prog σ α} → Listing x → Act σ Unit α
  | _, _, .pure (a := a) => Act.pure a
  | _, _, .vis (c := c) h => Act.bind (base c) fun b => ofVelvetL (h b)
  | _, _, .pickCont xs _ h => Act.bind (pickOrFailL xs) fun a => ofVelvetL (h a)
  | _, _, .repeatCont (init := init) hf hc =>
      Act.bind (Act.loop (fun b => body (ofVelvetL (hf b))) init) fun b => ofVelvetL (hc b)

/-- **The listed image has the runs of the image**, so every reading of `ofVelvet x` is a
reading of `ofVelvetL w` (`Act.Same.wpD` and the like). -/
theorem same_ofVelvetL : ∀ {α : Type} {x : Prog σ α} (w : Listing x),
    Act.Same (ofVelvetL w) (ofVelvet x) := by
  intro α x w
  induction w with
  | pure => exact Act.Same.refl _
  | vis h ih => exact Act.Same.bind (Act.Same.refl _) ih
  | pickCont xs hxs h ih => exact Act.Same.bind (same_pickOrFailL hxs) ih
  | repeatCont hf hc ihf ihc =>
    exact Act.Same.bind
      (Act.Same.loop (fun b => Act.Same.bind (ihf b) (fun _ => Act.Same.refl _)) _) ihc

/-- The listed image is `Listed`: `eval` enumerates every choice. -/
theorem listed_ofVelvetL : ∀ {α : Type} {x : Prog σ α} (w : Listing x),
    (ofVelvetL w).Listed := by
  intro α x w
  induction w with
  | pure => exact Act.listed_det
  | vis h ih => exact ⟨Act.listed_det, ih⟩
  | pickCont xs hxs h ih => exact ⟨fun s => ⟨_, rfl⟩, ih⟩
  | repeatCont hf hc ihf ihc =>
    exact ⟨fun b => ⟨ihf b, fun _ => Act.listed_det⟩, ihc⟩

theorem noLoop_ofVelvetL : ∀ {α : Type} {x : Prog σ α} (w : Listing x), LoopFree x →
    (ofVelvetL w).NoLoop := by
  intro α x w
  induction w with
  | pure => exact fun _ => True.intro
  | vis h ih =>
    intro hl
    cases hl with
    | vis hl => exact ⟨True.intro, fun b => ih b (hl b)⟩
  | pickCont xs hxs h ih =>
    intro hl
    cases hl with
    | pickCont hl => exact ⟨True.intro, fun a => ih a (hl a)⟩
  | repeatCont hf hc ihf ihc =>
    intro hl
    cases hl

section eval
variable {x : Prog σ α} (w : Listing x) {E : Prop} {Q : α → σ → Prop} {s : σ}

/-- Velvet's `wp` is sound for `eval`, with any fuel: every found outcome satisfies the
postcondition, with `E` for an error. -/
theorem wp_eval_sound (h : wp E x Q s) {n : Nat} {o : Out σ Unit α}
    (ho : some o ∈ Act.eval n (ofVelvetL w) s) : o.post Q (fun _ _ => E) :=
  ((same_ofVelvetL w).wpD.2 (wp_sound x E Q s h)).2 o (Act.eval_sound ho)

/-- **Velvet's total `wp` of a finite model is confirmed by `eval`**: some search never gives
up, and all its outcomes are results that satisfy the postcondition. The converse fails for
programs with loops (`wp_false_incomplete_state`); `wp_iff_eval_loopFree` is the loop-free
case. -/
theorem wp_false_eval (h : wp False x Q s) :
    ∃ n, none ∉ Act.eval n (ofVelvetL w) s ∧
      ∀ o, some o ∈ Act.eval n (ofVelvetL w) s → o.post Q (fun _ _ => False) :=
  (Act.wp_iff_exists_eval (listed_ofVelvetL w)).1
    ((same_ofVelvetL w).wpD.2 (wp_sound x False Q s h))

/-- **Velvet's `wp` of a finite model, by `eval`.** Where `Velvet.wp_iff` holds (`E`, or
loop-free) and the search never gave up, Velvet's `wp` is a check of the listed outcomes. -/
theorem wp_iff_eval (hx : E ∨ LoopFree x) {n : Nat}
    (h : none ∉ Act.eval n (ofVelvetL w) s) :
    wp E x Q s ↔ ∀ o, some o ∈ Act.eval n (ofVelvetL w) s → o.post Q (fun _ _ => E) :=
  (wp_iff x E hx Q s).trans ((same_ofVelvetL w).wpD.symm.trans (Act.wpD_iff_eval h))

/-- The search through the listed image of a loop-free program never gives up. -/
theorem eval_loopFree (hx : LoopFree x) (n : Nat) (s : σ) :
    none ∉ Act.eval n (ofVelvetL w) s :=
  Act.eval_noLoop n _ (listed_ofVelvetL w) (noLoop_ofVelvetL w hx) s

/-- **Loop-free finite models: any fuel, any `E`.** Velvet's `wp` is a check of the outcomes
`eval` lists. -/
theorem wp_iff_eval_loopFree (hx : LoopFree x) (n : Nat) :
    wp E x Q s ↔ ∀ o, some o ∈ Act.eval n (ofVelvetL w) s → o.post Q (fun _ _ => E) :=
  wp_iff_eval w (Or.inr hx) (eval_loopFree w hx n s)

/-- **Velvet's partial `wp` of a finite model** (`E = True`), loops included: every outcome
found with any fuel satisfies the postcondition. -/
theorem wp_true_iff_eval :
    wp True x Q s ↔
      ∀ n o, some o ∈ Act.eval n (ofVelvetL w) s → o.post Q (fun _ _ => True) :=
  (wp_iff x True (Or.inl True.intro) Q s).trans ((same_ofVelvetL w).wpD.symm.trans
    (Act.wpD_true.trans (Act.wlp_iff_forall_eval (listed_ofVelvetL w))))

end eval

/-! ### An example, and a program with no listing -/

/-- Pick `i : Fin 3` other than `1` and store it. -/
def pickNotOne : Prog Nat Unit :=
  Prog.pickCont (Fin 3) (fun i => i.val ≠ 1) fun i =>
    Prog.vis (fun _ => some ((), i.val)) fun _ => Prog.pure ()

/-- Its listing, from `Enum (Fin 3)` and the decidable predicate. -/
def pickNotOneL : Listing pickNotOne := Listing.pick fun _ => .vis fun _ => .pure

/-- `eval` computes the outcomes of the listed image, by reduction. -/
theorem eval_pickNotOne (n s : Nat) :
    Act.eval n (ofVelvetL pickNotOneL) s = [some (.ok () 0), some (.ok () 2)] := rfl

theorem loopFree_pickNotOne : LoopFree pickNotOne := .pickCont fun _ => .vis fun _ => .pure

/-- A fact about Velvet's own `wp`, from the two outcomes `eval` lists. -/
theorem wp_pickNotOne (s : Nat) : wp False pickNotOne (fun _ t => t ≠ 1) s := by
  refine (wp_iff_eval_loopFree pickNotOneL loopFree_pickNotOne 0).2 ?_
  intro o ho
  rw [eval_pickNotOne] at ho
  rcases List.mem_cons.1 ho with h | h
  · cases h
    exact fun h => nomatch h
  · cases List.mem_singleton.1 h
    exact fun h => nomatch h

/-- And a refutation: the listed outcome `2` is a counterexample. -/
theorem not_wp_pickNotOne (s : Nat) : ¬ wp False pickNotOne (fun _ t => t = 0) s := by
  intro h
  have h1 : (Out.ok () 2 : Out Nat Unit Unit).post (fun _ t => t = 0) (fun _ _ => False) :=
    wp_eval_sound pickNotOneL h (n := 0) (s := s) (by
      rw [eval_pickNotOne]
      exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  have h2 : (2 : Nat) = 0 := h1
  exact absurd h2 (by decide)

private theorem exists_not_mem : ∀ xs : List Nat, ∃ n, ∀ a, a ∈ xs → a < n := by
  intro xs
  induction xs with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons y ys ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max (y + 1) n, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with h | h
    · subst h
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hn a h) (Nat.le_max_right _ _)

/-- **A choice over an infinite type has no listing.** `pickThenCount` picks any `n : Nat`,
and no list holds every `Nat`. Its image halts (`wp_false_incomplete`), and `eval` gives up
on it with every fuel. -/
theorem no_listing_pickThenCount : Listing pickThenCount → False := by
  intro w
  cases w with
  | repeatCont hf hc =>
    have w' : Listing (Prog.pickCont Nat (fun _ => True)
        (fun n => (Prog.pure (ForInStep.yield (some n)) :
          Prog Unit (ForInStep (Option Nat))))) := hf none
    cases w' with
    | pickCont xs hxs h =>
      obtain ⟨n, hn⟩ := exists_not_mem xs
      exact Nat.lt_irrefl n (hn n ((hxs n).1 True.intro))

end Velvet

/-! ## Veil -/

namespace Veil

variable {ρ σ α β τ : Type}

/-- A listing of a Veil action: at every `pickCont`, a list with exactly the witnesses of the
predicate. -/
inductive Listing {ρ σ α : Type} : Prog ρ σ α → Type 1 where
  | pure {a : α} : Listing (Prog.pure a : Prog ρ σ α)
  | vis {β : Type} {c : ExecM ρ σ β} {f : β → Prog ρ σ α} (h : ∀ b, Listing (f b)) :
      Listing (Prog.vis c f)
  | pickCont {τ : Type} {p : τ → Prop} {f : τ → Prog ρ σ α} (xs : List τ)
      (hxs : ∀ a, p a ↔ a ∈ xs) (h : ∀ a, Listing (f a)) : Listing (Prog.pickCont τ p f)

/-- A decidable predicate over a finite type has a listing. -/
def Listing.pick [Enum τ] {p : τ → Prop} [DecidablePred p] {f : τ → Prog ρ σ α}
    (h : ∀ a, Listing (f a)) : Listing (Prog.pickCont τ p f) :=
  .pickCont ((Enum.elems : List τ).filter fun a => decide (p a))
    (fun a => (Dom.mem_ofPred (p := p) (x := a)).symm) h

/-- The listed image of a Veil action at theory `r`: `ofVeil` with each choice over a
predicate replaced by the choice over its list. -/
def ofVeilL (r : ρ) : {x : Prog ρ σ α} → Listing x → Act σ Int α
  | _, .pure (a := a) => Act.pure a
  | _, .vis (c := c) h => Act.bind (base (c r)) fun b => ofVeilL r (h b)
  | _, .pickCont xs _ h => Act.bind (Act.pick (.list xs)) fun a => ofVeilL r (h a)

/-- **The listed image has the runs of the image.** -/
theorem same_ofVeilL (r : ρ) : ∀ {x : Prog ρ σ α} (w : Listing x),
    Act.Same (ofVeilL r w) (ofVeil r x) := by
  intro x w
  induction w with
  | pure => exact Act.Same.refl _
  | vis h ih => exact Act.Same.bind (Act.Same.refl _) ih
  | @pickCont τ p f xs hxs h ih =>
    exact Act.Same.bind
      (Act.same_pick (d := .list xs) (d' := .pred p) (fun a => (hxs a).symm)) ih

theorem listed_baseOf (y : DivM (Except Int β × σ)) : (baseOf y).Listed := by
  cases y with
  | div => exact fun _ => Act.listed_det
  | res p => exact Act.listed_det

/-- The listed image is `Listed`. -/
theorem listed_ofVeilL (r : ρ) : ∀ {x : Prog ρ σ α} (w : Listing x),
    (ofVeilL r w).Listed := by
  intro x w
  induction w with
  | pure => exact Act.listed_det
  | vis h ih => exact ⟨⟨Act.listed_det, fun s => listed_baseOf _⟩, ih⟩
  | pickCont xs hxs h ih => exact ⟨Act.listed_pick, ih⟩

theorem eval_baseOf (n : Nat) (y : DivM (Except Int β × σ)) (s : σ) :
    Act.eval n (baseOf y) s = Act.eval 0 (baseOf y) s := by
  cases y with
  | div => exact (Act.eval_diverge n s).trans (Act.eval_diverge 0 s).symm
  | res p => rfl

theorem eval_base (n : Nat) (c : σ → DivM (Except Int β × σ)) (s : σ) :
    Act.eval n (base c) s = Act.eval 0 (base c) s := by
  have hf : (fun a s' => Act.eval n (baseOf (c a)) s') =
      fun a s' => Act.eval 0 (baseOf (c a)) s' := by
    funext a s'
    exact eval_baseOf n (c a) s'
  show (Act.eval 0 Act.get s).flatMap (Act.evalK fun a s' => Act.eval n (baseOf (c a)) s') =
    (Act.eval 0 Act.get s).flatMap (Act.evalK fun a s' => Act.eval 0 (baseOf (c a)) s')
  rw [hf]

/-- **`eval` of a listed Veil image does not depend on fuel.** A Veil action has no loop; the
only loop in its image is the image of `DivM.div`, on which the search gives up at once. -/
theorem eval_fuel (r : ρ) (n : Nat) : ∀ {x : Prog ρ σ α} (w : Listing x) (s : σ),
    Act.eval n (ofVeilL r w) s = Act.eval 0 (ofVeilL r w) s := by
  intro x w
  induction w with
  | pure => exact fun _ => rfl
  | @vis β c f h ih =>
    intro s
    have hf : (fun b s' => Act.eval n (ofVeilL r (h b)) s') =
        fun b s' => Act.eval 0 (ofVeilL r (h b)) s' := by
      funext b s'
      exact ih b s'
    show (Act.eval n (base (c r)) s).flatMap
        (Act.evalK fun b s' => Act.eval n (ofVeilL r (h b)) s') =
      (Act.eval 0 (base (c r)) s).flatMap
        (Act.evalK fun b s' => Act.eval 0 (ofVeilL r (h b)) s')
    rw [hf, eval_base]
  | @pickCont τ p f xs hxs h ih =>
    intro s
    have hf : (fun a s' => Act.eval n (ofVeilL r (h a)) s') =
        fun a s' => Act.eval 0 (ofVeilL r (h a)) s' := by
      funext a s'
      exact ih a s'
    show (Act.eval 0 (Act.pick (.list xs) : Act σ Int τ) s).flatMap
        (Act.evalK fun a s' => Act.eval n (ofVeilL r (h a)) s') =
      (Act.eval 0 (Act.pick (.list xs) : Act σ Int τ) s).flatMap
        (Act.evalK fun a s' => Act.eval 0 (ofVeilL r (h a)) s')
    rw [hf]

section eval
variable {x : Prog ρ σ α} (w : Listing x) (r : ρ) (n : Nat) {s : σ}

/-- The listed image halts iff the search never gives up, at any fuel. -/
theorem halts_iff_eval : (ofVeilL r w).Halts s ↔ none ∉ Act.eval n (ofVeilL r w) s := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Act.eval_halts h (listed_ofVeilL r w)
    rw [eval_fuel r m w s] at hm
    rw [eval_fuel r n w s]
    exact hm
  · exact Act.halts_of_eval

/-- The search lists exactly the outcomes of the listed image, at any fuel, whether or not
it gave up somewhere. -/
theorem run_iff_eval {o : Out σ Int α} :
    (ofVeilL r w).Run s o ↔ some o ∈ Act.eval n (ofVeilL r w) s := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Act.eval_complete h (listed_ofVeilL r w)
    rw [eval_fuel r m w s] at hm
    rw [eval_fuel r n w s]
    exact hm
  · exact Act.eval_sound

/-- **Veil's demonic `wp` of a finite model is decided by `eval`**, at any fuel: a search
that gave up needs `D`, and every listed outcome satisfies the postcondition, with `hd` for
an exception. `DemonSucc`, `DemonFail` and `IgnoreEx hd` are `D = True`. -/
theorem wpD_iff_eval (hd : Int → Prop) (D : Prop) (Q : α → ρ → σ → Prop) :
    wpD hd D x Q r s ↔ (none ∈ Act.eval n (ofVeilL r w) s → D) ∧
      ∀ o, some o ∈ Act.eval n (ofVeilL r w) s →
        o.post (fun a t => Q a r t) (fun e _ => hd e) := by
  refine (wpD_iff hd D x Q r s).trans ((same_ofVeilL r w).wpD.symm.trans ?_)
  constructor
  · intro h
    obtain ⟨hh, hw⟩ := h
    refine ⟨fun hn => ?_, fun o ho => hw o (Act.eval_sound ho)⟩
    rcases hh with hD | hh
    · exact hD
    · exact absurd hn ((halts_iff_eval w r n).1 hh)
  · intro h
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, fun o ho => h2 o ((run_iff_eval w r n).1 ho)⟩
    by_cases hn : none ∈ Act.eval n (ofVeilL r w) s
    · exact Or.inl (h1 hn)
    · exact Or.inr (Act.halts_of_eval hn)

/-- **Veil's angelic reading of a finite model is decided by `eval`**, at any fuel: some
listed outcome satisfies the postcondition. -/
theorem wpAng_iff_eval (hd : Int → Prop) (Q : α → ρ → σ → Prop) :
    wpAng hd False x Q r s ↔ ∃ o, some o ∈ Act.eval n (ofVeilL r w) s ∧
      o.post (fun a t => Q a r t) (fun e _ => hd e) := by
  refine (wpAng_iff hd x Q r s).trans ((same_ofVeilL r w).wpA.symm.trans ?_)
  constructor
  · intro h
    obtain ⟨o, ho, hp⟩ := h
    exact ⟨o, (run_iff_eval w r n).1 ho, hp⟩
  · intro h
    obtain ⟨o, ho, hp⟩ := h
    exact ⟨o, Act.eval_sound ho, hp⟩

/-- **Veil's transitions of a finite model are the results `eval` lists**, at any fuel. -/
theorem toTransition_iff_eval {s' : σ} :
    toTransition x r s s' ↔ ∃ a, some (Out.ok a s') ∈ Act.eval n (ofVeilL r w) s := by
  refine (toTransition_iff x r s s').trans ((same_ofVeilL r w).toTransition.symm.trans ?_)
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, (run_iff_eval w r n).1 ha⟩
  · intro h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, Act.eval_sound ha⟩

end eval

/-! ### An example -/

/-- Read the state, pick a `Bool` other than it, and store that. -/
def flip : Prog Unit Bool Unit :=
  Prog.vis (fun _ s => DivM.res (Except.ok s, s)) fun cur =>
    Prog.pickCont Bool (fun b => b ≠ cur) fun b =>
      Prog.vis (fun _ _ => DivM.res (Except.ok (), b)) fun _ => Prog.pure ()

/-- Its listing, from `Enum Bool` and the decidable predicate. -/
def flipL : Listing flip := .vis fun _ => Listing.pick fun _ => .vis fun _ => .pure

/-- `eval` computes the one outcome from `false`, by reduction. -/
theorem eval_flip (n : Nat) :
    Act.eval n (ofVeilL () flipL) false = [some (.ok () true)] := rfl

/-- Facts about Veil's own `toTransition`, from the outcome `eval` lists. -/
theorem toTransition_flip :
    toTransition flip () false true ∧ ¬ toTransition flip () false false := by
  constructor
  · exact (toTransition_iff_eval flipL () 0).2 ⟨(), List.mem_singleton.2 rfl⟩
  · intro h
    obtain ⟨a, ha⟩ := (toTransition_iff_eval flipL () 0).1 h
    rw [eval_flip] at ha
    have h1 := List.mem_singleton.1 ha
    cases h1

end Veil

end Composed
