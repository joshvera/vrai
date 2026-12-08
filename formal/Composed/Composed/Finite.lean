import Composed.Same
import Composed.EvalFuel
import Composed.Velvet
import Composed.Veil

/-!
# Picks with finitely many witnesses are evaluable

`Act.eval` gives up at a choice over a predicate (`Dom.pred`), and the images of Velvet and
Veil programs choose that way at every `pickCont`. A pick whose predicate has finitely many
witnesses, given as a list, has the same candidates as a choice over that list. The type
picked from may be infinite (`Velvet.Listing.range`: `n < k` over `Nat`); a decidable
predicate over an enumerated type (`Enum`) is one source of such lists (`Enum.witnesses`).
A step with the same candidates has the same runs (`Act.Equiv`, `Lawful.lean`; `Same.lean`), and every
reading is a function of `Run` and `Halts`. So a program with a list at every pick (a
`Listing`) has a `Listed` image with the same readings, on which `eval` is complete
(`EvalFuel.lean`). All statements below are proved.

| | |
|---|---|
| `Enum.mem_witnesses`, `Dom.mem_ofPred` | the list of witnesses of a decidable predicate over an `Enum` type |
| `Act.same_pick_ofPred` | the pick over the predicate and the pick over that list are `Act.Equiv` |
| `Velvet.same_ofVelvetL`, `Velvet.listed_ofVelvetL` | the listed image of a Velvet program with a `Listing` |
| `Velvet.run_ofVelvet_iff_eval`, `Velvet.halts_ofVelvet_iff_eval`, `Velvet.wp_ofVelvet_iff_eval` | readings of the original image `ofVelvet x`, by `eval` with some fuel |
| `Velvet.wp_iff_eval`, `Velvet.wp_iff_eval_loopFree`, `Velvet.wp_true_iff_eval`, `Velvet.wp_false_eval` | Velvet's own `wp`, by `eval` |
| `Veil.same_ofVeilL`, `Veil.eval_fuel` | the listed image of a Veil action; its `eval` does not depend on fuel |
| `Veil.run_ofVeil_iff_eval`, `Veil.halts_ofVeil_iff_eval`, `Veil.wpD_ofVeil_iff_eval` | readings of the original image `ofVeil r x`, by `eval` at any fuel |
| `Veil.wpD_iff_eval`, `Veil.wpAng_iff_eval`, `Veil.toTransition_iff_eval` | Veil's own readings, by `eval` at any fuel |
| `Velvet.decWp`, `Veil.decWpD`, `Veil.decWpAng`, `Veil.decToTransition` | `Decidable` instances from a `Listing` |
| `Velvet.no_listing_pickThenCount`, `Velvet.eval_pickThenCount` | a pick with infinitely many witnesses has no listing; `eval` gives up on its image |

What is decided, and what is not. Given a `Listing` and decidable postconditions, `eval`
decides Veil's `wpD`, `wpAng` and `toTransition` (a Veil action has no loop) and Velvet's `wp`
of a loop-free program: the `dec*` definitions build a `Decidable` instance from a `Listing`
(a `Listing` is data, so each example declares its instance), and the examples are proved
by `decide`. For a Velvet program with loops nothing is decided: total
correctness of the image is semi-decided (`wp_ofVelvet_iff_eval`, `∃` fuel), partial
correctness and divergence quantify over all fuel (`wp_true_iff_eval`,
`Act.diverges_iff_eval`), and Velvet's own `wp` at `E = False` has only one direction
(`wp_false_eval`), since Velvet's loop rule is incomplete there
(`wp_false_incomplete_state`, which has no `pickCont`).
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

instance : Enum Empty := ⟨[], fun x => nomatch x⟩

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

/-- The witnesses of a decidable predicate over an enumerated type. -/
def witnesses (p : τ → Prop) [DecidablePred p] [Enum τ] : List τ :=
  (elems : List τ).filter fun x => decide (p x)

theorem mem_witnesses {p : τ → Prop} [DecidablePred p] [Enum τ] {x : τ} :
    x ∈ witnesses p ↔ p x := by
  show x ∈ (elems : List τ).filter (fun x => decide (p x)) ↔ p x
  rw [List.mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨complete x, decide_eq_true h⟩⟩

instance {p : τ → Prop} [DecidablePred p] [Enum τ] : Enum {x // p x} :=
  ⟨(elems : List τ).filterMap fun x => if h : p x then some ⟨x, h⟩ else none, fun x =>
    List.mem_filterMap.2 ⟨x.1, complete x.1, by simp [x.2]⟩⟩

/-- The functions defined on the elements of `xs`, one for each assignment of values. -/
def pis [DecidableEq τ] [Enum υ] : (xs : List τ) → List ((a : τ) → a ∈ xs → υ)
  | [] => [fun _ h => nomatch h]
  | x :: xs => (elems : List υ).flatMap fun b => (pis xs).map fun g a h =>
      if e : a = x then b else g a ((List.mem_cons.1 h).resolve_left e)

theorem mem_pis [DecidableEq τ] [Enum υ] (f : τ → υ) :
    ∀ xs : List τ, (fun a (_ : a ∈ xs) => f a) ∈ pis xs
  | [] => List.mem_singleton.2 (funext fun _ => funext fun h => nomatch h)
  | x :: xs => List.mem_flatMap.2 ⟨f x, complete (f x), List.mem_map.2 ⟨_, mem_pis f xs, by
      funext a _
      by_cases e : a = x
      · simp [e]
      · simp [e]⟩⟩

/-- Functions between enumerated types: `|υ| ^ |τ|` of them when the lists have no
duplicates. -/
instance [DecidableEq τ] [Enum τ] [Enum υ] : Enum (τ → υ) :=
  ⟨(pis (elems : List τ)).map fun g a => g a (complete a), fun f =>
    List.mem_map.2 ⟨_, mem_pis f elems, rfl⟩⟩

end Enum

/-! ## Counting in lists -/

/-- Pigeonhole: a list without duplicates is no longer than a list that holds its elements. -/
theorem length_le_of_nodup {τ : Type} : ∀ (l m : List τ), l.Nodup → (∀ x, x ∈ l → x ∈ m) →
    l.length ≤ m.length := by
  classical
  intro l
  induction l with
  | nil => exact fun _ _ _ => Nat.zero_le _
  | cons x l ih =>
    intro m hn hs
    have hn' := List.nodup_cons.1 hn
    have hx : x ∈ m := hs x (List.mem_cons_self ..)
    have h1 := ih (m.erase x) hn'.2 fun y hy =>
      (List.mem_erase_of_ne (fun (e : y = x) => hn'.1 (e ▸ hy))).2 (hs y (List.mem_cons_of_mem _ hy))
    have h2 := List.length_erase_of_mem hx
    have h3 : 0 < m.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- A list of search results in which no search gave up. -/
theorem all_isSome_iff {τ : Type} {l : List (Option τ)} :
    l.all Option.isSome = true ↔ none ∉ l := by
  rw [List.all_eq_true]
  constructor
  · intro h hm
    exact Bool.false_ne_true (h none hm)
  · intro h y hy
    cases y with
    | none => exact absurd hy h
    | some _ => rfl

/-- Whether a search gave up is decided by reading its list; no equality on outcomes. -/
theorem none_mem_or {τ : Type} : ∀ l : List (Option τ), none ∈ l ∨ none ∉ l
  | [] => Or.inr fun h => nomatch h
  | none :: _ => Or.inl (List.mem_cons_self ..)
  | some _ :: l => (none_mem_or l).elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) fun h =>
      Or.inr fun hm => (List.mem_cons.1 hm).elim (fun e => nomatch e) h

/-- The witnesses of a decidable predicate over an enumerated type, as a list choice. -/
def Dom.ofPred {τ : Type} (p : τ → Prop) [DecidablePred p] [Enum τ] : Dom τ :=
  .list (Enum.witnesses p)

/-- `Dom.ofPred p` has the candidates of `Dom.pred p`. -/
theorem Dom.mem_ofPred {τ : Type} {p : τ → Prop} [DecidablePred p] [Enum τ] {x : τ} :
    (Dom.ofPred p).Mem x ↔ p x := Enum.mem_witnesses

deriving instance DecidableEq for Out

namespace Act

variable {σ ε α β : Type}

/-- **A decidable pick over an enumerated type is a list pick.** -/
theorem same_pick_ofPred {p : α → Prop} [DecidablePred p] [Enum α] :
    Act.Equiv (Act.pick (.pred p) : Act σ ε α) (Act.pick (Dom.ofPred p)) :=
  Act.Equiv.pick (d := .pred p) (d' := Dom.ofPred p) fun _ => (Dom.mem_ofPred (p := p)).symm

theorem listed_pick_ofPred {p : α → Prop} [DecidablePred p] [Enum α] :
    (Act.pick (Dom.ofPred p) : Act σ ε α).Listed := listed_pick

/-! ## Checks of a search result are decidable -/

instance Out.decPost {Q : α → σ → Prop} {E : ε → σ → Prop} [∀ a s, Decidable (Q a s)]
    [∀ e s, Decidable (E e s)] : (o : Out σ ε α) → Decidable (o.post Q E)
  | .ok a s => inferInstanceAs (Decidable (Q a s))
  | .err e s => inferInstanceAs (Decidable (E e s))

instance decAllFound {τ : Type} (l : List (Option τ)) (P : τ → Prop) [DecidablePred P] :
    Decidable (∀ o, some o ∈ l → P o) :=
  decidable_of_iff (∀ o, o ∈ l.filterMap id → P o) (by simp)

instance decExFound {τ : Type} (l : List (Option τ)) (P : τ → Prop) [DecidablePred P] :
    Decidable (∃ o, some o ∈ l ∧ P o) :=
  decidable_of_iff (∃ o, o ∈ l.filterMap id ∧ P o) (by simp)

/-- At a fuel where the search did not give up, the demonic precondition is decidable. Whether
it gave up is decidable too, by `DecidableEq (Out σ ε α)`. -/
def decWpD {x : Act σ ε α} {s : σ} {n : Nat} (h : none ∉ eval n x s) {D : Prop}
    {Q : α → σ → Prop} {E : ε → σ → Prop} [∀ a s, Decidable (Q a s)]
    [∀ e s, Decidable (E e s)] : Decidable (x.wpD D Q E s) :=
  decidable_of_iff _ (wpD_iff_eval h).symm

end Act

/-! ## Velvet -/

namespace Velvet

variable {σ α β τ : Type}

/-- A listing of a Velvet program: at every `pickCont`, a list with exactly the witnesses of
the predicate, so each pick has finitely many witnesses; the type picked from may be
infinite. `Prog.pickCont` carries no instance, so the lists are data over the program tree.
`Listing.pick` builds one from `Enum` and `DecidablePred`, `Listing.range` from a bound on
`Nat`. -/
inductive Listing {σ : Type} : {α : Type} → Prog σ α → Type 1 where
  | pure {α : Type} {a : α} : Listing (Prog.pure a : Prog σ α)
  | vis {α β : Type} {c : σ → Option (β × σ)} {f : β → Prog σ α} (h : ∀ b, Listing (f b)) :
      Listing (Prog.vis c f)
  | pickCont {α τ : Type} {p : τ → Prop} {f : τ → Prog σ α} (xs : List τ)
      (hxs : ∀ a, p a ↔ a ∈ xs) (h : ∀ a, Listing (f a)) : Listing (Prog.pickCont τ p f)
  | repeatCont {α β : Type} {init : β} {f : β → Prog σ (ForInStep β)} {cont : β → Prog σ α}
      (hf : ∀ b, Listing (f b)) (hc : ∀ b, Listing (cont b)) :
      Listing (Prog.repeatCont init f cont)

/-- A decidable predicate over an enumerated type has a listing. -/
def Listing.pick [Enum τ] {p : τ → Prop} [DecidablePred p] {f : τ → Prog σ α}
    (h : ∀ a, Listing (f a)) : Listing (Prog.pickCont τ p f) :=
  .pickCont (Enum.witnesses p) (fun _ => Enum.mem_witnesses.symm) h

/-- A bound on `Nat` has a listing: the type is infinite, the witnesses are `List.range k`. -/
def Listing.range {k : Nat} {f : Nat → Prog σ α} (h : ∀ a, Listing (f a)) :
    Listing (Prog.pickCont Nat (fun n => n < k) f) :=
  .pickCont (List.range k) (fun _ => List.mem_range.symm) h

/-- `pickOrFail` over a list: choose an element, or fail when the list is empty. -/
def pickOrFailL (xs : List τ) : Act σ Unit τ := .step fun s => .list
  (match xs with
   | [] => [.err () s]
   | x :: xs => (x :: xs).map fun a => .ok a s)

theorem same_pickOrFailL {p : τ → Prop} {xs : List τ} (hxs : ∀ a, p a ↔ a ∈ xs) :
    Act.Equiv (pickOrFailL xs : Act σ Unit τ) (pickOrFail p) := by
  refine Act.Equiv.step ?_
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
reading of `ofVelvetL w` (`Act.Equiv.wpD_iff` and the like). -/
theorem same_ofVelvetL : ∀ {α : Type} {x : Prog σ α} (w : Listing x),
    Act.Equiv (ofVelvetL w) (ofVelvet x) := by
  intro α x w
  induction w with
  | pure => exact Act.Equiv.refl _
  | vis h ih => exact Act.Equiv.bind (Act.Equiv.refl _) ih
  | pickCont xs hxs h ih => exact Act.Equiv.bind (same_pickOrFailL hxs) ih
  | repeatCont hf hc ihf ihc =>
    exact Act.Equiv.bind
      (Act.Equiv.loop (fun b => Act.Equiv.bind (ihf b) (fun _ => Act.Equiv.refl _)) _) ihc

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

/-- One round of a loop whose body is loop-free: its runs are the list at fuel 0. This is how
a bound on the configurations a loop reaches (`Act.Bound.closed`, `Decide.lean`) is checked. -/
theorem run_body_iff_eval {x : Prog σ (ForInStep β)} (w : Listing x) (hx : LoopFree x) {s : σ}
    {o : Out σ Unit (β ⊕ β)} :
    (body (ofVelvetL w)).Run s o ↔ some o ∈ Act.eval 0 (body (ofVelvetL w)) s :=
  Act.run_iff_eval_noLoop 0 (x := body (ofVelvetL w))
    (show (ofVelvetL w).Listed ∧ ∀ r, (Act.pure (ofStep r) : Act σ Unit (β ⊕ β)).Listed from
      ⟨listed_ofVelvetL w, fun _ => Act.listed_det⟩)
    (show (ofVelvetL w).NoLoop ∧ ∀ r, (Act.pure (ofStep r) : Act σ Unit (β ⊕ β)).NoLoop from
      ⟨noLoop_ofVelvetL w hx, fun _ => True.intro⟩)

section eval
variable {x : Prog σ α} (w : Listing x) {E : Prop} {Q : α → σ → Prop} {s : σ}

/-! Readings of the original image `ofVelvet x`. -/

/-- **The outcomes of the image are those the search of the listed image finds.** -/
theorem run_ofVelvet_iff_eval {o : Out σ Unit α} :
    (ofVelvet x).Run s o ↔ ∃ n, some o ∈ Act.eval n (ofVelvetL w) s :=
  (same_ofVelvetL w).run.symm.trans (Act.run_iff_exists_eval (listed_ofVelvetL w))

/-- **The image halts iff the search of the listed image, with some fuel, never gives up.** -/
theorem halts_ofVelvet_iff_eval :
    (ofVelvet x).Halts s ↔ ∃ n, none ∉ Act.eval n (ofVelvetL w) s :=
  (same_ofVelvetL w).halts.symm.trans (Act.halts_iff_eval (listed_ofVelvetL w))

/-- **Total correctness of the image is semi-decided by `eval`**, loops included: with some
fuel the search never gives up and all its outcomes satisfy the postcondition. -/
theorem wp_ofVelvet_iff_eval {F : Unit → σ → Prop} :
    (ofVelvet x).wp Q F s ↔ ∃ n, none ∉ Act.eval n (ofVelvetL w) s ∧
      ∀ o, some o ∈ Act.eval n (ofVelvetL w) s → o.post Q F :=
  (same_ofVelvetL w).wpD_iff.symm.trans (Act.wp_iff_exists_eval (listed_ofVelvetL w))

/-! Velvet's own `wp`. -/

/-- Velvet's `wp` is sound for `eval`, with any fuel: every found outcome satisfies the
postcondition, with `E` for an error. -/
theorem wp_eval_sound (h : wp E x Q s) {n : Nat} {o : Out σ Unit α}
    (ho : some o ∈ Act.eval n (ofVelvetL w) s) : o.post Q (fun _ _ => E) :=
  ((same_ofVelvetL w).wpD_iff.2 (wp_sound x E Q s h)).2 o (Act.eval_sound ho)

/-- **Velvet's total `wp` of a listed program is confirmed by `eval`**: some search never
gives up, and all its outcomes are results that satisfy the postcondition. The converse fails
for programs with loops (`wp_false_incomplete_state`); `wp_iff_eval_loopFree` is the
loop-free case. -/
theorem wp_false_eval (h : wp False x Q s) :
    ∃ n, none ∉ Act.eval n (ofVelvetL w) s ∧
      ∀ o, some o ∈ Act.eval n (ofVelvetL w) s → o.post Q (fun _ _ => False) :=
  (Act.wp_iff_exists_eval (listed_ofVelvetL w)).1
    ((same_ofVelvetL w).wpD_iff.2 (wp_sound x False Q s h))

/-- **Velvet's `wp` of a listed program, by `eval`.** Where `Velvet.wp_iff` holds (`E`, or
loop-free) and the search never gave up, Velvet's `wp` is a check of the listed outcomes. -/
theorem wp_iff_eval (hx : E ∨ LoopFree x) {n : Nat}
    (h : none ∉ Act.eval n (ofVelvetL w) s) :
    wp E x Q s ↔ ∀ o, some o ∈ Act.eval n (ofVelvetL w) s → o.post Q (fun _ _ => E) :=
  (wp_iff x E hx Q s).trans ((same_ofVelvetL w).wpD_iff.symm.trans (Act.wpD_iff_eval h))

/-- The search through the listed image of a loop-free program never gives up. -/
theorem eval_loopFree (hx : LoopFree x) (n : Nat) (s : σ) :
    none ∉ Act.eval n (ofVelvetL w) s :=
  Act.eval_noLoop n _ (listed_ofVelvetL w) (noLoop_ofVelvetL w hx) s

/-- **Loop-free listed programs: any fuel, any `E`.** Velvet's `wp` is a check of the
outcomes `eval` lists. -/
theorem wp_iff_eval_loopFree (hx : LoopFree x) (n : Nat) :
    wp E x Q s ↔ ∀ o, some o ∈ Act.eval n (ofVelvetL w) s → o.post Q (fun _ _ => E) :=
  wp_iff_eval w (Or.inr hx) (eval_loopFree w hx n s)

/-- **Velvet's partial `wp` of a listed program** (`E = True`), loops included: every outcome
found with any fuel satisfies the postcondition. This quantifies over all fuel: one fuel
refutes, none proves. -/
theorem wp_true_iff_eval :
    wp True x Q s ↔
      ∀ n o, some o ∈ Act.eval n (ofVelvetL w) s → o.post Q (fun _ _ => True) :=
  (wp_iff x True (Or.inl True.intro) Q s).trans ((same_ofVelvetL w).wpD_iff.symm.trans
    (Act.wpD_true.trans (Act.wlp_iff_forall_eval (listed_ofVelvetL w))))

/-- **Velvet's `wp` of a loop-free listed program is decidable**, for decidable `E` and
postcondition: `eval` at fuel 0 and a check of its list. -/
def decWp (hx : LoopFree x) [Decidable E] [∀ a t, Decidable (Q a t)] :
    Decidable (wp E x Q s) :=
  decidable_of_iff _ (wp_iff_eval_loopFree w hx 0).symm

end eval

/-! ### Examples: loop-free picks, decided -/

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

instance {E : Prop} [Decidable E] {Q : Unit → Nat → Prop} [∀ a t, Decidable (Q a t)] {s : Nat} :
    Decidable (wp E pickNotOne Q s) := decWp pickNotOneL loopFree_pickNotOne

/-- A fact about Velvet's own `wp`, decided: the instance evaluates to `true` from any
state `s` (the `decide` tactic itself needs a closed goal; `wp_pickBelow` uses it). -/
theorem wp_pickNotOne (s : Nat) : wp False pickNotOne (fun _ t => t ≠ 1) s :=
  of_decide_eq_true rfl

/-- And a refutation, decided: the listed outcome `2` is a counterexample. -/
theorem not_wp_pickNotOne (s : Nat) : ¬ wp False pickNotOne (fun _ t => t = 0) s :=
  of_decide_eq_true rfl

/-- Pick `n : Nat` below `3` and add it to the state: an infinite type, three witnesses. -/
def pickBelow : Prog Nat Unit :=
  Prog.pickCont Nat (fun n => n < 3) fun n =>
    Prog.vis (fun s => some ((), s + n)) fun _ => Prog.pure ()

/-- Its listing is `List.range 3`; `Nat` has no `Enum`. -/
def pickBelowL : Listing pickBelow := Listing.range fun _ => .vis fun _ => .pure

theorem eval_pickBelow (n s : Nat) : Act.eval n (ofVelvetL pickBelowL) s =
    [some (.ok () s), some (.ok () (s + 1)), some (.ok () (s + 2))] := rfl

instance {E : Prop} [Decidable E] {Q : Unit → Nat → Prop} [∀ a t, Decidable (Q a t)] {s : Nat} :
    Decidable (wp E pickBelow Q s) :=
  decWp pickBelowL (.pickCont fun _ => .vis fun _ => .pure)

/-- Velvet's own `wp`, decided both ways by `decide`. -/
theorem wp_pickBelow :
    wp False pickBelow (fun _ t => t < 8) 5 ∧ ¬ wp False pickBelow (fun _ t => t < 7) 5 := by
  decide

/-! ### Examples: picks in a loop body -/

/-- One round of `tosses`: stop at `0`; otherwise pick a `Bool`, add one to the state when it
is `true`, and count down. -/
def tossBody : Nat → Prog Nat (ForInStep Nat)
  | 0 => Prog.pure (ForInStep.done 0)
  | k + 1 => Prog.pickCont Bool (fun _ => True) fun b =>
      Prog.vis (fun s => some ((), s + b.toNat)) fun _ => Prog.pure (ForInStep.yield k)

/-- Two tosses of a coin; the state counts the `true`s. A loop that halts. -/
def tosses : Prog Nat Unit := Prog.repeatCont 2 tossBody fun _ => Prog.pure ()

def tossBodyL : (k : Nat) → Listing (tossBody k)
  | 0 => .pure
  | _ + 1 => Listing.pick fun _ => .vis fun _ => .pure

def tossesL : Listing tosses := .repeatCont tossBodyL fun _ => .pure

/-- Fuel 2 is not enough for the three rounds; fuel 3 is, and then the search is exact. -/
theorem eval_tosses : none ∈ Act.eval 2 (ofVelvetL tossesL) 0 ∧
    Act.eval 3 (ofVelvetL tossesL) 0 =
      [some (.ok () 0), some (.ok () 1), some (.ok () 1), some (.ok () 2)] := by decide

/-- The original image halts: the check at fuel 3 is decided. -/
theorem halts_tosses : (ofVelvet tosses).Halts 0 :=
  (halts_ofVelvet_iff_eval tossesL).2 ⟨3, by decide⟩

/-- Total correctness of the original image, from the check at fuel 3. This is not a fact
about Velvet's `wp False`, for which only `wp_false_eval` holds. -/
theorem wp_tosses : (ofVelvet tosses).wp (fun _ t => t ≤ 2) (fun _ _ => False) 0 :=
  (wp_ofVelvet_iff_eval tossesL).2 ⟨3, by decide⟩

/-- One round of `coin`: on `true` stop; on `false` add one to the state and go round. -/
def coinBody : Bool → Prog Nat (ForInStep Unit)
  | true => Prog.pure (ForInStep.done ())
  | false => Prog.vis (fun s => some ((), s + 1)) fun _ => Prog.pure (ForInStep.yield ())

/-- Toss a coin until it shows `true`; the state counts the `false`s. Its image diverges
(`diverges_coin`). -/
def coin : Prog Nat Unit :=
  Prog.repeatCont () (fun _ => Prog.pickCont Bool (fun _ => True) coinBody) fun _ =>
    Prog.pure ()

def coinBodyL : Listing (Prog.pickCont Bool (fun _ => True) coinBody : Prog Nat _) :=
  Listing.pick fun b => match b with
    | true => .pure
    | false => .vis fun _ => .pure

def coinL : Listing coin := .repeatCont (fun _ => coinBodyL) fun _ => .pure

/-- With fuel 2 the search finds the runs of at most one `false`, and gives up on the rest. -/
theorem eval_coin :
    Act.eval 2 (ofVelvetL coinL) 0 = [none, some (.ok () 1), some (.ok () 0)] := rfl

/-- The search gives up on `coin` with every fuel. -/
theorem eval_coin_gives_up (n s : Nat) : none ∈ Act.eval n (ofVelvetL coinL) s := by
  have h : ∀ m s, none ∈ Act.evalLoop
      (fun (_ : Unit) s => Act.eval n (body (ofVelvetL coinBodyL)) s) m () s := by
    intro m
    induction m with
    | zero => exact fun _ => List.mem_singleton.2 rfl
    | succ m ih => exact fun s => List.mem_append_left _ (ih (s + 1))
  exact Act.none_mem_flatMap_evalK.2 (Or.inl (h n s))

/-- So the image of `coin` diverges (`Act.diverges_iff_eval`, all fuel). -/
theorem diverges_coin (s : Nat) : (ofVelvet coin).Diverges s :=
  (same_ofVelvetL coinL).diverges_iff.1
    ((Act.diverges_iff_eval (listed_ofVelvetL coinL)).2 fun n => eval_coin_gives_up n s)

/-- And Velvet's total `wp` holds of no postcondition (`wp_false_eval`). -/
theorem not_wp_false_coin (Q : Unit → Nat → Prop) (s : Nat) : ¬ wp False coin Q s := by
  intro h
  obtain ⟨n, hn, _⟩ := wp_false_eval coinL h
  exact hn (eval_coin_gives_up n s)

/-- Velvet's partial `wp` is refuted by one outcome found at one fuel
(`wp_true_iff_eval`). -/
theorem not_wp_true_coin : ¬ wp True coin (fun _ t => t = 0) 0 := by
  intro h
  have h1 : (Out.ok () 1 : Out Nat Unit Unit).post (fun _ t => t = 0) (fun _ _ => True) :=
    (wp_true_iff_eval coinL).1 h 2 _ (by decide)
  exact absurd h1 (by decide)

/-! ### A program with no listing -/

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

/-- **A pick with infinitely many witnesses has no listing.** `pickThenCount` picks any
`n : Nat`, and no list holds every `Nat`. Its image halts (`wp_false_incomplete`). -/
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

/-- `eval` gives up on the image of `pickThenCount` with every fuel, though the image
halts: out of fuel at 0, and at the pick over `Nat` otherwise. -/
theorem eval_pickThenCount (n : Nat) : none ∈ Act.eval n (ofVelvet pickThenCount) () := by
  cases n with
  | zero => exact List.mem_singleton.2 rfl
  | succ n => exact List.mem_singleton.2 rfl

end Velvet

/-! ## Veil -/

namespace Veil

variable {ρ σ α β τ : Type}

/-- A listing of a Veil action: at every `pickCont`, a list with exactly the witnesses of the
predicate, so each pick has finitely many witnesses. -/
inductive Listing {ρ σ α : Type} : Prog ρ σ α → Type 1 where
  | pure {a : α} : Listing (Prog.pure a : Prog ρ σ α)
  | vis {β : Type} {c : ExecM ρ σ β} {f : β → Prog ρ σ α} (h : ∀ b, Listing (f b)) :
      Listing (Prog.vis c f)
  | pickCont {τ : Type} {p : τ → Prop} {f : τ → Prog ρ σ α} (xs : List τ)
      (hxs : ∀ a, p a ↔ a ∈ xs) (h : ∀ a, Listing (f a)) : Listing (Prog.pickCont τ p f)

/-- A decidable predicate over an enumerated type has a listing. -/
def Listing.pick [Enum τ] {p : τ → Prop} [DecidablePred p] {f : τ → Prog ρ σ α}
    (h : ∀ a, Listing (f a)) : Listing (Prog.pickCont τ p f) :=
  .pickCont (Enum.witnesses p) (fun _ => Enum.mem_witnesses.symm) h

/-- The listed image of a Veil action at theory `r`: `ofVeil` with each choice over a
predicate replaced by the choice over its list. -/
def ofVeilL (r : ρ) : {x : Prog ρ σ α} → Listing x → Act σ Int α
  | _, .pure (a := a) => Act.pure a
  | _, .vis (c := c) h => Act.bind (base (c r)) fun b => ofVeilL r (h b)
  | _, .pickCont xs _ h => Act.bind (Act.pick (.list xs)) fun a => ofVeilL r (h a)

/-- **The listed image has the runs of the image.** -/
theorem same_ofVeilL (r : ρ) : ∀ {x : Prog ρ σ α} (w : Listing x),
    Act.Equiv (ofVeilL r w) (ofVeil r x) := by
  intro x w
  induction w with
  | pure => exact Act.Equiv.refl _
  | vis h ih => exact Act.Equiv.bind (Act.Equiv.refl _) ih
  | @pickCont τ p f xs hxs h ih =>
    exact Act.Equiv.bind
      (Act.Equiv.pick (d := .list xs) (d' := .pred p) (fun a => (hxs a).symm)) ih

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

/-! The listed image. -/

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

/-! Readings of the original image `ofVeil r x`. -/

/-- **The outcomes of the image are those `eval` lists for the listed image**, at any fuel. -/
theorem run_ofVeil_iff_eval {o : Out σ Int α} :
    (ofVeil r x).Run s o ↔ some o ∈ Act.eval n (ofVeilL r w) s :=
  (same_ofVeilL r w).run.symm.trans (run_iff_eval w r n)

/-- **The image halts iff the search of the listed image never gives up**, at any fuel. -/
theorem halts_ofVeil_iff_eval :
    (ofVeil r x).Halts s ↔ none ∉ Act.eval n (ofVeilL r w) s :=
  (same_ofVeilL r w).halts.symm.trans (halts_iff_eval w r n)

/-- **The demonic precondition of the image, by `eval`**, at any fuel and any divergence
postcondition `D`: a search that gave up needs `D`, and every listed outcome satisfies the
postcondition. `D = False` is total correctness, `D = True` partial. -/
theorem wpD_ofVeil_iff_eval {D : Prop} {Q : α → σ → Prop} {E : Int → σ → Prop} :
    (ofVeil r x).wpD D Q E s ↔ (none ∈ Act.eval n (ofVeilL r w) s → D) ∧
      ∀ o, some o ∈ Act.eval n (ofVeilL r w) s → o.post Q E := by
  constructor
  · intro h
    obtain ⟨hh, hw⟩ := h
    refine ⟨fun hn => ?_, fun o ho => hw o ((run_ofVeil_iff_eval w r n).2 ho)⟩
    rcases hh with hD | hh
    · exact hD
    · exact absurd hn ((halts_ofVeil_iff_eval w r n).1 hh)
  · intro h
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, fun o ho => h2 o ((run_ofVeil_iff_eval w r n).1 ho)⟩
    by_cases hn : none ∈ Act.eval n (ofVeilL r w) s
    · exact Or.inl (h1 hn)
    · exact Or.inr ((halts_ofVeil_iff_eval w r n).2 hn)

/-! Veil's own readings. -/

/-- **Veil's demonic `wp` of a listed action, by `eval`** at any fuel: a search that gave up
needs `D`, and every listed outcome satisfies the postcondition, with `hd` for an exception.
`DemonSucc`, `DemonFail` and `IgnoreEx hd` are `D = True`. -/
theorem wpD_iff_eval (hd : Int → Prop) (D : Prop) (Q : α → ρ → σ → Prop) :
    wpD hd D x Q r s ↔ (none ∈ Act.eval n (ofVeilL r w) s → D) ∧
      ∀ o, some o ∈ Act.eval n (ofVeilL r w) s →
        o.post (fun a t => Q a r t) (fun e _ => hd e) :=
  (wpD_iff hd D x Q r s).trans (wpD_ofVeil_iff_eval w r n)

/-- **Veil's angelic reading of a listed action, by `eval`** at any fuel: some listed outcome
satisfies the postcondition. -/
theorem wpAng_iff_eval (hd : Int → Prop) (Q : α → ρ → σ → Prop) :
    wpAng hd False x Q r s ↔ ∃ o, some o ∈ Act.eval n (ofVeilL r w) s ∧
      o.post (fun a t => Q a r t) (fun e _ => hd e) := by
  refine (wpAng_iff hd x Q r s).trans ?_
  constructor
  · intro h
    obtain ⟨o, ho, hp⟩ := h
    exact ⟨o, (run_ofVeil_iff_eval w r n).1 ho, hp⟩
  · intro h
    obtain ⟨o, ho, hp⟩ := h
    exact ⟨o, (run_ofVeil_iff_eval w r n).2 ho, hp⟩

/-- **Veil's transitions of a listed action are the results `eval` lists**, at any fuel. -/
theorem toTransition_iff_eval {s' : σ} :
    toTransition x r s s' ↔ ∃ a, some (Out.ok a s') ∈ Act.eval n (ofVeilL r w) s := by
  refine (toTransition_iff x r s s').trans ?_
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, (run_ofVeil_iff_eval w r n).1 ha⟩
  · intro h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, (run_ofVeil_iff_eval w r n).2 ha⟩

/-- **Veil's demonic `wp` of a listed action is decidable**, for decidable `hd`, `D` and
postcondition: `eval` at fuel 0 and a check of its list. -/
def decWpD (hd : Int → Prop) (D : Prop) (Q : α → ρ → σ → Prop) [DecidablePred hd]
    [Decidable D] [∀ a t, Decidable (Q a r t)] [DecidableEq σ] [DecidableEq α] :
    Decidable (wpD hd D x Q r s) :=
  decidable_of_iff _ (wpD_iff_eval w r 0 hd D Q).symm

/-- **Veil's angelic reading of a listed action is decidable.** -/
def decWpAng (hd : Int → Prop) (Q : α → ρ → σ → Prop) [DecidablePred hd]
    [∀ a t, Decidable (Q a r t)] : Decidable (wpAng hd False x Q r s) :=
  decidable_of_iff _ (wpAng_iff_eval w r 0 hd Q).symm

/-- **Veil's transition relation of a listed action is decidable**, for a state type with
decidable equality. -/
def decToTransition [DecidableEq σ] {s' : σ} : Decidable (toTransition x r s s') :=
  decidable_of_iff (∃ o, some o ∈ Act.eval 0 (ofVeilL r w) s ∧
      o.post (fun _ t => t = s') (fun _ _ => False)) <| by
    refine Iff.trans ?_ (toTransition_iff_eval w r 0).symm
    constructor
    · intro h
      obtain ⟨o, ho, hp⟩ := h
      cases o with
      | ok a t =>
        have ht : t = s' := hp
        exact ⟨a, ht ▸ ho⟩
      | err e t => exact False.elim hp
    · intro h
      obtain ⟨a, ha⟩ := h
      exact ⟨_, ha, rfl⟩

end eval

/-! ### Examples, decided -/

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

instance {s s' : Bool} : Decidable (toTransition flip () s s') := decToTransition flipL ()

/-- Facts about Veil's own `toTransition`, decided. -/
theorem toTransition_flip :
    toTransition flip () false true ∧ ¬ toTransition flip () false false := by decide

/-- Pick a function `f : Fin 2 → Bool` with `f 0 ≠ f 1` and store its two values. The pick is
over `Enum (Fin 2 → Bool)`: four functions, two witnesses. -/
def pickFun : Prog Unit (Bool × Bool) Unit :=
  Prog.pickCont (Fin 2 → Bool) (fun f => f 0 ≠ f 1) fun f =>
    Prog.vis (fun _ _ => DivM.res (Except.ok (), (f 0, f 1))) fun _ => Prog.pure ()

def pickFunL : Listing pickFun := Listing.pick fun _ => .vis fun _ => .pure

theorem eval_pickFun (n : Nat) (s : Bool × Bool) : Act.eval n (ofVeilL () pickFunL) s =
    [some (.ok () (false, true)), some (.ok () (true, false))] := rfl

instance {s s' : Bool × Bool} : Decidable (toTransition pickFun () s s') :=
  decToTransition pickFunL ()

instance {hd : Int → Prop} [DecidablePred hd] {D : Prop} [Decidable D]
    {Q : Unit → Unit → Bool × Bool → Prop} [∀ a t, Decidable (Q a () t)] {s : Bool × Bool} :
    Decidable (wpD hd D pickFun Q () s) := decWpD pickFunL () hd D Q

/-- Veil's transitions of `pickFun`, decided. -/
theorem toTransition_pickFun :
    toTransition pickFun () (false, false) (true, false) ∧
      ¬ toTransition pickFun () (false, false) (true, true) := by decide

/-- Veil's demonic `wp` of `pickFun` at `DemonFail`, decided both ways. -/
theorem wpD_pickFun :
    wpD (fun _ => False) True pickFun (fun _ _ t => t.1 ≠ t.2) () (false, false) ∧
      ¬ wpD (fun _ => False) True pickFun (fun _ _ t => t.1 = true) () (false, false) := by
  decide

end Veil

end Composed
