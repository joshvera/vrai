import Composed.Act
import Std.Do

/-!
# Act up to its runs: a lawful monad

`Act` is syntax, so `pure a >>= f` and `f a` are different programs and no monad law holds as
an equation. Two programs are *equivalent* (`Act.Equiv`) when they have the same finite runs
(`Run`) and halt from the same states (`Halts`). Every reading of `Act.lean` (`wlp`, `wpD`,
`wp`, `wpA`, `toTransition`, `Errs`, `Diverges`) is defined from these two predicates, so
equivalent programs have the same readings (`Equiv.wpD_iff` and its siblings).

This file proves that the equivalence is a congruence for `bind` (`Equiv.bind`) and for
`loop` (`Equiv.loop`), that the monad laws and the loop unfolding hold up to it, and then
takes the quotient `Sem σ ε α`. On `Sem`:

* `pure`, `bind` and `loop` are defined through the congruences, so the syntax maps onto
  them (`mk_bind`, `mk_loop`, `mk_pure`);
* the monad laws are equations, and `Sem σ ε` is a `LawfulMonad`;
* `loop k a = k a >>= again k` is an equation (`loop_unfold`): the fixpoint equation of
  Kleisli iteration (leastness is not stated on `Sem`; it is `Run` and `Halts` being
  inductive, used through `wlp_loop_inv` and `wpD_loop_var`);
* each reading of `Act` is lifted (`Sem.wpD`, `Sem.wlp`, `Sem.wpA`, `Sem.Halts`, `Sem.Run`),
  with `wpD_mk` and its siblings stating that the lift computes the reading of any
  representative;
* `Std.Do.WP` is the total-correctness reading `wp = wpD False`, at post shape
  `.except ε (.arg σ .pure)` (that of `EStateM ε σ`), and it is a `WPMonad`: Lean's
  `mvcgen` and Hoare triples `⦃P⦄ x ⦃Q⦄` apply to `Sem`, and `triple_iff` says the
  triple is `P s → wp x Q E s`. `Composed.SemWP` gives the same reading to the other
  framework, `Std.WP` (`vcgen`). `Partial σ ε` is `Sem σ ε` with the partial-correctness
  reading `wlp = wpD True` as its `Std.Do` interpretation.

`Equiv` is exactly what the `wpD` readings observe (`equiv_iff_wpD`), but finer than what
total correctness alone observes: `wp_not_injective` gives two classes with the same `wp`
for every postcondition. `eval` does not descend to `Sem` (a choice over a predicate and a
list with the same members are equivalent, and `eval` tells them apart), so translation
validation stays on `Act`.

Bind and loop on the quotient take functions into `Sem`, so they pick representatives with
`Quotient.out` (`Classical.choice`); `mk_bind` and `mk_loop` show the choice is invisible.
-/

namespace Composed

namespace Act

variable {σ ε α β γ : Type}

/-- Equivalence of programs: the same finite runs from every state, and halting from the same
states. -/
def Equiv (x y : Act σ ε α) : Prop :=
  (∀ s o, x.Run s o ↔ y.Run s o) ∧ ∀ s, x.Halts s ↔ y.Halts s

namespace Equiv

@[refl] theorem refl (x : Act σ ε α) : Equiv x x := ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem symm {x y : Act σ ε α} (h : Equiv x y) : Equiv y x :=
  ⟨fun s o => (h.1 s o).symm, fun s => (h.2 s).symm⟩

theorem trans {x y z : Act σ ε α} (h : Equiv x y) (h' : Equiv y z) : Equiv x z :=
  ⟨fun s o => (h.1 s o).trans (h'.1 s o), fun s => (h.2 s).trans (h'.2 s)⟩

theorem run {x y : Act σ ε α} (h : Equiv x y) {s : σ} {o : Out σ ε α} :
    x.Run s o ↔ y.Run s o := h.1 s o

theorem halts {x y : Act σ ε α} (h : Equiv x y) {s : σ} : x.Halts s ↔ y.Halts s := h.2 s

/-! ### Readings are invariant -/

theorem wlp_iff {x y : Act σ ε α} (h : Equiv x y) {Q : α → σ → Prop} {E : ε → σ → Prop}
    {s : σ} : x.wlp Q E s ↔ y.wlp Q E s :=
  ⟨fun hx o ho => hx o (h.run.2 ho), fun hy o ho => hy o (h.run.1 ho)⟩

theorem wpD_iff {x y : Act σ ε α} (h : Equiv x y) {D : Prop} {Q : α → σ → Prop}
    {E : ε → σ → Prop} {s : σ} : x.wpD D Q E s ↔ y.wpD D Q E s :=
  and_congr (or_congr Iff.rfl h.halts) h.wlp_iff

theorem wpA_iff {x y : Act σ ε α} (h : Equiv x y) {Q : α → σ → Prop} {E : ε → σ → Prop}
    {s : σ} : x.wpA Q E s ↔ y.wpA Q E s :=
  ⟨fun ⟨o, ho, hp⟩ => ⟨o, h.run.1 ho, hp⟩, fun ⟨o, ho, hp⟩ => ⟨o, h.run.2 ho, hp⟩⟩

theorem toTransition_iff {x y : Act σ ε α} (h : Equiv x y) {s s' : σ} :
    x.toTransition s s' ↔ y.toTransition s s' :=
  ⟨fun ⟨a, ha⟩ => ⟨a, h.run.1 ha⟩, fun ⟨a, ha⟩ => ⟨a, h.run.2 ha⟩⟩

theorem errs_iff {x y : Act σ ε α} (h : Equiv x y) {s : σ} : x.Errs s ↔ y.Errs s :=
  ⟨fun ⟨e, s', he⟩ => ⟨e, s', h.run.1 he⟩, fun ⟨e, s', he⟩ => ⟨e, s', h.run.2 he⟩⟩

theorem diverges_iff {x y : Act σ ε α} (h : Equiv x y) {s : σ} :
    x.Diverges s ↔ y.Diverges s := not_congr h.halts

/-- A constructive converse of the `_iff` lemmas: the same `wpA` for every postcondition and
the same `wp` for the trivial one give `Equiv`. -/
theorem of_readings {x y : Act σ ε α}
    (hA : ∀ Q E s, x.wpA Q E s ↔ y.wpA Q E s)
    (hT : ∀ s, x.wp (fun _ _ => True) (fun _ _ => True) s ↔
      y.wp (fun _ _ => True) (fun _ _ => True) s) : Equiv x y := by
  refine ⟨fun s o => ?_, fun s => ?_⟩
  · have key : ∀ {z : Act σ ε α}, z.wpA (fun a t => Out.ok a t = o) (fun e t => Out.err e t = o) s
        ↔ z.Run s o := by
      intro z
      constructor
      · rintro ⟨o', ho', hp⟩
        cases o' with
        | ok a t =>
          have hp' : Out.ok a t = o := hp
          subst hp'
          exact ho'
        | err e t =>
          have hp' : Out.err e t = o := hp
          subst hp'
          exact ho'
      · intro ho
        refine ⟨o, ho, ?_⟩
        cases o with
        | ok a t => exact rfl
        | err e t => exact rfl
    exact key.symm.trans ((hA _ _ s).trans key)
  · have hT' := hT s
    constructor
    · intro hx
      exact wp_halts (hT'.1 ⟨Or.inr hx, fun o _ => by cases o <;> exact True.intro⟩)
    · intro hy
      exact wp_halts (hT'.2 ⟨Or.inr hy, fun o _ => by cases o <;> exact True.intro⟩)

/-- **`Equiv` is `wpD`-extensionality.** Two programs are equivalent iff they have the same
`wpD D` for every `D` and postcondition. `D = True` (`wlp`) sees the runs and `D = False`
(`wp`) sees halting. (`wp_not_injective` shows `D = False` alone is not enough.) -/
theorem _root_.Composed.Act.equiv_iff_wpD {x y : Act σ ε α} :
    Equiv x y ↔ ∀ D Q E s, x.wpD D Q E s ↔ y.wpD D Q E s := by
  constructor
  · intro h D Q E s
    exact h.wpD_iff
  · intro h
    have runs : ∀ {x y : Act σ ε α}, (∀ D Q E s, x.wpD D Q E s ↔ y.wpD D Q E s) →
        ∀ s o, x.Run s o → y.Run s o := by
      intro x y h s o hx
      apply Classical.byContradiction
      intro hy
      have hwy : y.wpD True (fun a t => Out.ok a t ≠ o) (fun e t => Out.err e t ≠ o) s := by
        refine ⟨Or.inl True.intro, fun o' ho' => ?_⟩
        cases o' with
        | ok a t => exact fun heq => hy (heq ▸ ho')
        | err e t => exact fun heq => hy (heq ▸ ho')
      have hwx := ((h True _ _ s).2 hwy).2 o hx
      cases o with
      | ok a t => exact hwx rfl
      | err e t => exact hwx rfl
    have halts : ∀ {x y : Act σ ε α}, (∀ D Q E s, x.wpD D Q E s ↔ y.wpD D Q E s) →
        ∀ s, x.Halts s → y.Halts s := by
      intro x y h s hx
      have hw : x.wpD False (fun _ _ => True) (fun _ _ => True) s :=
        ⟨Or.inr hx, fun o _ => by cases o <;> exact True.intro⟩
      exact wp_halts ((h False _ _ s).1 hw)
    have h' : ∀ D Q E s, y.wpD D Q E s ↔ x.wpD D Q E s := fun D Q E s => (h D Q E s).symm
    exact ⟨fun s o => ⟨runs h s o, runs h' s o⟩, fun s => ⟨halts h s, halts h' s⟩⟩

/-! ### Congruences -/

/-- **Congruence for `bind`.** -/
theorem bind {x x' : Act σ ε α} {f f' : α → Act σ ε β} (hx : Equiv x x')
    (hf : ∀ a, Equiv (f a) (f' a)) : Equiv (Act.bind x f) (Act.bind x' f') := by
  refine ⟨fun s o => ?_, fun s => ?_⟩
  · rw [run_bind, run_bind]
    constructor
    · rintro (⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩)
      · exact Or.inl ⟨a, s', hx.run.1 h1, (hf a).run.1 h2⟩
      · exact Or.inr ⟨e, s', hx.run.1 h1, h2⟩
    · rintro (⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩)
      · exact Or.inl ⟨a, s', hx.run.2 h1, (hf a).run.2 h2⟩
      · exact Or.inr ⟨e, s', hx.run.2 h1, h2⟩
  · rw [halts_bind, halts_bind]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hx.halts.1 h1, fun a s' ho => (hf a).halts.1 (h2 a s' (hx.run.2 ho))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hx.halts.2 h1, fun a s' ho => (hf a).halts.2 (h2 a s' (hx.run.1 ho))⟩

private theorem run_loop_aux :
    ∀ {α : Type} {x : Act σ ε α} {s : σ} {o : Out σ ε α}, x.Run s o →
    ∀ (k k' : γ → Act σ ε (γ ⊕ α)), (∀ a, Equiv (k a) (k' a)) →
    ∀ (a : γ), (x = Act.loop k a ∨ x = Act.bind (k a) (again k)) →
      (Act.loop k' a).Run s o := by
  intro α x s o h
  induction h with
  | step _ =>
    intro k k' _ a heq
    rcases heq with heq | heq <;> cases heq
  | @bindOk _ _ _ _ _ s' r _ hx hf _ ihf =>
    intro k k' hk a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      refine Run.loop (Run.bindOk ((hk a).run.1 hx) ?_)
      cases r with
      | inl a' => exact ihf k k' hk a' (Or.inl rfl)
      | inr b => exact hf
  | bindErr hx _ =>
    intro k k' hk a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      exact Run.loop (Run.bindErr ((hk a).run.1 hx))
  | loop _ ih =>
    intro k k' hk a heq
    rcases heq with heq | heq
    · cases heq
      exact ih k k' hk a (Or.inr rfl)
    · cases heq

private theorem halts_loop_aux :
    ∀ {α : Type} {x : Act σ ε α} {s : σ}, x.Halts s →
    ∀ (k k' : γ → Act σ ε (γ ⊕ α)), (∀ a, Equiv (k a) (k' a)) →
    ∀ (a : γ), (x = Act.loop k a ∨ x = Act.bind (k a) (again k)) →
      (Act.loop k' a).Halts s := by
  intro α x s h
  induction h with
  | step =>
    intro k k' _ a heq
    rcases heq with heq | heq <;> cases heq
  | bind hx hf _ ihf =>
    intro k k' hk a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      refine Halts.loop (Halts.bind ((hk a).halts.1 hx) fun r s' hr => ?_)
      have hr' := (hk a).run.2 hr
      cases r with
      | inl a' => exact ihf (Sum.inl a') s' hr' k k' hk a' (Or.inl rfl)
      | inr b => exact Halts.step
  | loop _ ih =>
    intro k k' hk a heq
    rcases heq with heq | heq
    · cases heq
      exact ih k k' hk a (Or.inr rfl)
    · cases heq

/-- **Congruence for `loop`.** Equivalent bodies give equivalent loops. Proved by induction on
the runs and on the halting derivations of the loop, since a loop is not structurally smaller
than its unfolding. -/
theorem loop {k k' : α → Act σ ε (α ⊕ β)} (hk : ∀ a, Equiv (k a) (k' a)) (a : α) :
    Equiv (Act.loop k a) (Act.loop k' a) :=
  ⟨fun _ _ => ⟨fun h => run_loop_aux h k k' hk a (Or.inl rfl),
      fun h => run_loop_aux h k' k (fun a => (hk a).symm) a (Or.inl rfl)⟩,
    fun _ => ⟨fun h => halts_loop_aux h k k' hk a (Or.inl rfl),
      fun h => halts_loop_aux h k' k (fun a => (hk a).symm) a (Or.inl rfl)⟩⟩

/-! ### The monad laws and the loop unfolding, up to equivalence -/

theorem pure_bind (a : α) (f : α → Act σ ε β) : Equiv (Act.bind (Act.pure a) f) (f a) := by
  refine ⟨fun s o => ?_, fun s => ?_⟩
  · rw [run_bind]
    constructor
    · rintro (⟨a', s', h1, h2⟩ | ⟨e, s', h1, _⟩)
      · have h := run_pure.1 h1
        cases h
        exact h2
      · cases run_pure.1 h1
    · intro h
      exact Or.inl ⟨a, s, run_pure.2 rfl, h⟩
  · rw [halts_bind]
    constructor
    · rintro ⟨_, h2⟩
      exact h2 a s (run_pure.2 rfl)
    · intro h
      refine ⟨Halts.step, fun a' s' ho => ?_⟩
      cases run_pure.1 ho
      exact h

theorem bind_pure (x : Act σ ε α) : Equiv (Act.bind x Act.pure) x := by
  refine ⟨fun s o => ?_, fun s => ?_⟩
  · rw [run_bind]
    constructor
    · rintro (⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩)
      · cases run_pure.1 h2
        exact h1
      · subst h2
        exact h1
    · intro h
      cases o with
      | ok a s' => exact Or.inl ⟨a, s', h, run_pure.2 rfl⟩
      | err e s' => exact Or.inr ⟨e, s', h, rfl⟩
  · rw [halts_bind]
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => Halts.step⟩⟩

theorem bind_assoc (x : Act σ ε α) (f : α → Act σ ε β) (g : β → Act σ ε γ) :
    Equiv (Act.bind (Act.bind x f) g) (Act.bind x fun a => Act.bind (f a) g) := by
  refine ⟨fun s o => ?_, fun s => ?_⟩
  · constructor
    · intro h
      rcases run_bind.1 h with ⟨b, s'', h12, h3⟩ | ⟨e, s'', h12, h3⟩
      · rcases run_bind.1 h12 with ⟨a, s', h1, h2⟩ | ⟨e, s', _, h2⟩
        · exact Run.bindOk h1 (Run.bindOk h2 h3)
        · cases h2
      · subst h3
        rcases run_bind.1 h12 with ⟨a, s', h1, h2⟩ | ⟨e', s', h1, h2⟩
        · exact Run.bindOk h1 (Run.bindErr h2)
        · cases h2
          exact Run.bindErr h1
    · intro h
      rcases run_bind.1 h with ⟨a, s', h1, h23⟩ | ⟨e, s', h1, h3⟩
      · rcases run_bind.1 h23 with ⟨b, s'', h2, h3⟩ | ⟨e, s'', h2, h3⟩
        · exact Run.bindOk (Run.bindOk h1 h2) h3
        · subst h3
          exact Run.bindErr (Run.bindOk h1 h2)
      · subst h3
        exact Run.bindErr (Run.bindErr h1)
  · simp only [halts_bind, run_bind]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun a s' ho => ⟨h2 a s' ho,
        fun b s'' hb => h3 b s'' (Or.inl ⟨a, s', ho, hb⟩)⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun a s' ho => (h2 a s' ho).1⟩, fun b s'' hb => ?_⟩
      rcases hb with ⟨a, s', ho, hb⟩ | ⟨e, s', _, hb⟩
      · exact (h2 a s' ho).2 b s'' hb
      · cases hb

/-- A loop is equivalent to its unfolding. -/
theorem loop_unfold (k : α → Act σ ε (α ⊕ β)) (a : α) :
    Equiv (Act.loop k a) (Act.bind (k a) (again k)) :=
  ⟨fun _ _ => run_loop, fun _ => halts_loop⟩

end Equiv

/-- The setoid of programs up to `Equiv`. -/
instance setoid (σ ε α : Type) : Setoid (Act σ ε α) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end Act

/-- **The semantic monad.** Programs up to their runs and halting. -/
def Sem (σ ε α : Type) : Type 1 := Quotient (Act.setoid σ ε α)

namespace Sem

open Act

variable {σ ε α β γ : Type}

/-- The class of a program. -/
def mk (x : Act σ ε α) : Sem σ ε α := Quotient.mk _ x

theorem mk_eq_mk {x y : Act σ ε α} : mk x = mk y ↔ Act.Equiv x y :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem ind {P : Sem σ ε α → Prop} (h : ∀ x, P (mk x)) (q : Sem σ ε α) : P q :=
  Quotient.ind h q

/-- A representative, chosen. -/
noncomputable def out (q : Sem σ ε α) : Act σ ε α := Classical.choose (Quotient.exists_rep q)

@[simp] theorem mk_out (q : Sem σ ε α) : mk q.out = q :=
  Classical.choose_spec (Quotient.exists_rep q)

theorem out_mk (x : Act σ ε α) : Act.Equiv (mk x).out x := mk_eq_mk.1 (mk_out (mk x))

/-- Return `a`. -/
def pure (a : α) : Sem σ ε α := mk (Act.pure a)

/-- Sequencing: run a representative of `q`, then a representative of `f a`. -/
noncomputable def bind (q : Sem σ ε α) (f : α → Sem σ ε β) : Sem σ ε β :=
  Quotient.liftOn q (fun x => mk (Act.bind x fun a => (f a).out))
    (fun _ _ h => mk_eq_mk.2 (Equiv.bind h fun _ => Equiv.refl _))

/-- The loop on classes: the loop of representatives of the body. -/
noncomputable def loop (k : α → Sem σ ε (α ⊕ β)) (a : α) : Sem σ ε β :=
  mk (Act.loop (fun a => (k a).out) a)

noncomputable instance : Monad (Sem σ ε) where
  pure := Sem.pure
  bind := Sem.bind

theorem pure_def (a : α) : (Pure.pure a : Sem σ ε α) = mk (Act.pure a) := rfl
theorem bind_def (q : Sem σ ε α) (f : α → Sem σ ε β) : q >>= f = Sem.bind q f := rfl

/-- The syntax maps onto the quotient: `mk` is a monad morphism. -/
@[simp] theorem mk_pure (a : α) : mk (Act.pure a : Act σ ε α) = Pure.pure a := rfl

@[simp] theorem mk_bind (x : Act σ ε α) (f : α → Act σ ε β) :
    mk (Act.bind x f) = mk x >>= fun a => mk (f a) :=
  mk_eq_mk.2 (Equiv.bind (Equiv.refl x) fun a => (out_mk (f a)).symm)

@[simp] theorem mk_loop (k : α → Act σ ε (α ⊕ β)) (a : α) :
    mk (Act.loop k a) = loop (fun a => mk (k a)) a :=
  mk_eq_mk.2 (Equiv.loop (fun a => (out_mk (k a)).symm) a)

theorem bind_mk (x : Act σ ε α) (f : α → Sem σ ε β) :
    mk x >>= f = mk (Act.bind x fun a => (f a).out) := rfl

/-- **The monad laws hold as equations.** -/
instance : LawfulMonad (Sem σ ε) := LawfulMonad.mk' (Sem σ ε)
  (id_map := fun q => by
    induction q using ind with
    | h x =>
      show mk x >>= (fun a => mk (Act.pure (id a))) = mk x
      rw [← mk_bind]
      exact mk_eq_mk.2 (Equiv.bind_pure x))
  (pure_bind := fun a f => by
    show mk (Act.pure a) >>= f = f a
    rw [bind_mk]
    conv => rhs; rw [← mk_out (f a)]
    exact mk_eq_mk.2 (Equiv.pure_bind a _))
  (bind_assoc := fun q f g => by
    induction q using ind with
    | h x =>
      rw [bind_mk, bind_mk, bind_mk]
      refine mk_eq_mk.2 ((Equiv.bind_assoc _ _ _).trans
        (Equiv.bind (Equiv.refl x) fun a => ?_))
      conv => rhs; rw [show f a = mk (f a).out from (mk_out _).symm]
      rw [bind_mk]
      exact (out_mk _).symm)

/-- What follows one round of a loop, on classes. -/
noncomputable def again (k : α → Sem σ ε (α ⊕ β)) : α ⊕ β → Sem σ ε β
  | .inl a => loop k a
  | .inr b => Pure.pure b

/-- **The fixpoint equation of Kleisli iteration**: a loop is its unfolding, as an equation. -/
theorem loop_unfold (k : α → Sem σ ε (α ⊕ β)) (a : α) :
    loop k a = k a >>= again k := by
  conv => rhs; rw [← mk_out (k a)]
  rw [bind_mk]
  refine mk_eq_mk.2 ((Equiv.loop_unfold _ a).trans (Equiv.bind (Equiv.refl _) fun r => ?_))
  cases r with
  | inl a' => exact (out_mk _).symm
  | inr b => exact (out_mk _).symm

/-! ## Readings on classes -/

/-- Some finite run from `s` ends in `o`. -/
def Run (q : Sem σ ε α) (s : σ) (o : Out σ ε α) : Prop :=
  Quotient.liftOn q (fun x => x.Run s o) fun _ _ h => propext h.run

/-- Every run from `s` is finite. -/
def Halts (q : Sem σ ε α) (s : σ) : Prop :=
  Quotient.liftOn q (fun x => x.Halts s) fun _ _ h => propext h.halts

def wlp (q : Sem σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  Quotient.liftOn q (fun x => x.wlp Q E s) fun _ _ h => propext h.wlp_iff

def wpD (D : Prop) (q : Sem σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  Quotient.liftOn q (fun x => x.wpD D Q E s) fun _ _ h => propext h.wpD_iff

/-- Total correctness. -/
abbrev wp (q : Sem σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  q.wpD False Q E s

def wpA (q : Sem σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  Quotient.liftOn q (fun x => x.wpA Q E s) fun _ _ h => propext h.wpA_iff

@[simp] theorem run_mk {x : Act σ ε α} {s : σ} {o : Out σ ε α} :
    (mk x).Run s o ↔ x.Run s o := Iff.rfl
@[simp] theorem halts_mk {x : Act σ ε α} {s : σ} : (mk x).Halts s ↔ x.Halts s := Iff.rfl
@[simp] theorem wlp_mk {x : Act σ ε α} {Q : α → σ → Prop} {E : ε → σ → Prop} {s : σ} :
    (mk x).wlp Q E s ↔ x.wlp Q E s := Iff.rfl
@[simp] theorem wpD_mk {D : Prop} {x : Act σ ε α} {Q : α → σ → Prop} {E : ε → σ → Prop}
    {s : σ} : (mk x).wpD D Q E s ↔ x.wpD D Q E s := Iff.rfl
@[simp] theorem wpA_mk {x : Act σ ε α} {Q : α → σ → Prop} {E : ε → σ → Prop} {s : σ} :
    (mk x).wpA Q E s ↔ x.wpA Q E s := Iff.rfl

/-- Classes are equal iff they have the same `wpD` for every `D` (`equiv_iff_wpD`). -/
theorem ext_wpD {p q : Sem σ ε α} : p = q ↔ ∀ D Q E s, p.wpD D Q E s ↔ q.wpD D Q E s := by
  induction p using ind with
  | h x =>
    induction q using ind with
    | h y => exact mk_eq_mk.trans Act.equiv_iff_wpD

/-- A constructive variant: the same `wpA` everywhere and the same termination. -/
theorem ext_readings {p q : Sem σ ε α}
    (hA : ∀ Q E s, p.wpA Q E s ↔ q.wpA Q E s)
    (hT : ∀ s, p.wp (fun _ _ => True) (fun _ _ => True) s ↔
      q.wp (fun _ _ => True) (fun _ _ => True) s) : p = q := by
  induction p using ind with
  | h x =>
    induction q using ind with
    | h y => exact mk_eq_mk.2 (Equiv.of_readings hA hT)

theorem wpD_pure {D : Prop} {a : α} {Q : α → σ → Prop} {E : ε → σ → Prop} {s : σ} :
    (Pure.pure a : Sem σ ε α).wpD D Q E s ↔ Q a s := Act.wpD_pure

/-- `wpD` of a bind, on classes. -/
theorem wpD_bind {D : Prop} {q : Sem σ ε α} {f : α → Sem σ ε β} {Q : β → σ → Prop}
    {E : ε → σ → Prop} {s : σ} :
    (q >>= f).wpD D Q E s ↔ q.wpD D (fun a s' => (f a).wpD D Q E s') E s := by
  induction q using ind with
  | h x =>
    rw [bind_mk, wpD_mk, Act.wpD_bind, wpD_mk]
    constructor <;> intro h <;>
      refine Act.wpD_mono (fun a t ht => ?_) (fun _ _ he => he) h
    · rw [← mk_out (f a)]; exact ht
    · rw [← mk_out (f a)] at ht; exact ht

theorem wlp_bind {q : Sem σ ε α} {f : α → Sem σ ε β} {Q : β → σ → Prop}
    {E : ε → σ → Prop} {s : σ} :
    (q >>= f).wlp Q E s ↔ q.wlp (fun a s' => (f a).wlp Q E s') E s := by
  induction q using ind with
  | h x =>
    rw [bind_mk, wlp_mk, Act.wlp_bind, wlp_mk]
    constructor <;> intro h <;> refine Act.wlp_mono (fun a t ht => ?_) (fun _ _ he => he) h
    · rw [← mk_out (f a)]; exact ht
    · rw [← mk_out (f a)] at ht; exact ht

theorem wpA_bind {q : Sem σ ε α} {f : α → Sem σ ε β} {Q : β → σ → Prop}
    {E : ε → σ → Prop} {s : σ} :
    (q >>= f).wpA Q E s ↔ q.wpA (fun a s' => (f a).wpA Q E s') E s := by
  induction q using ind with
  | h x =>
    rw [bind_mk, wpA_mk, Act.wpA_bind, wpA_mk]
    constructor <;> intro h <;> refine Act.wpA_mono (fun a t ht => ?_) (fun _ _ he => he) h
    · rw [← mk_out (f a)]; exact ht
    · rw [← mk_out (f a)] at ht; exact ht

/-- `wpD` is conjunctive in the postcondition. -/
theorem wpD_and {D : Prop} {q : Sem σ ε α} {Q Q' : α → σ → Prop} {E E' : ε → σ → Prop}
    {s : σ} :
    q.wpD D (fun a t => Q a t ∧ Q' a t) (fun e t => E e t ∧ E' e t) s ↔
      q.wpD D Q E s ∧ q.wpD D Q' E' s := by
  induction q using ind with
  | h x =>
    simp only [wpD_mk, Act.wpD, Act.wlp]
    constructor
    · rintro ⟨hh, hw⟩
      refine ⟨⟨hh, fun o ho => ?_⟩, ⟨hh, fun o ho => ?_⟩⟩ <;>
        · have := hw o ho
          cases o with
          | ok a t => first | exact this.1 | exact this.2
          | err e t => first | exact this.1 | exact this.2
    · rintro ⟨⟨hh, hw⟩, ⟨_, hw'⟩⟩
      refine ⟨hh, fun o ho => ?_⟩
      have h1 := hw o ho
      have h2 := hw' o ho
      cases o with
      | ok a t => exact ⟨h1, h2⟩
      | err e t => exact ⟨h1, h2⟩

end Sem

/-! ## `Std.Do`: the weakest-precondition interpretation -/

namespace Sem

open Std.Do

variable {σ ε α β : Type}

/-- `wpD D` as a `Std.Do` predicate transformer at the post shape of `EStateM ε σ`. -/
def predTransD (D : Prop) (q : Sem σ ε α) : PredTrans (.except ε (.arg σ .pure)) α where
  trans Q := fun s => ⟨q.wpD D (fun a t => (Q.1 a t).down) (fun e t => (Q.2.1 e t).down) s⟩
  conjunctiveRaw := by
    intro Q₁ Q₂
    apply SPred.bientails.of_eq
    funext s
    apply ULift.ext
    apply propext
    exact wpD_and

theorem predTransD_apply {D : Prop} {q : Sem σ ε α}
    {Q : PostCond α (.except ε (.arg σ .pure))} {s : σ} :
    ((predTransD D q).apply Q s).down ↔
      q.wpD D (fun a t => (Q.1 a t).down) (fun e t => (Q.2.1 e t).down) s := Iff.rfl

theorem predTransD_pure {D : Prop} (a : α) :
    predTransD D (Pure.pure a : Sem σ ε α) = Pure.pure a := by
  ext Q s
  exact wpD_pure

theorem predTransD_bind {D : Prop} (q : Sem σ ε α) (f : α → Sem σ ε β) :
    predTransD D (q >>= f) = (predTransD D q >>= fun a => predTransD D (f a)) := by
  ext Q s
  exact wpD_bind

/-- **`Std.Do.WP` for `Sem`**: `wp⟦q⟧` is total correctness, `Sem.wp = wpD False`. -/
instance instWP : WP (Sem σ ε) (.except ε (.arg σ .pure)) where
  wp := predTransD False

/-- `wp` is a monad morphism into predicate transformers, so `mvcgen` applies. -/
instance instWPMonad : WPMonad (Sem σ ε) (.except ε (.arg σ .pure)) where
  wp_pure := predTransD_pure
  wp_bind := predTransD_bind

/-- **Adequacy.** `Std.Do`'s `wp` is the semantic total-correctness `wp`. -/
theorem wp_apply {q : Sem σ ε α} {Q : PostCond α (.except ε (.arg σ .pure))} {s : σ} :
    ((WP.wp q).apply Q s).down ↔
      q.wp (fun a t => (Q.1 a t).down) (fun e t => (Q.2.1 e t).down) s := Iff.rfl

/-- On a representative, `Std.Do`'s `wp` is `Act.wp`: halting, and every outcome in the
postcondition. -/
theorem wp_apply_mk {x : Act σ ε α} {Q : PostCond α (.except ε (.arg σ .pure))} {s : σ} :
    ((WP.wp (mk x)).apply Q s).down ↔
      x.Halts s ∧ x.wlp (fun a t => (Q.1 a t).down) (fun e t => (Q.2.1 e t).down) s :=
  Act.wp_iff

/-- **Hoare triples.** `⦃P⦄ q ⦃Q⦄` in `Std.Do` is total correctness from `P`. -/
theorem triple_iff {q : Sem σ ε α} {P : Assertion (.except ε (.arg σ .pure))}
    {Q : PostCond α (.except ε (.arg σ .pure))} :
    Triple q P Q ↔
      ∀ s, (P s).down → q.wp (fun a t => (Q.1 a t).down) (fun e t => (Q.2.1 e t).down) s := by
  constructor
  · intro h s hp
    exact (h s) hp
  · intro h s hp
    exact h s hp


/-! ## Primitives, their specifications, and the loop rules on classes -/

section prim

variable {σ ε α β : Type}

/-- Read the state. -/
def get : Sem σ ε σ := mk Act.get
/-- Replace the state. -/
def set (s : σ) : Sem σ ε Unit := mk (Act.set s)
/-- Apply `f` to the state. -/
def modify (f : σ → σ) : Sem σ ε Unit := mk (Act.modify f)
/-- Fail with `e`. -/
def fail (e : ε) : Sem σ ε α := mk (Act.fail e)
/-- Choose a candidate of `d`; none means no run. -/
def pick (d : Dom α) : Sem σ ε α := mk (Act.pick d)
/-- A guard. -/
def assume (c : Prop) [Decidable c] : Sem σ ε Unit := mk (Act.assume c)

theorem wpD_get {D : Prop} {Q : σ → σ → Prop} {E : ε → σ → Prop} {s : σ} :
    (get : Sem σ ε σ).wpD D Q E s ↔ Q s s := Act.wpD_det
theorem wpD_set {D : Prop} {s' : σ} {Q : Unit → σ → Prop} {E : ε → σ → Prop} {s : σ} :
    (set s' : Sem σ ε Unit).wpD D Q E s ↔ Q () s' := Act.wpD_det
theorem wpD_modify {D : Prop} {f : σ → σ} {Q : Unit → σ → Prop} {E : ε → σ → Prop} {s : σ} :
    (modify f : Sem σ ε Unit).wpD D Q E s ↔ Q () (f s) := Act.wpD_det
theorem wpD_fail {D : Prop} {e : ε} {Q : α → σ → Prop} {E : ε → σ → Prop} {s : σ} :
    (fail e : Sem σ ε α).wpD D Q E s ↔ E e s := Act.wpD_det
theorem wpD_pick {D : Prop} {d : Dom α} {Q : α → σ → Prop} {E : ε → σ → Prop} {s : σ} :
    (pick d : Sem σ ε α).wpD D Q E s ↔ ∀ x, d.Mem x → Q x s := Act.wpD_pick
theorem wpD_assume {D : Prop} {c : Prop} [Decidable c] {Q : Unit → σ → Prop}
    {E : ε → σ → Prop} {s : σ} : (assume c : Sem σ ε Unit).wpD D Q E s ↔ (c → Q () s) := by
  show (Act.assume c).wpD D Q E s ↔ _
  constructor
  · intro h hc
    exact h.2 _ (Act.run_assume.2 ⟨hc, rfl⟩)
  · intro h
    refine ⟨Or.inr Act.Halts.step, fun o ho => ?_⟩
    obtain ⟨hc, rfl⟩ := Act.run_assume.1 ho
    exact h hc

/-- **Loop invariant rule** on classes (partial correctness). -/
theorem wlp_loop_inv {k : α → Sem σ ε (α ⊕ β)} {I : α → σ → Prop} {Q : β → σ → Prop}
    {E : ε → σ → Prop} (hI : ∀ a s, I a s → (k a).wlp (Act.sumPost I Q) E s)
    {a : α} {s : σ} (ha : I a s) : (loop k a).wlp Q E s :=
  Act.wlp_loop_inv (k := fun a => (k a).out)
    (fun a s h => by have := hI a s h; rw [← mk_out (k a)] at this; exact this) ha

/-- **Loop variant rule** on classes (total correctness at `D = False`). -/
theorem wpD_loop_var {D : Prop} {k : α → Sem σ ε (α ⊕ β)} {I : α → σ → Prop}
    {m : α → σ → Nat} {Q : β → σ → Prop} {E : ε → σ → Prop}
    (hI : ∀ a s, I a s →
      (k a).wpD D (Act.sumPost (fun a' s' => I a' s' ∧ m a' s' < m a s) Q) E s)
    {a : α} {s : σ} (ha : I a s) : (loop k a).wpD D Q E s :=
  Act.wpD_loop_var (k := fun a => (k a).out)
    (fun a s h => by have := hI a s h; rw [← mk_out (k a)] at this; exact this) ha

/-- The loop that never ends is not the class of `pure a`. -/
theorem diverge_ne_pure (s : σ) (a : α) :
    (mk Act.diverge : Sem σ ε α) ≠ Pure.pure a := by
  intro h
  have h1 : (Pure.pure a : Sem σ ε α).Halts s := Act.Halts.step
  rw [← h] at h1
  exact Act.diverges_diverge h1

end prim

end Sem

namespace Sem

open Std.Do

variable {σ ε α : Type}

@[spec] theorem Spec.get {Q : PostCond σ (.except ε (.arg σ .pure))} :
    Triple (get : Sem σ ε σ) (fun s => Q.1 s s) Q := by
  rw [triple_iff]; intro s hp; exact wpD_get.2 hp

@[spec] theorem Spec.set {s' : σ} {Q : PostCond Unit (.except ε (.arg σ .pure))} :
    Triple (set s' : Sem σ ε Unit) (fun _ => Q.1 () s') Q := by
  rw [triple_iff]; intro s hp; exact wpD_set.2 hp

@[spec] theorem Spec.modify {f : σ → σ} {Q : PostCond Unit (.except ε (.arg σ .pure))} :
    Triple (modify f : Sem σ ε Unit) (fun s => Q.1 () (f s)) Q := by
  rw [triple_iff]; intro s hp; exact wpD_modify.2 hp

@[spec] theorem Spec.fail {e : ε} {Q : PostCond α (.except ε (.arg σ .pure))} :
    Triple (fail e : Sem σ ε α) (fun s => Q.2.1 e s) Q := by
  rw [triple_iff]; intro s hp; exact wpD_fail.2 hp

@[spec] theorem Spec.pick {d : Dom α} {Q : PostCond α (.except ε (.arg σ .pure))} :
    Triple (pick d : Sem σ ε α) (fun s => ⟨∀ x, d.Mem x → (Q.1 x s).down⟩) Q := by
  rw [triple_iff]; intro s hp; exact wpD_pick.2 hp

@[spec] theorem Spec.assume {c : Prop} [Decidable c]
    {Q : PostCond Unit (.except ε (.arg σ .pure))} :
    Triple (assume c : Sem σ ε Unit) (fun s => ⟨c → (Q.1 () s).down⟩) Q := by
  rw [triple_iff]; intro s hp; exact wpD_assume.2 hp

end Sem

/-! ## Total correctness alone does not determine the class -/

namespace Sem

/-- `wp` (`wpD False`) is not injective on `Sem`: `pick` between diverging and returning `0`
has the same total-correctness `wp` as diverging, for every postcondition (none holds, since
both may diverge), but a different class (the first can return `0`). So the `Std.Do` and
`Std.WP` instances, which read `wp`, see less than equality in `Sem`; `Partial` adds `wlp`. -/
theorem wp_not_injective :
    ∃ p q : Sem Unit Empty Nat, p ≠ q ∧ ∀ Q E s, p.wp Q E s ↔ q.wp Q E s := by
  let y0 : Act Unit Empty Nat :=
    Act.bind (Act.pick (.list [true, false])) fun b => if b then Act.diverge else Act.pure 0
  refine ⟨mk y0, mk Act.diverge, fun h => ?_, fun Q E s => ?_⟩
  · have hr : y0.Run () (.ok 0 ()) :=
      Act.Run.bindOk (Act.run_pick.2 ⟨false, by simp [Dom.Mem], rfl⟩) (Act.run_pure.2 rfl)
    have := (mk_eq_mk.1 h).run.1 hr
    exact Act.not_run_diverge this
  · have hy : ¬ y0.Halts s := by
      intro hh
      have h2 := (Act.halts_bind.1 hh).2 true s (Act.run_pick.2 ⟨true, by simp [Dom.Mem], rfl⟩)
      exact Act.diverges_diverge h2
    show y0.wpD False Q E s ↔ Act.diverge.wpD False Q E s
    constructor
    · rintro ⟨hh, _⟩; exact absurd (hh.resolve_left id) hy
    · rintro ⟨hh, _⟩; exact absurd (hh.resolve_left id) Act.diverges_diverge

end Sem

/-! ## Partial correctness for `Std.Do` -/

/-- `Sem` with the partial-correctness reading: the same monad, whose `Std.Do` `wp` is
`wlp = wpD True` (divergence satisfies every postcondition). -/
def Partial (σ ε : Type) : Type → Type 1 := Sem σ ε

namespace Partial

open Std.Do

variable {σ ε α : Type}

/-- View a class as a partial-correctness program. -/
def ofSem (q : Sem σ ε α) : Partial σ ε α := q

noncomputable instance : Monad (Partial σ ε) := inferInstanceAs (Monad (Sem σ ε))
instance : LawfulMonad (Partial σ ε) := inferInstanceAs (LawfulMonad (Sem σ ε))

instance instWP : WP (Partial σ ε) (.except ε (.arg σ .pure)) where
  wp q := Sem.predTransD True (show Sem σ ε _ from q)

instance instWPMonad : WPMonad (Partial σ ε) (.except ε (.arg σ .pure)) where
  wp_pure a := Sem.predTransD_pure (σ := σ) (ε := ε) a
  wp_bind q f := Sem.predTransD_bind (σ := σ) (ε := ε) q f

/-- **Adequacy.** On `Partial`, `Std.Do`'s `wp` is `wlp`. -/
theorem wp_apply {q : Sem σ ε α} {Q : PostCond α (.except ε (.arg σ .pure))} {s : σ} :
    ((WP.wp (ofSem q)).apply Q s).down ↔
      q.wlp (fun a t => (Q.1 a t).down) (fun e t => (Q.2.1 e t).down) s := by
  induction q using Sem.ind with
  | h x => exact Act.wpD_true

end Partial

end Composed
