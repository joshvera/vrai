import Discipline.Init

/-!
# A translated action means the IR action

`translate` reads an action body as a term (`Discipline.Translate`); `disciplineB` decides that
the term is well typed and committed (`Discipline.Check`). This file proves that the term means
the action: run under the model's handler (`hd`, each operation its handler action's IR
program), its good runs end in exactly the IR action's successors, once the handle it returns is
put back into the carrier field (`plug`), and it fails only when the IR action can fail
(`faithful_err`; the converse does not hold, for the reasons given there).

So the discipline theorems of the source calculus (`Composed.Source.discipline`) hold of every
action the checker accepts, stated on the IR action itself in `accepted_discipline`: a driver
that simulates the model's handler, run on an accepted action, never strands an operation, and
each good run it finishes is a successor the model checker computed, with a related handle.
`accepted_discipline_init` is the same for `init`, from a handle the constructor makes.

Hypotheses. Facts the front end or Spock's typing gives:

* `OpsPair`: an operation with a result yields a `(handler, result)` pair;
* the action is called with its number of parameters (`WellCalled`);
* the state is a struct whose carrier field holds `t₀` (`carrier`).

Hypotheses of the statement itself: the IR action has no failing run from this state (`hIR`;
`faithful` is about good runs); and, for the driver theorems, those of
`Composed.Source.discipline`: the driver simulates the model's handler (`HSim`), its operations
return (`Total`), and its run halts (`SHalts`).

Scope: per action. Invariants, temporal properties, fairness and refinement maps are not
translated and may read the handler's state (the CI report lists those that do).
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Source (SEval SPrefix SVia SHalts initEnv)

/-- `a` takes `n` arguments and has room for them. -/
def WellCalled (p : Program) (a : ActionId) (n : Nat) : Prop :=
  ∃ act, p.actions[a]? = some act ∧ act.params = n ∧ act.params ≤ act.locals.length

/-- The number of locals of the action `a`. -/
def nLocals (p : Program) (a : ActionId) : Nat := (p.actions[a]?.map (·.locals.length)).getD 0

/-- The placeholder frame of `a(self, args)`. -/
def frame0 (L : Layout) (a : ActionId) (self : Val) (args : List Val) : Val :=
  encEnv (Env.ofArgs (plugL L.cf self P :: args) (nLocals L.prog a))

/-- The placeholder frame of `init`. -/
def frameInit (L : Layout) : Val := encEnv (Env.ofArgs [] (nLocals L.prog L.prog.model.init))

/-- The calculus environment a translated action starts from. -/
def env0 {τ : Type} (t : Translated) (frame : Val) (t₀ : τ) : Source.Env Val τ :=
  initEnv (fun _ => frame) t.ℓ t₀

variable {L : Layout} {c : Ctx} {fuel : Nat}

/-- A bind in `Except` that succeeds: both halves do. -/
theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ y, x = .ok y ∧ f y = .ok r := by
  cases x with
  | error e => cases h
  | ok y => exact ⟨y, rfl, h⟩

/-- What `translate` checks of the layout: carrier fields, none twice, one constructor each. -/
theorem translate_layout {a : ActionId} {t : Translated} (ht : translate L a = .ok t) :
    L.cf ≠ [] ∧ L.cf.Nodup ∧ L.ctor.length = L.cf.length := by
  unfold translate at ht
  cases hact : L.prog.actions[a]? with
  | none => simp [hact] at ht
  | some act =>
    simp only [hact] at ht
    by_cases h1 : L.cf.isEmpty = true
    · simp only [h1, ↓reduceIte] at ht; cases ht
    by_cases h2 : (!decide L.cf.Nodup) = true
    · simp only [h1, h2, ↓reduceIte] at ht; cases ht
    by_cases h3 : (L.ctor.length != L.cf.length) = true
    · simp only [h1, h2, h3, ↓reduceIte] at ht; cases ht
    refine ⟨fun h => h1 (by simp [h]), by simpa using h2, by simpa using h3⟩

theorem mapM_getElem? {fs : List Val} : ∀ (cf : List Nat) {xs : List Val},
    cf.mapM (fs[·]?) = some xs → xs.length = cf.length ∧
      ∀ c (hc : c < cf.length), fs[cf[c]]? = xs[c]?
  | [], xs, h => by
    simp at h; subst h; exact ⟨rfl, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  | i :: cf, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨hl, hg⟩ := mapM_getElem? cf hys
    refine ⟨by simp [hl], fun c hc => ?_⟩
    cases c with
    | zero => simpa using hy
    | succ c => simpa using hg c (by simpa using hc)

/-- A state with its carrier fields: a struct whose fields, the placeholder put into the carrier
fields and the handle put back, are its own. -/
theorem carrierL_struct {cf : List Nat} (hne : cf ≠ []) (hn : cf.Nodup) {self t₀ : Val}
    (hs : carrierL cf self = some t₀) :
    ∃ T fs, self = .struct T fs ∧ fitsF cf fs.length ∧ plugF cf (plugF cf fs P) t₀ = fs ∧
      TupOK cf t₀ := by
  match cf, hne, hs with
  | [i], _, hs =>
    cases self with
    | struct T fs =>
      have hs' : fs[i]? = some t₀ := hs
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hs'
      refine ⟨T, fs, rfl, hlt, ?_, trivial⟩
      simp only [plugF_one, List.set_set]
      rw [← he, List.set_getElem_self]
    | _ => cases hs
  | i :: j :: cf, _, hs =>
    have hm : 1 < (i :: j :: cf).length := by simp
    cases self with
    | struct T fs =>
      have hs' : ((i :: j :: cf).mapM (fs[·]?)).map Val.tuple = some t₀ := hs
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hs'
      obtain ⟨hl, hg⟩ := mapM_getElem? _ hx
      have hfit : ∀ i' ∈ i :: j :: cf, i' < fs.length := fun i' hi' => by
        obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hi'
        have := hg c hc
        rw [List.getElem?_eq_getElem (show c < xs.length by rw [hl]; exact hc)] at this
        exact (List.getElem?_eq_some_iff.1 this).1
      refine ⟨T, fs, rfl, (fitsF_multi hm _).2 hfit, ?_, TupOK.of_multi hl⟩
      refine List.ext_getElem? fun j' => ?_
      rcases mem_or_off (i :: j :: cf) j' with ⟨c, hc, rfl⟩ | hj
      · rw [plugF_at hm hn _ _ hc, plugF_at hm hn _ _ hc,
          part_multi_get hm (show c < xs.length by rw [hl]; exact hc), hg c hc,
          List.getElem?_eq_getElem (show c < xs.length by rw [hl]; exact hc)]
        rfl
      · rw [plugF_off _ _ hj, plugF_off _ _ hj]
    | _ => cases hs


/-- `plugN` reads the fields only outside the fields it sets. -/
theorem plugN_dep (cf : List Nat) (y : Val) : ∀ (is : List Nat) (c : Nat) (fs gs : List Val),
    fs.length = gs.length → (∀ j, j ∉ is → fs[j]? = gs[j]?) → plugN cf y is c fs = plugN cf y is c gs
  | [], _, fs, gs, hl, h => List.ext_getElem? fun j => h j (by simp)
  | i :: is, c, fs, gs, hl, h => by
    simp only [plugN]
    refine plugN_dep cf y is (c + 1) _ _ (by simp [hl]) fun j hj => ?_
    by_cases hji : j = i
    · subst hji
      simp only [List.getElem?_set_self']
      by_cases hlt : j < fs.length
      · rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (hl ▸ hlt)]; rfl
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [List.getElem?_set_ne (Ne.symm hji), List.getElem?_set_ne (Ne.symm hji)]
      exact h j (by simp [hji, hj])

theorem plugF_plugF (cf : List Nat) (fs : List Val) (x y : Val) :
    plugF cf (plugF cf fs x) y = plugF cf fs y := by
  match cf with
  | [i] => simp [plugF, List.set_set]
  | [] => rfl
  | i :: j :: cf =>
    exact plugN_dep _ _ _ _ _ _ (plugN_length _ _ _ _ _) fun k hk => plugN_off _ _ _ _ _ hk

theorem plugL_plugL (cf : List Nat) (d x y : Val) : plugL cf (plugL cf d x) y = plugL cf d y := by
  cases d <;> simp [plugL, plugF_plugF]

/-- `plugN` that writes back what the fields hold changes nothing. -/
theorem plugN_self (cf : List Nat) (t : Val) : ∀ (is : List Nat) (c : Nat) (gs : List Val),
    (∀ k (hk : k < is.length), gs[is[k]]? = some (part cf (c + k) t)) → plugN cf t is c gs = gs
  | [], _, _, _ => rfl
  | i :: is, c, gs, h => by
    simp only [plugN]
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h0
    have hset : gs.set i (part cf c t) = gs := by rw [← he, List.set_getElem_self]
    rw [hset]
    refine plugN_self cf t is (c + 1) gs fun k hk => ?_
    have := h (k + 1) (by simpa using hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- **Putting a state's own carrier back changes nothing.** -/
theorem plugL_carrierL {cf : List Nat} {s t : Val} (h : carrierL cf s = some t) :
    plugL cf s t = s := by
  match cf, s, h with
  | [i], .struct T fs, h =>
    have h' : fs[i]? = some t := h
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h'
    simp only [plugL, plugF_one]
    rw [← he, List.set_getElem_self]
  | [], .struct T fs, h => rfl
  | i :: j :: cf, .struct T fs, h =>
    have hm : 1 < (i :: j :: cf).length := by simp
    have h' : ((i :: j :: cf).mapM (fs[·]?)).map Val.tuple = some t := h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h'
    obtain ⟨hl, hg⟩ := mapM_getElem? _ hx
    simp only [plugL]
    rw [plugF_multi hm, plugN_self _ _ _ 0 fs fun k hk => ?_]
    rw [Nat.zero_add, hg k hk, part_multi_get hm (show k < xs.length by rw [hl]; exact hk),
      List.getElem?_eq_getElem (show k < xs.length by rw [hl]; exact hk)]

theorem mapM_of_getElem? {fs : List Val} : ∀ (cf : List Nat) {xs : List Val},
    xs.length = cf.length → (∀ c (hc : c < cf.length), fs[cf[c]]? = xs[c]?) →
    cf.mapM (fs[·]?) = some xs
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by cases hl
  | _ :: _, [], hl, _ => by cases hl
  | i :: cf, x :: xs, hl, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem?_cons_zero] at h0
    have ht := mapM_of_getElem? cf (xs := xs) (by simpa using hl) fun c hc => by
      have := h (c + 1) (by simpa using hc)
      simpa only [List.getElem_cons_succ, List.getElem?_cons_succ] using this
    simp only [List.mapM_cons, h0, ht]
    rfl

/-- **The carrier fields of a state made by `plugF`** are the handle. -/
theorem carrierL_plugF {cf : List Nat} (hn : cf.Nodup) {T : TypeId} {fs : List Val} {t : Val}
    (hfit : fitsF cf fs.length) (ht : TupOK cf t) :
    carrierL cf (.struct T (plugF cf fs t)) = some t := by
  match cf, hn, hfit, ht with
  | [i], _, hfit, _ =>
    show (fs.set i t)[i]? = some t
    have hf : i < fs.length := hfit
    rw [List.getElem?_set_self hf]
  | [], _, _, ⟨xs, hx, hl⟩ =>
    show some (Val.tuple []) = _
    rw [hx, List.eq_nil_of_length_eq_zero hl]
  | i :: j :: cf, hn, hfit, ht =>
    have hm : 1 < (i :: j :: cf).length := by simp
    obtain ⟨xs, rfl, hl⟩ := ht.multi hm
    have hfit' := (fitsF_multi hm _).1 hfit
    show (((i :: j :: cf).mapM ((plugF (i :: j :: cf) fs (.tuple xs))[·]?)).map Val.tuple) = _
    rw [mapM_of_getElem? _ hl fun c hc => ?_]
    · rfl
    rw [plugF_at hm hn _ _ hc, List.getElem?_eq_getElem (hfit' _ (List.getElem_mem hc)),
      part_multi_get hm (show c < xs.length by rw [hl]; exact hc),
      List.getElem?_eq_getElem (show c < xs.length by rw [hl]; exact hc)]
    rfl

/-- What `translate` returns for an action of the state: the action exists, the frame variable
is `0` and the live handle `1`, the functions are closed, and the term translates the body. -/
theorem translate_spec {a : ActionId} {t : Translated} (ht : translate L a = .ok t)
    (hi : t.init = false) :
    ∃ act, L.prog.actions[a]? = some act ∧ t.fr = 0 ∧ t.ℓ = 1 ∧ FnsOK L.prog L.cf t.fns ∧
      Tr L t.fns { fr := 0, sh := [(0, .st 1)], live := 1 } 2 act.body t.term := by
  have hL := translate_layout ht
  unfold translate at ht
  cases hact : L.prog.actions[a]? with
  | none => simp [hact] at ht
  | some act =>
    refine ⟨act, rfl, ?_⟩
    have h1 : L.cf.isEmpty = false := by simpa using hL.1
    have h2 : (!decide L.cf.Nodup) = false := by simpa using hL.2.1
    have h3 : (L.ctor.length != L.cf.length) = false := by simpa using hL.2.2
    simp only [hact] at ht
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at ht
    by_cases hin : (a == L.prog.model.init) = true
    · simp only [hin, ↓reduceIte] at ht
      by_cases hp : (act.params != 0) = true
      · simp only [hp, ↓reduceIte] at ht
        obtain ⟨_, h0, _⟩ := except_bind_ok ht
        cases h0
      · simp only [hp] at ht
        obtain ⟨⟨t1, rs⟩, _, ht⟩ := except_bind_ok ht
        obtain ⟨fns, _, ht⟩ := except_bind_ok ht
        cases ht
        cases hi
    · simp only [hin] at ht
      by_cases hp : (!isModelAction L a) = true
      · simp only [hp, ↓reduceIte] at ht
        obtain ⟨_, h0, _⟩ := except_bind_ok ht
        cases h0
      · simp only [hp] at ht
        obtain ⟨⟨t1, rs⟩, hrun, ht⟩ := except_bind_ok ht
        obtain ⟨fns, hf, ht⟩ := except_bind_ok ht
        cases ht
        obtain ⟨⟨r, k'⟩, hrun', hr⟩ := except_bind_ok
          (x := trStep L tfuel { fr := 0, sh := [(0, Shape.st 1)], live := 1 } act.body [] 2) hrun
        cases hr
        obtain ⟨hfn, hsub⟩ := fnsClean_ok hf
        exact ⟨rfl, rfl, hfn, (trStep_ok tfuel _ _ _ _ _ _ _ hrun').2.2 fns
          (fun r hr => hsub r hr)⟩

/-- A state with a carrier is a struct with the handle in the carrier field. -/
theorem carrier_struct {cf : Nat} {self t₀ : Val} (hs : carrier cf self = some t₀) :
    ∃ T fs, self = .struct T fs ∧ cf < fs.length ∧ fs.set cf t₀ = fs := by
  cases self with
  | struct T fs =>
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 (show fs[cf]? = some t₀ from hs)
    exact ⟨T, fs, rfl, hlt, by rw [← he, List.set_getElem_self]⟩
  | _ => cases hs

/-- A good outcome is a good run whose datum, the handle put back, is the successor. -/
theorem Good.plug {o : Out Unit Err (Val × Val)} {s' : Val} (h : Good L o s') :
    ∃ d t', o = .ok (d, t') () ∧ s' = plugL L.cf d t' := by
  obtain ⟨T, fs, t', rfl, _, rfl, -⟩ := h
  exact ⟨_, _, rfl, rfl⟩

/-- A good run that ends in a good outcome ends in the successor its datum and handle make. -/
theorem Good.eq_plug {d t' s' : Val} (h : Good L (.ok (d, t') ()) s') :
    s' = Discipline.plugL L.cf d t' := by
  obtain ⟨T, fs, t'', ho, _, rfl, -⟩ := h
  cases ho
  rfl

/-- **The start of a translated action.** The term translates the body, the model's hypotheses
hold, the invariant holds of the frame of the arguments, and the action's runs are its body's. -/
theorem start (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false) (hp : OpsPair (L.den c fuel))
    {self t₀ : Val} {args : List Val} (hs : carrierL L.cf self = some t₀)
    (ha : WellCalled L.prog a (args.length + 1)) :
    ∃ (act : Action) (real : SpockIR.Env), Hyp L c fuel t.fns ∧
      Tr L t.fns { fr := 0, sh := [(0, .st 1)], live := 1 } 2 act.body t.term ∧
      Inv L { fr := 0, sh := [(0, .st 1)], live := 1 } 2 real
        (Env.ofArgs (plugL L.cf self P :: args) (nLocals L.prog a))
        (env0 t (frame0 L a self args) t₀) ∧
      (∀ s', (actionProg c fuel a (self :: args)).Run default (.ok () s') ↔
        Steps (sem c fuel) real act.body (.ok s')) ∧
      ((∃ e s', (actionProg c fuel a (self :: args)).Run default (.err e s')) ↔
        ∃ e, Steps (sem c fuel) real act.body (.error e)) := by
  obtain ⟨act, hact, hfr, hl, hfns, htr⟩ := translate_spec ht hi
  obtain ⟨hne, hnd, hcl⟩ := translate_layout ht
  obtain ⟨act', hact', hpar, hloc⟩ := ha
  rw [hact] at hact'
  cases hact'
  obtain ⟨T, fs, rfl, hlt, hset, htup⟩ := carrierL_struct hne hnd hs
  have hact2 : c.prog.actions[a]? = some act := by rw [hc]; exact hact
  have har : Arity act (.struct T fs :: args) := ⟨by simp [hpar], hloc⟩
  have hn : nLocals L.prog a = act.locals.length := by simp [nLocals, hact]
  have henv : env0 t (frame0 L a (.struct T fs) args) t₀ 1 = .hnd t₀ := by
    simp only [env0, hl, initEnv]
    exact Source.upd_same _ _ _
  have hloc0 := ofArgs_loc (cf := L.cf) (T := T) (fs := plugF L.cf fs P) (vs := args) henv
    (by rwa [plugF_length]) act.locals.length
  rw [hset] at hloc0
  refine ⟨act, Env.ofArgs (.struct T fs :: args) act.locals.length,
    ⟨hc, hc ▸ hfns, hp, hne, hnd, hcl⟩, htr,
    ⟨rfl, ⟨by decide, fun l0 hh hl0 => by cases hvar_callee hl0; exact ⟨by decide, by decide⟩⟩,
      by rw [hn]; exact hloc0, hndOK_callee _ _, ?_,
      CurOK.start (F := { fr := 0, sh := [(0, .st 1)], live := 1 }) rfl (by decide) (by decide)
        henv htup⟩, fun s' => ?_, ?_⟩
  · simp only [env0, hl, initEnv]
    rw [Source.upd_other _ _ (by decide)]
    rfl
  · rw [actionProg_ok hact2]
    exact ⟨fun h => h.2, fun h => ⟨har, h⟩⟩
  · rw [actionProg_err hact2]
    exact ⟨fun h => h.elim (fun hn => (hn har).elim) id, Or.inr⟩

/-- **A failing run of the term is a failure of the action.** The converse does not hold, so the
statement is this implication and not the equivalence first written. The evaluator runs a
called action of the state with a smaller budget than the action itself, while the term inlines
the callee's body; a callee that exhausts the smaller budget fails in the IR and need not fail
in the term. And the term reads a state passed to an operation or a call as its handle, so it
does not fail where the IR fails to evaluate the receiver, as on a local out of range. -/
theorem faithful_err (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false) (hp : OpsPair (L.den c fuel))
    {self t₀ : Val} {args : List Val} (hs : carrierL L.cf self = some t₀)
    (ha : WellCalled L.prog a (args.length + 1)) (ob : Val → Val) :
    (∃ log e, SEval (hd (L.den c fuel)) ob (t.term.toTm (L.den c fuel))
        (env0 t (frame0 L a self args) t₀) () log (.err e ())) →
      ∃ e s', (actionProg c fuel a (self :: args)).Run default (.err e s') := by
  obtain ⟨act, real, H, htr, hI, -, herr⟩ := start hc ht hi hp hs ha
  rintro ⟨log, e, hse⟩
  rcases tr_bwd ob H htr hI hse with he | ⟨s', hg, -⟩
  · exact herr.2 he
  · obtain ⟨_, _, ho, _⟩ := hg.plug
    cases ho

/-- **The translated term means the action.** Without failures, the good runs of the term
under the model's handler end in exactly the action's successors, the returned handle put back
into the carrier field. -/
theorem faithful (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false) (hp : OpsPair (L.den c fuel))
    {self t₀ : Val} {args : List Val} (hs : carrierL L.cf self = some t₀)
    (ha : WellCalled L.prog a (args.length + 1)) (ob : Val → Val)
    (hIR : ∀ e s', ¬ (actionProg c fuel a (self :: args)).Run default (.err e s')) :
    ∀ s', (actionProg c fuel a (self :: args)).Run default (.ok () s') ↔
      ∃ log d t', SEval (hd (L.den c fuel)) ob (t.term.toTm (L.den c fuel))
        (env0 t (frame0 L a self args) t₀) () log (.ok (d, t') ()) ∧ s' = plugL L.cf d t' := by
  obtain ⟨act, real, H, htr, hI, hok, herr⟩ := start hc ht hi hp hs ha
  intro s'
  rw [hok]
  constructor
  · intro hst
    obtain ⟨log, o, hse, hg⟩ := tr_fwd ob H htr hI hst
    obtain ⟨d, t', rfl, rfl⟩ := hg.plug
    exact ⟨log, d, t', hse, rfl⟩
  · rintro ⟨log, d, t', hse, rfl⟩
    rcases tr_bwd ob H htr hI hse with he | ⟨s'', hg, hst⟩
    · obtain ⟨e, s0, hrun⟩ := herr.2 he
      exact (hIR e s0 hrun).elim
    · rw [← hg.eq_plug]
      exact hst

/-- What `translate` returns for `init`: the action exists and takes no parameters, the frame
variable is `0` and the handle to come `1`, the functions are closed, and the term translates
the body, the constructor not yet run. -/
theorem translate_spec_init {t : Translated} (ht : translate L L.prog.model.init = .ok t) :
    ∃ act, L.prog.actions[L.prog.model.init]? = some act ∧ act.params = 0 ∧ t.fr = 0 ∧ t.ℓ = 1 ∧
      FnsOK L.prog L.cf t.fns ∧
      Tr L t.fns { fr := 0, sh := [], live := 1, ctor := some 1 } 2 act.body t.term := by
  have hL := translate_layout ht
  unfold translate at ht
  cases hact : L.prog.actions[L.prog.model.init]? with
  | none => simp [hact] at ht
  | some act =>
    refine ⟨act, rfl, ?_⟩
    have h1 : L.cf.isEmpty = false := by simpa using hL.1
    have h2 : (!decide L.cf.Nodup) = false := by simpa using hL.2.1
    have h3 : (L.ctor.length != L.cf.length) = false := by simpa using hL.2.2
    simp only [hact, beq_self_eq_true, ↓reduceIte] at ht
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at ht
    by_cases hp : (act.params != 0) = true
    · simp only [hp, ↓reduceIte] at ht
      obtain ⟨_, h0, _⟩ := except_bind_ok ht
      cases h0
    · simp only [hp] at ht
      obtain ⟨⟨t1, rs⟩, hrun, ht⟩ := except_bind_ok ht
      obtain ⟨fns, hf, ht⟩ := except_bind_ok ht
      cases ht
      obtain ⟨⟨r, k'⟩, hrun', hr⟩ := except_bind_ok
        (x := trStep L tfuel { fr := 0, sh := [], live := 1, ctor := some 1 } act.body [] 2) hrun
      cases hr
      obtain ⟨hfn, hsub⟩ := fnsClean_ok hf
      exact ⟨by simpa using hp, rfl, rfl, hfn, (trStep_ok tfuel _ _ _ _ _ _ _ hrun').2.2 fns
        (fun r hr => hsub r hr)⟩

/-- **`init` means the model's initial states**: each is a good run of the term from a handle
the constructor makes, put back into the carrier field. -/
theorem faithful_init (hc : c.prog = L.prog) {t : Translated}
    (ht : translate L L.prog.model.init = .ok t) (hp : OpsPair (L.den c fuel)) (ob : Val → Val)
    (hIR : ∀ e s', ¬ (actionProg c fuel L.prog.model.init []).Run default (.err e s')) :
    ∀ s', (actionProg c fuel L.prog.model.init []).Run default (.ok () s') ↔
      ∃ t₀ log d t', CtorRun L c fuel t₀ ∧
        SEval (hd (L.den c fuel)) ob (t.term.toTm (L.den c fuel)) (env0 t (frameInit L) t₀) ()
          log (.ok (d, t') ()) ∧ s' = plugL L.cf d t' := by
  obtain ⟨act, hact, hpar, hfr, hl, hfns, htr⟩ := translate_spec_init ht
  have hact2 : c.prog.actions[L.prog.model.init]? = some act := by rw [hc]; exact hact
  have har : Arity act [] := ⟨by simp [hpar], by rw [hpar]; exact Nat.zero_le _⟩
  have hn : nLocals L.prog L.prog.model.init = act.locals.length := by simp [nLocals, hact]
  obtain ⟨hne, hnd, hcl⟩ := translate_layout ht
  have H : Hyp L c fuel t.fns := ⟨hc, hc ▸ hfns, hp, hne, hnd, hcl⟩
  have hE : ∀ t₀, PreE 0 2 1 (Env.ofArgs [] act.locals.length) (env0 t (frameInit L) t₀) t₀ :=
    fun t₀ => ⟨by decide, by decide, by decide, by
      simp only [env0, hl, initEnv, frameInit, hn]
      rw [Source.upd_other _ _ (by decide)], by
      simp only [env0, hl, initEnv]
      exact Source.upd_same _ _ _⟩
  intro s'
  rw [actionProg_ok hact2]
  constructor
  · rintro ⟨-, hst⟩
    obtain ⟨t₀, hct, hk⟩ := pre_fwd ob H htr rfl rfl rfl (fun _ => rfl) hst
    obtain ⟨log, o, hse, hg⟩ := hk (hE t₀)
    obtain ⟨d, t', rfl, rfl⟩ := hg.plug
    exact ⟨t₀, log, d, t', hct, hse, rfl⟩
  · rintro ⟨t₀, log, d, t', hct, hse, rfl⟩
    rcases pre_bwd ob H htr rfl rfl rfl (fun _ => rfl) hct (hE t₀) hse with he | ⟨s'', hg, hst⟩
    · obtain ⟨e, s0, hrun⟩ := (actionProg_err hact2 (s0 := default)).2 (Or.inr he)
      exact (hIR e s0 hrun).elim
    · rw [← hg.eq_plug]
      exact ⟨har, hst⟩

/-- **The discipline, on an IR action the checker accepts.** A driver `h₁` whose operations
return and which simulates the model's handler through `R`, from a handle related to the state's
carrier: whenever its run of the action has performed `log` and stands in `w`, the run goes on to
an end; if the end is good, the handle it returns is its initial one after the whole log (the
frame), and the model checker's action has the successor with the model's related handle in the
carrier field. -/
theorem accepted_discipline (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false)
    (hok : disciplineB [t.fr] t.ℓ t.term = true) (hp : OpsPair (L.den c fuel))
    {self t₀ : Val} {args : List Val} (hs : carrierL L.cf self = some t₀)
    (ha : WellCalled L.prog a (args.length + 1))
    (hIR : ∀ e s', ¬ (actionProg c fuel a (self :: args)).Run default (.err e s'))
    {τ₁ : Type} {R : τ₁ → Val → Prop} {h₁ : Handler OpE τ₁ Err}
    (hh : Prog.HSim R h₁ (hd (L.den c fuel))) (htot : Prog.Total h₁) (ob₁ : τ₁ → Val) {t₁ : τ₁}
    (hR : R t₁ t₀)
    (hhalt : SHalts h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ())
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
  obtain ⟨log', o, hv, hgood⟩ := Source.discipline hh htot ob₁ (fun v => v) hwt.1 hwt.2
    (Source.rel_initEnv (fun _ => frame0 L a self args) t₁ hnot)
    (Source.rel_initEnv (fun _ => frame0 L a self args) t₀ hnot) hR hhalt hpre
  refine ⟨log', o, hv, fun d t₁' ho => ?_⟩
  obtain ⟨hrep, t₂', hse, hr⟩ := hgood d t₁' () ho
  exact ⟨hrep, t₂', (faithful hc ht hi hp hs ha (fun v => v) hIR _).2 ⟨_, d, t₂', hse, rfl⟩, hr⟩

/-- **The discipline, on `init`.** As `accepted_discipline`, for the initial states: a driver run
of `init` from a handle related to one the model's constructor makes goes on from every prefix,
and each good end is an initial state of the model, the model's related handle in the carrier
field. -/
theorem accepted_discipline_init (hc : c.prog = L.prog) {t : Translated}
    (ht : translate L L.prog.model.init = .ok t)
    (hok : disciplineB [t.fr] t.ℓ t.term = true) (hp : OpsPair (L.den c fuel))
    (hIR : ∀ e s', ¬ (actionProg c fuel L.prog.model.init []).Run default (.err e s'))
    {t₀ : Val} (hct : CtorRun L c fuel t₀)
    {τ₁ : Type} {R : τ₁ → Val → Prop} {h₁ : Handler OpE τ₁ Err}
    (hh : Prog.HSim R h₁ (hd (L.den c fuel))) (htot : Prog.Total h₁) (ob₁ : τ₁ → Val) {t₁ : τ₁}
    (hR : R t₁ t₀)
    (hhalt : SHalts h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frameInit L) t₁) ())
    {log : List (Event OpE)} {w : Unit × τ₁}
    (hpre : SPrefix h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frameInit L) t₁) () log w) :
    ∃ log' o, SVia h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frameInit L) t₁) ()
        log w log' o ∧
      ∀ d t₁', o = .ok (d, t₁') () → Prog.Replay h₁ (log ++ log') t₁ t₁' ∧
        ∃ t₂', (actionProg c fuel L.prog.model.init []).Run default (.ok () (plugL L.cf d t₂')) ∧
          R t₁' t₂' := by
  obtain ⟨_, _, _, hfr, hl, _, _⟩ := translate_spec_init ht
  have hnot : t.ℓ ∉ [t.fr] := by rw [hfr, hl]; decide
  have hwt := disciplineB_sound (L.den c fuel) hok
  obtain ⟨log', o, hv, hgood⟩ := Source.discipline hh htot ob₁ (fun v => v) hwt.1 hwt.2
    (Source.rel_initEnv (fun _ => frameInit L) t₁ hnot)
    (Source.rel_initEnv (fun _ => frameInit L) t₀ hnot) hR hhalt hpre
  refine ⟨log', o, hv, fun d t₁' ho => ?_⟩
  obtain ⟨hrep, t₂', hse, hr⟩ := hgood d t₁' () ho
  exact ⟨hrep, t₂', (faithful_init hc ht hp (fun v => v) hIR _).2
    ⟨t₀, _, d, t₂', hct, hse, rfl⟩, hr⟩

/-- The model's handler changes no handle on a read. -/
theorem hd_pure (K : Den) : Prog.PureOn RdE id (hd K) := by
  intro γ c s b t hr hrun
  cases c with
  | read n p args =>
    change (Act.bind Act.get fun m => match readRun K n p args m with
      | .ok v => Act.pure v | .error e => Act.fail e).Run s (.ok b t) at hrun
    rw [Act.run_get_bind] at hrun
    cases h : readRun K n p args s with
    | ok v => rw [h] at hrun; cases Act.run_pure.1 hrun; rfl
    | error e => rw [h] at hrun; cases Act.run_fail.1 hrun
  | call => simp [RdE, OpE.isRead] at hr
  | fill => simp [RdE, OpE.isRead] at hr

/-- **The discipline with reads, on an IR action the checker accepts.** As
`accepted_discipline`, for a term whose reads (`fn r(&self)`) are not commit points
(`disciplineRB`): the run goes on to an end, or every operation of the prefix is a read; then,
if the driver's reads change no handle, the prefix leaves the driver's handle as it started. -/
theorem accepted_disciplineR (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false)
    (hok : disciplineRB [t.fr] t.ℓ t.term = true) (hp : OpsPair (L.den c fuel))
    {self t₀ : Val} {args : List Val} (hs : carrierL L.cf self = some t₀)
    (ha : WellCalled L.prog a (args.length + 1))
    (hIR : ∀ e s', ¬ (actionProg c fuel a (self :: args)).Run default (.err e s'))
    {τ₁ : Type} {R : τ₁ → Val → Prop} {h₁ : Handler OpE τ₁ Err}
    (hh : Prog.HSim R h₁ (hd (L.den c fuel))) (htot : Prog.Total h₁) (ob₁ : τ₁ → Val) {t₁ : τ₁}
    (hR : R t₁ t₀)
    (hhalt : SHalts h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ())
    {log : List (Event OpE)} {w : Unit × τ₁}
    (hpre : SPrefix h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ()
      log w) :
    (∃ log' o, SVia h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ()
        log w log' o ∧
      ∀ d t₁', o = .ok (d, t₁') () → Prog.Replay h₁ (log ++ log') t₁ t₁' ∧
        ∃ t₂', (actionProg c fuel a (self :: args)).Run default (.ok () (plugL L.cf d t₂')) ∧
          R t₁' t₂') ∨
    ((∀ ev ∈ log, Prog.RdEv RdE ev) ∧ (Prog.PureOn RdE id h₁ → w.2 = t₁)) := by
  obtain ⟨_, _, hfr, hl, _, _⟩ := translate_spec ht hi
  have hnot : t.ℓ ∉ [t.fr] := by rw [hfr, hl]; decide
  have hwt := disciplineRB_sound (L.den c fuel) hok
  rcases Source.disciplineR hh htot ob₁ (fun v => v) hwt.1 hwt.2
    (Source.rel_initEnv (fun _ => frame0 L a self args) t₁ hnot)
    (Source.rel_initEnv (fun _ => frame0 L a self args) t₀ hnot) hR hhalt hpre with
    ⟨log', o, hv, hgood⟩ | hrd
  · refine Or.inl ⟨log', o, hv, fun d t₁' ho => ?_⟩
    obtain ⟨hrep, t₂', hse, hr⟩ := hgood d t₁' () ho
    exact ⟨hrep, t₂', (faithful hc ht hi hp hs ha (fun v => v) hIR _).2 ⟨_, d, t₂', hse, rfl⟩, hr⟩
  · exact Or.inr hrd

/-- **The discipline with reads, on `init`.** As `accepted_discipline_init`, for a term whose
reads are not commit points. -/
theorem accepted_disciplineR_init (hc : c.prog = L.prog) {t : Translated}
    (ht : translate L L.prog.model.init = .ok t)
    (hok : disciplineRB [t.fr] t.ℓ t.term = true) (hp : OpsPair (L.den c fuel))
    (hIR : ∀ e s', ¬ (actionProg c fuel L.prog.model.init []).Run default (.err e s'))
    {t₀ : Val} (hct : CtorRun L c fuel t₀)
    {τ₁ : Type} {R : τ₁ → Val → Prop} {h₁ : Handler OpE τ₁ Err}
    (hh : Prog.HSim R h₁ (hd (L.den c fuel))) (htot : Prog.Total h₁) (ob₁ : τ₁ → Val) {t₁ : τ₁}
    (hR : R t₁ t₀)
    (hhalt : SHalts h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frameInit L) t₁) ())
    {log : List (Event OpE)} {w : Unit × τ₁}
    (hpre : SPrefix h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frameInit L) t₁) () log w) :
    (∃ log' o, SVia h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frameInit L) t₁) ()
        log w log' o ∧
      ∀ d t₁', o = .ok (d, t₁') () → Prog.Replay h₁ (log ++ log') t₁ t₁' ∧
        ∃ t₂', (actionProg c fuel L.prog.model.init []).Run default (.ok () (plugL L.cf d t₂')) ∧
          R t₁' t₂') ∨
    ((∀ ev ∈ log, Prog.RdEv RdE ev) ∧ (Prog.PureOn RdE id h₁ → w.2 = t₁)) := by
  obtain ⟨_, _, _, hfr, hl, _, _⟩ := translate_spec_init ht
  have hnot : t.ℓ ∉ [t.fr] := by rw [hfr, hl]; decide
  have hwt := disciplineRB_sound (L.den c fuel) hok
  rcases Source.disciplineR hh htot ob₁ (fun v => v) hwt.1 hwt.2
    (Source.rel_initEnv (fun _ => frameInit L) t₁ hnot)
    (Source.rel_initEnv (fun _ => frameInit L) t₀ hnot) hR hhalt hpre with
    ⟨log', o, hv, hgood⟩ | hrd
  · refine Or.inl ⟨log', o, hv, fun d t₁' ho => ?_⟩
    obtain ⟨hrep, t₂', hse, hr⟩ := hgood d t₁' () ho
    exact ⟨hrep, t₂', (faithful_init hc ht hp (fun v => v) hIR _).2
      ⟨t₀, _, d, t₂', hct, hse, rfl⟩, hr⟩
  · exact Or.inr hrd

end Discipline
