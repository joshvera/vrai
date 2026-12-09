import Discipline.Sound

/-!
# Before the constructor

The body of `init` runs without a handle until it binds the interface's constructor. Up to
there every local is data, so the term and the IR step read the same environment; at the
constructor the invariant of `Discipline.Sound` starts to hold, with the constructor's result
the handle. This file carries the two directions of `Discipline.Sound` through that prefix.
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Source (SEval upd Var)

variable {L : Layout} {c : Ctx} {fuel : Nat} {S : List FnReq} {F : Fr} {k : Nat}

/-- The calculus environment before the constructor: the frame variable and the variable of the
handle to come are below `k` and differ, the frame variable holds the environment, and the
handle variable holds the handle. -/
structure PreE (fr : Var) (k : Nat) (hc : Var) (real : SpockIR.Env) (env : CEnv) (t₀ : Val) :
    Prop where
  frk : fr < k
  hk : hc < k
  hne : hc ≠ fr
  fr : env fr = .data (encEnv real)
  hd : env hc = .hnd t₀

variable {fr hc : Var} {real : SpockIR.Env} {env : CEnv} {t₀ : Val}

/-- Binding a fresh variable keeps the environment before the constructor. -/
theorem PreE.fresh (h : PreE fr k hc real env t₀) {x : Var} (hx : k ≤ x)
    (val : Source.Val Val Val) : PreE fr (x + 1) hc real (upd env x val) t₀ :=
  ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le h.frk hx), Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le h.hk hx),
    h.hne, by rw [Source.upd_other _ _ (ne_of_lt_le h.frk hx)]; exact h.fr,
    by rw [Source.upd_other _ _ (ne_of_lt_le h.hk hx)]; exact h.hd⟩

/-- Rebinding the frame variable to another environment keeps the environment before the
constructor. -/
theorem PreE.rebind (h : PreE fr k hc real env t₀) (real' : SpockIR.Env) :
    PreE fr k hc real' (upd env fr (.data (encEnv real'))) t₀ :=
  ⟨h.frk, h.hk, h.hne, Source.upd_same _ _ _, by rw [Source.upd_other _ _ h.hne]; exact h.hd⟩

/-- Binding a local to data keeps every shape data. -/
theorem allData_set {sh : Shapes} (h : ∀ l, sh.get l = .data) (l : LocalId) :
    ∀ l', (sh.set l .data).get l' = .data := fun l' => by
  rw [Shapes.get_set]
  split
  · rfl
  · exact h l'

/-- Where every shape is data, an environment is related to itself. -/
theorem loc_refl {cf : Nat} {sh : Shapes} (h : ∀ l, sh.get l = .data) (env : CEnv)
    (real : SpockIR.Env) : Loc cf env sh real real :=
  ⟨rfl, fun l _ _ => by rw [h l]; rfl⟩

/-- Where every shape is data, a `let` binds data. -/
theorem LetOK.data {cf : Nat} {sh : Shapes} {v : Expr} {shp : Shape} (h : LetOK cf S sh v shp)
    (hd : ∀ l, sh.get l = .data) : shp = .data := by
  rcases (show shp = .data ∨ ∃ h0, h0 ∈ Discipline.hvar shp by cases shp <;> simp [Discipline.hvar]) with
    hs | ⟨h0, hh0⟩
  · exact hs
  obtain ⟨l0, hl0⟩ := h.hvar h0 hh0
  rw [hd l0] at hl0
  cases hl0

/-- The arguments of the constructor: none. -/
theorem evals_nil {real : SpockIR.Env} {vals : List Val}
    (h : (sem c fuel).evals real [] = .ok vals) : vals = [] := by
  rw [sem_evals] at h
  simp only [evalsF] at h
  cases h
  rfl

/-- The invariant once the constructor's result is bound. -/
theorem PreE.inv (h : PreE F.fr k hc real env t₀) (hd : ∀ l, F.sh.get l = .data) (l : LocalId)
    (w : Val) :
    Inv L { F with sh := F.sh.set l (.hnd hc), ctor := none } k (real.put l t₀) (real.put l w)
      (upd env F.fr (.data (encEnv (real.put l w)))) := by
  have hok : FrOK F.fr (F.sh.set l (.hnd hc)) k :=
    FrOK.set (sh := F.sh) ⟨h.frk, fun l0 hh hl0 => by rw [hd l0] at hl0; cases hl0⟩ l
      (fun hh hhv => by
        simp only [Discipline.hvar, List.mem_singleton] at hhv
        subst hhv; exact ⟨h.hk, h.hne⟩)
  have hH : HndOK env (F.sh.set l (.hnd hc)) :=
    HndOK.set (sh := F.sh) (fun l0 hh hl0 => by rw [hd l0] at hl0; cases hl0) l
      (fun hh e => by cases e; exact ⟨t₀, h.hd⟩)
  exact ⟨rfl, hok, ((loc_refl hd env real).put (shp := .hnd hc) (v := t₀) (w := w) h.hd).upd_env _
    hok.frame, hH.upd hok.frame _, Source.upd_same _ _ _⟩

variable (ob : Val → Val)

/-- **Successors of `init` are good runs.** A successor of a step before the constructor is a
good run of the step's term from a handle the constructor makes. -/
theorem pre_fwd (H : Hyp L c fuel S) {s : Step} {t : ITm} (h : Tr L S F k s t) :
    ∀ {hc : Var} {real : SpockIR.Env}, F.ctor = some hc → (∀ l, F.sh.get l = .data) →
    ∀ {s' : Val}, Steps (sem c fuel) real s (.ok s') →
    ∃ t₀, (actionProg c fuel L.ctor []).Run default (.ok () t₀) ∧
      ∀ {env : CEnv}, PreE F.fr k hc real env t₀ →
      ∃ log o, SEval (hd (L.den c fuel)) ob (t.toTm (L.den c fuel)) env () log o ∧ Good L o s' := by
  induction h with
  | @yield F k e h x hy hx =>
    intro hc real hC hD s' hst
    obtain ⟨l0, hl0⟩ := hy.hvar
    rw [hD l0] at hl0; cases hl0
  | stop => intro hc real hC hD s' hst; cases hst
  | anyNil =>
    intro hc real hC hD s' hst
    cases hst with
    | any hb _ => cases hb
  | @let_ F k l v ks shp t hl _ ih =>
    intro hc real hC hD s' hst
    cases hst with
    | let_ hev hrest =>
    cases hl.data hD
    obtain ⟨t₀, hct, hk⟩ := ih hC (allData_set hD l) hrest
    refine ⟨t₀, hct, fun {env} hE => ?_⟩
    obtain ⟨log, o, hk, hg⟩ := hk (hE.rebind _)
    refine ⟨log, o, ?_, hg⟩
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) ?_ hk
    rw [obs1 hE.fr, run_letE]
    refine run_liftM_ok.2 ?_
    show ((sem c fuel).eval real v >>= fun y => pure (encEnv (real.put l y))) = _
    rw [hev]; rfl
  | @oneOf F k l d ks t hd _ ih =>
    intro hc real hC hD s' hst
    cases hst with
    | oneOf hdom hx hrest =>
    obtain ⟨t₀, hct, hk⟩ := ih hC (allData_set hD l) hrest
    refine ⟨t₀, hct, fun {env} hE => ?_⟩
    obtain ⟨log, o, hk, hg⟩ := hk (hE.rebind _)
    refine ⟨log, o, ?_, hg⟩
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) ?_ hk
    rw [obs1 hE.fr]
    exact (run_oneOf_ok _ real l d hdom).2 ⟨_, hx, rfl⟩
  | @any F k cv bs ts hne hc' hlen hts ih =>
    intro hc real hC hD s' hst
    cases hst with
    | any hb hrest =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hit : i < ts.length := hlen ▸ hi
    obtain ⟨t₀, hct, hk⟩ := ih i bs[i] ts[i] (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hit) hC hD hrest
    refine ⟨t₀, hct, fun {env} hE => ?_⟩
    obtain ⟨log, o, hk, hg⟩ := hk (hE.fresh hc' (.data (.int (Int.ofNat i))))
    refine ⟨log, o, ?_, hg⟩
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) (d := .int (Int.ofNat i)) ((run_choice _ _ _).2 ⟨i, hi, rfl⟩) ?_
    exact (seval_chain _ (i := i) (fun m => by rw [Source.upd_same]; exact idx_int m i) ts 0
      (Nat.zero_le _) (by simpa using hit)).2 ⟨ts[i], by simp, hk⟩
  | @ite F k cnd b st se t e hcl hb _ _ iht ihe =>
    intro hc real hC hD s' hst
    cases hst with
    | ite hbv hrest =>
    rename_i bv
    have hact : ∀ {env : CEnv}, env F.fr = .data (encEnv real) →
        (ADesc.run (L.den c fuel) (.cond cnd) (Source.obsArgs ob env [F.fr])).Run ()
        (.ok (.bool bv) ()) := by
      intro env hfr
      rw [obs1 hfr, run_cond']
      refine run_liftM_ok.2 ?_
      show (((sem c fuel).eval real cnd >>= fun v => v.asBool) >>= fun b => pure (Val.bool b)) = _
      rw [hbv]; rfl
    cases bv with
    | true =>
      obtain ⟨t₀, hct, hk⟩ := iht hC hD hrest
      refine ⟨t₀, hct, fun {env} hE => ?_⟩
      obtain ⟨log, o, hk, hg⟩ := hk (hE.fresh hb (.data (.bool true)))
      simp only [ITm.toTm]
      exact ⟨log, o, SEval.actOk (s' := ()) (hact hE.fr)
        (SEval.iteT (by rw [Source.upd_same]; rfl) hk), hg⟩
    | false =>
      obtain ⟨t₀, hct, hk⟩ := ihe hC hD hrest
      refine ⟨t₀, hct, fun {env} hE => ?_⟩
      obtain ⟨log, o, hk, hg⟩ := hk (hE.fresh hb (.data (.bool false)))
      simp only [ITm.toTm]
      exact ⟨log, o, SEval.actOk (s' := ()) (hact hE.fr)
        (SEval.iteF (by rw [Source.upd_same]; rfl) hk), hg⟩
  | @match_ F k sc arms m ts hcl hm hlen hbinds hts ih =>
    intro hc real hC hD s' hst
    cases hst with
    | match_ hev hfind hrest =>
    rename_i v real' kstep
    rcases arms_rel (Q := fun r p => r = p) (B := fun _ => True)
      (fun l v r p _ hQ => by rw [hQ]) v arms 0 (fun _ _ _ _ _ => trivial) (rfl : real = real) with
      ⟨hnone, -⟩ | ⟨i, p, b, r', p', hi, hf, hidx, hrp⟩
    · rw [hnone] at hfind; cases hfind
    · rw [hf] at hfind
      cases hfind
      cases hrp
      simp only [Nat.zero_add] at hidx
      have hil : i < arms.length := (List.getElem?_eq_some_iff.1 hi).1
      have hit : i < ts.length := hlen ▸ hil
      obtain ⟨t₀, hct, hk⟩ := ih i p _ ts[i] hi (List.getElem?_eq_getElem hit) hC hD hrest
      refine ⟨t₀, hct, fun {env} hE => ?_⟩
      obtain ⟨log, o, hk, hg⟩ := hk
        ((hE.fresh hm (.data (.tuple [.int (i : Int), encEnv real']))).rebind real')
      refine ⟨log, o, ?_, hg⟩
      simp only [ITm.toTm]
      refine SEval.actOk (s' := ()) (d := .tuple [.int (i : Int), encEnv real']) ?_ ?_
      · rw [obs1 hE.fr, run_arms]
        refine run_liftM_ok.2 ?_
        show ((sem c fuel).eval real sc >>= fun v => armIdx v real 0 (arms.map (·.1))) = _
        rw [hev]; exact hidx
      · refine (seval_chain _ (i := i) (fun j => by rw [Source.upd_same]; exact idx_tuple j i _) _ 0
          (Nat.zero_le _) (by simpa using hit)).2 ⟨_, by simp [List.getElem?_eq_getElem hit]; rfl, ?_⟩
        simp only [ITm.toTm]
        refine SEval.actOk (s' := ()) (d := encEnv real') ?_ hk
        rw [obs1 (Source.upd_same _ _ _)]
        exact Act.run_pure.2 rfl
  | @op F k l a recv rest ks mk h av h' x kk t hm himpl hrecv hclean hav hh' hx hne hlt1 hlt2 _ ih =>
    intro hc real hC hD s' hst
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | opK _ _ hrecv =>
    intro hc real hC hD s' hst
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | opI _ _ hrecv =>
    intro hc real hC hD s' hst
    obtain ⟨l0, hl0, -⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | keyed hky =>
    intro hc real hC hD s' hst
    cases hky with
    | upd _ _ _ hsl => rw [hD] at hsl; cases hsl
    | fill _ hc' _ hb _ _ hy =>
      obtain ⟨hsh, -⟩ := fill_form hc' hb hy
      rw [hD] at hsh; cases hsh
  | @call F k l a args s ks callee h av fr' h' x kb kk body t hargs hs hclean hcal hct hav hfr hkb
      _ hh' hx hne hlt1 hlt2 _ ihb ihk =>
    intro hc real hC hD s' hst
    rw [hct] at hC; cases hC
  | @ctor F k l a ks h t hct ha htr _ =>
    intro hc real hC hD s' hst
    rw [hct] at hC; cases hC
    subst ha
    cases hst with
    | bind hv hcall hmem hrest =>
    rename_i vals succs t₀
    cases evals_nil hv
    refine ⟨t₀, (call_sem_ok hcall _).1 hmem, fun {env} hE => ?_⟩
    obtain ⟨log, o, hk, hg⟩ := tr_fwd ob H htr (hE.inv hD l (Wrap.hnd.apply (encEnv real))) hrest
    refine ⟨log, o, ?_, hg⟩
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) ?_ hk
    rw [obs2 hE.fr hE.fr, run_put]
    exact Act.run_pure.2 rfl

/-- **Runs of `init` are successors, unless the step can fail.** A run of the term of a step
before the constructor, from a handle the constructor makes, is good for a successor of the
step, or the step has a failing run. -/
theorem pre_bwd (H : Hyp L c fuel S) {s : Step} {t : ITm} (h : Tr L S F k s t) :
    ∀ {hc : Var} {real : SpockIR.Env} {env : CEnv} {t₀ : Val}, F.ctor = some hc →
    (∀ l, F.sh.get l = .data) → (actionProg c fuel L.ctor []).Run default (.ok () t₀) →
    PreE F.fr k hc real env t₀ →
    ∀ {log : List (Event OpE)} {o : Out Unit Err (Val × Val)},
    SEval (hd (L.den c fuel)) ob (t.toTm (L.den c fuel)) env () log o →
    (∃ e, Steps (sem c fuel) real s (.error e)) ∨
      ∃ s', Good L o s' ∧ Steps (sem c fuel) real s (.ok s') := by
  induction h with
  | @yield F k e h x hy hx =>
    intro hc real env t₀ hC hD hT hE log o hs
    obtain ⟨l0, hl0⟩ := hy.hvar
    rw [hD l0] at hl0; cases hl0
  | stop =>
    intro hc real env t₀ hC hD hT hE log o hs
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, _⟩ | ⟨er, ha, _⟩
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
  | anyNil =>
    intro hc real env t₀ hC hD hT hE log o hs
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, _⟩ | ⟨er, ha, _⟩
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
  | @let_ F k l v ks shp t hl _ ih =>
    intro hc real env t₀ hC hD hT hE log o hs
    cases hl.data hD
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hE.fr, run_letE] at ha
      obtain ⟨y, hp, hd⟩ := M.bind_ok (run_liftM_ok.1 ha)
      cases hd
      have hp' : (sem c fuel).eval real v = .ok y := hp
      rcases ih hC (allData_set hD l) hT (hE.rebind _) hk with ⟨e, he⟩ | ⟨s', hg, hst⟩
      · exact Or.inl ⟨e, .let_ hp' he⟩
      · exact Or.inr ⟨s', hg, .let_ hp' hst⟩
    · rw [obs1 hE.fr, run_letE] at ha
      have hp : (sem c fuel).eval real v = .error er := M.bind_pure_err (run_liftM_err.1 ha)
      exact Or.inl ⟨er, .letErr hp⟩
  | @oneOf F k l d ks t hd _ ih =>
    intro hc real env t₀ hC hD hT hE log o hs
    simp only [ITm.toTm] at hs
    cases hdm : (sem c fuel).domain real d with
    | error er => exact Or.inl ⟨er, .oneOfErr hdm⟩
    | ok xs =>
      rcases seval_act_iff.1 hs with ⟨d', ha, hk⟩ | ⟨er, ha, -, rfl⟩
      · rw [obs1 hE.fr] at ha
        obtain ⟨x, hx, hd'⟩ := (run_oneOf_ok _ real l d hdm).1 ha
        cases hd'
        rcases ih hC (allData_set hD l) hT (hE.rebind _) hk with ⟨e, he⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e, .oneOf hdm hx he⟩
        · exact Or.inr ⟨s', hg, .oneOf hdm hx hst⟩
      · rw [obs1 hE.fr] at ha
        obtain ⟨x, hx, hd'⟩ := (run_oneOf_ok _ real l d hdm).1 ha
        cases hd'
  | @any F k cv bs ts hne hc' hlen hts ih =>
    intro hc real env t₀ hC hD hT hE log o hs
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · obtain ⟨i, hi, hd⟩ := (run_choice _ _ _).1 ha
      cases hd
      have hit : i < ts.length := hlen ▸ hi
      obtain ⟨t', ht', hk'⟩ := (seval_chain _ (i := i)
        (fun m => by rw [Source.upd_same]; exact idx_int m i) ts 0 (Nat.zero_le _)
        (by simpa using hit)).1 hk
      rw [Nat.sub_zero] at ht'
      rcases ih i bs[i] t' (List.getElem?_eq_getElem hi) ht' hC hD hT (hE.fresh hc' _) hk' with
        ⟨e, he⟩ | ⟨s', hg, hst⟩
      · exact Or.inl ⟨e, .any (List.getElem_mem hi) he⟩
      · exact Or.inr ⟨s', hg, .any (List.getElem_mem hi) hst⟩
    · obtain ⟨i, hi, hd⟩ := (run_choice _ _ _).1 ha
      cases hd
  | @ite F k cnd b st se t e hcl hb _ _ iht ihe =>
    intro hc real env t₀ hC hD hT hE log o hs
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hE.fr, run_cond'] at ha
      obtain ⟨bv, hbv, hd⟩ := M.bind_ok (run_liftM_ok.1 ha)
      cases hd
      have hbv' : (do (← (sem c fuel).eval real cnd).asBool) = .ok bv := hbv
      rcases seval_ite_inv hk with ⟨hp, he⟩ | ⟨hp, he⟩
      · rw [Source.upd_same] at hp
        have hbt : bv = true := hp
        subst hbt
        rcases iht hC hD hT (hE.fresh hb _) he with ⟨e', he'⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e', .ite hbv' he'⟩
        · exact Or.inr ⟨s', hg, .ite hbv' hst⟩
      · rw [Source.upd_same] at hp
        have hbf : bv = false := hp
        subst hbf
        rcases ihe hC hD hT (hE.fresh hb _) he with ⟨e', he'⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e', .ite hbv' he'⟩
        · exact Or.inr ⟨s', hg, .ite hbv' hst⟩
    · rw [obs1 hE.fr, run_cond'] at ha
      have hbv := M.bind_pure_err (run_liftM_err.1 ha)
      exact Or.inl ⟨er, .iteErr hbv⟩
  | @match_ F k sc arms m ts hcl hm hlen hbinds hts ih =>
    intro hc real env t₀ hC hD hT hE log o hs
    simp only [ITm.toTm] at hs
    have harms := fun v => arms_rel (Q := fun r p => r = p) (B := fun _ => True)
      (fun l v r p _ hQ => by rw [hQ]) v arms 0 (fun _ _ _ _ _ => trivial) (rfl : real = real)
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hE.fr, run_arms] at ha
      obtain ⟨v, hev, hidx⟩ := M.bind_ok (run_liftM_ok.1 ha)
      have hev' : (sem c fuel).eval real sc = .ok v := hev
      rcases harms v with ⟨hnone, herr⟩ | ⟨i, p, b, r', p', hi, hf, hidx', hrp⟩
      · rw [herr] at hidx; cases hidx
      · cases hrp
        simp only [Nat.zero_add] at hidx'
        rw [hidx'] at hidx
        cases hidx
        have hil : i < arms.length := (List.getElem?_eq_some_iff.1 hi).1
        have hit : i < ts.length := hlen ▸ hil
        obtain ⟨t', ht', hk'⟩ := (seval_chain _ (i := i)
          (fun j => by rw [Source.upd_same]; exact idx_tuple j i _) _ 0 (Nat.zero_le _)
          (by simpa using hit)).1 hk
        simp only [Nat.sub_zero, List.getElem?_map, List.getElem?_eq_getElem hit, Option.map_some,
          Option.some.injEq] at ht'
        subst ht'
        simp only [ITm.toTm] at hk'
        rcases seval_act_iff.1 hk' with ⟨d2, ha2, hk2⟩ | ⟨er, ha2, -, rfl⟩
        · rw [obs1 (Source.upd_same _ _ _)] at ha2
          cases Act.run_pure.1 ha2
          rcases ih i p b ts[i] hi (List.getElem?_eq_getElem hit) hC hD hT
            ((hE.fresh hm _).rebind r') hk2 with ⟨e, he⟩ | ⟨s', hg, hst⟩
          · exact Or.inl ⟨e, .match_ hev' hf he⟩
          · exact Or.inr ⟨s', hg, .match_ hev' hf hst⟩
        · rw [obs1 (Source.upd_same _ _ _)] at ha2
          cases Act.run_pure.1 ha2
    · rw [obs1 hE.fr, run_arms] at ha
      have hm' := run_liftM_err.1 ha
      cases hev : (sem c fuel).eval real sc with
      | error e' => exact Or.inl ⟨e', .matchErr hev⟩
      | ok v =>
        rcases harms v with ⟨hnone, herr⟩ | ⟨i, p, b, r', p', hi, hf, hidx', hrp⟩
        · exact Or.inl ⟨_, .matchNone hev hnone⟩
        · have hm'' : ((sem c fuel).eval real sc >>= fun v => armIdx v real 0 (arms.map (·.1))) =
              .error er := hm'
          rw [hev] at hm''
          have : armIdx v real 0 (arms.map (·.1)) = .error er := hm''
          rw [hidx'] at this
          cases this
  | @op F k l a recv rest ks mk h av h' x kk t hm himpl hrecv hclean hav hh' hx hne hlt1 hlt2 _ ih =>
    intro hc real env t₀ hC hD hT hE log o hs
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | opK _ _ hrecv =>
    intro hc real env t₀ hC hD hT hE log o hs
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | opI _ _ hrecv =>
    intro hc real env t₀ hC hD hT hE log o hs
    obtain ⟨l0, hl0, -⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | keyed hky =>
    intro hc real env t₀ hC hD hT hE log o hs
    cases hky with
    | upd _ _ _ hsl => rw [hD] at hsl; cases hsl
    | fill _ hc' _ hb _ _ hy =>
      obtain ⟨hsh, -⟩ := fill_form hc' hb hy
      rw [hD] at hsh; cases hsh
  | @call F k l a args s ks callee h av fr' h' x kb kk body t hargs hs hclean hcal hct hav hfr hkb
      _ hh' hx hne hlt1 hlt2 _ ihb ihk =>
    intro hc real env t₀ hC hD hT hE log o hs
    rw [hct] at hC; cases hC
  | @ctor F k l a ks h t hct ha htr _ =>
    intro hc real env t₀ hC hD hT hE log o hs
    rw [hct] at hC; cases hC
    subst ha
    have hv : (sem c fuel).evals real [] = .ok [] := by rw [sem_evals]; simp only [evalsF]; rfl
    cases hcall : (sem c fuel).call L.ctor [] with
    | error e => exact Or.inl ⟨e, .bindCallErr hv hcall⟩
    | ok succs =>
      have hmem : t₀ ∈ succs := (call_sem_ok hcall _).2 hT
      simp only [ITm.toTm] at hs
      rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
      · rw [obs2 hE.fr hE.fr, run_put] at ha
        cases Act.run_pure.1 ha
        rcases tr_bwd ob H htr (hE.inv hD l _) hk with ⟨e, he⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e, .bind hv hcall hmem he⟩
        · exact Or.inr ⟨s', hg, .bind hv hcall hmem hst⟩
      · rw [obs2 hE.fr hE.fr, run_put] at ha
        cases Act.run_pure.1 ha

end Discipline
