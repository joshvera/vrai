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
theorem loc_refl {cf : List Nat} {sh : Shapes} (h : ∀ l, sh.get l = .data) (env : CEnv)
    (real : SpockIR.Env) : Loc cf env sh real real :=
  ⟨rfl, fun l _ _ => by rw [h l]; rfl⟩

/-- Where every shape is data, a `let` binds data. -/
theorem LetOK.data {cf : List Nat} {sh : Shapes} {v : Expr} {shp : Shape} (h : LetOK cf S sh v shp)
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
theorem PreE.inv (hm : L.multi = false) (h : PreE F.fr k hc real env t₀)
    (hd : ∀ l, F.sh.get l = .data) (l : LocalId) (w : Val) :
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
    hok.frame, hH.upd hok.frame _, Source.upd_same _ _ _, CurOK.single hm⟩

/-- Two lists related pointwise. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → All2 R as bs →
      All2 R (a :: as) (b :: bs)

/-- The handle the constructors make. -/
def CtorRun (L : Layout) (c : Ctx) (fuel : Nat) (t₀ : Val) : Prop :=
  (L.multi = false → (actionProg c fuel L.ctor0 []).Run default (.ok () t₀)) ∧
  (L.multi = true → ∃ ts, t₀ = .tuple ts ∧ ts.length = L.ctor.length ∧
    ∀ (i : Nat) (a : ActionId) (y : Val), L.ctor[i]? = some a → ts[i]? = some y → (actionProg c fuel a []).Run default (.ok () y))

/-- With one carrier field, a run of its constructor. -/
theorem CtorRun.one (hm : L.multi = false) {t₀ : Val}
    (h : (actionProg c fuel L.ctor0 []).Run default (.ok () t₀)) : CtorRun L c fuel t₀ :=
  ⟨fun _ => h, fun hm' => by rw [hm] at hm'; cases hm'⟩

/-- The real environment after the constructor row binds `ys`. -/
def putL (real : SpockIR.Env) : List (LocalId × Nat) → List Val → SpockIR.Env
  | (l, _) :: cs, y :: ys => putL (real.put l y) cs ys
  | _, _ => real

/-- The placeholder environment after the constructor row. -/
def phL (ph : SpockIR.Env) : List (LocalId × Nat) → SpockIR.Env
  | [] => ph
  | (l, _) :: cs => phL (ph.put l (Wrap.hnd.apply (encEnv ph))) cs

theorem Layout.ctorAt_some {a : ActionId} {used : List Nat} {want : Option Nat} {cc : Nat}
    (h : L.ctorAt a used want = some cc) : L.ctor[cc]? = some a := by
  unfold Layout.ctorAt at h
  split at h
  · rename_i i hi
    cases h
    have := (Option.filter_eq_some_iff.1 hi).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  · have := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1

theorem ctorBlock_cases {n : Nat} {used : List Nat} {s : Step} {cs : List (LocalId × Nat)}
    {rest : Step} (h : ctorBlock L n used s = (cs, rest)) :
    (cs = [] ∧ rest = s) ∨ ∃ n' l a k mk cc cs', n = n' + 1 ∧ s = .bind l a [] k ∧
      L.mark a = some mk ∧ L.ctorAt a used (Step.want L [l] k) = some cc ∧ cs = (l, cc) :: cs' ∧
      ctorBlock L n' (cc :: used) k = (cs', rest) := by
  unfold ctorBlock at h
  split at h
  · rename_i n' l a k
    split at h
    · rename_i mk cc hmk hcc
      split at h
      · cases h
        exact Or.inr ⟨n', l, a, k, mk, cc, _, rfl, rfl, hmk, hcc, rfl, rfl⟩
      · cases h; exact Or.inl ⟨rfl, rfl⟩
    · cases h; exact Or.inl ⟨rfl, rfl⟩
  · cases h; exact Or.inl ⟨rfl, rfl⟩

/-- The constructor row binds carrier fields the layout has constructors for. -/
theorem ctorBlock_lt : ∀ (n : Nat) (s : Step) {used : List Nat} {cs : List (LocalId × Nat)}
    {rest : Step}, ctorBlock L n used s = (cs, rest) → ∀ lc ∈ cs, ∃ a, L.ctor[lc.2]? = some a
  | n, s, used, cs, rest, h => by
    rcases ctorBlock_cases h with ⟨rfl, -⟩ | ⟨n', l, a, k, mk, cc, cs', rfl, rfl, -, hcc, rfl, hk⟩
    · intro lc hlc; cases hlc
    · intro lc hlc
      rcases List.mem_cons.1 hlc with rfl | hm
      · exact ⟨a, L.ctorAt_some hcc⟩
      · exact ctorBlock_lt n' k hk lc hm

/-- What a run of a constructor binds. -/
def CRun (L : Layout) (c : Ctx) (fuel : Nat) (lc : LocalId × Nat) (y : Val) : Prop :=
  ∃ a, L.ctor[lc.2]? = some a ∧ (actionProg c fuel a []).Run default (.ok () y)

theorem evals_nil' {real : SpockIR.Env} : (sem c fuel).evals real [] = .ok [] := by
  rw [sem_evals]; simp only [evalsF]; rfl

/-- The IR runs of the constructor row, forward. -/
theorem ctorBlock_fwd : ∀ (n : Nat) (s : Step) {used : List Nat} {cs : List (LocalId × Nat)}
    {rest : Step}, ctorBlock L n used s = (cs, rest) → ∀ {real : SpockIR.Env} {s' : Val},
    Steps (sem c fuel) real s (.ok s') →
    ∃ ys, All2 (CRun L c fuel) cs ys ∧ Steps (sem c fuel) (putL real cs ys) rest (.ok s')
  | n, s, used, cs, rest, h, real, s', hs => by
    rcases ctorBlock_cases h with ⟨rfl, rfl⟩ | ⟨n', l, a, k, mk, cc, cs', rfl, rfl, -, hcc, rfl, hk⟩
    · exact ⟨[], .nil, hs⟩
    · cases hs with
      | bind hv hcall hmem hrest =>
        rename_i vals succs y
        rw [evals_nil'] at hv; cases hv
        obtain ⟨ys, hys, hst⟩ := ctorBlock_fwd n' k hk hrest
        exact ⟨y :: ys, .cons ⟨a, L.ctorAt_some hcc, (call_sem_ok hcall _).1 hmem⟩ hys, hst⟩

/-- The IR runs of the constructor row, backward. -/
theorem ctorBlock_bwd : ∀ (n : Nat) (s : Step) {used : List Nat} {cs : List (LocalId × Nat)}
    {rest : Step}, ctorBlock L n used s = (cs, rest) → ∀ {real : SpockIR.Env} {ys : List Val},
    All2 (CRun L c fuel) cs ys → ∀ {r : Except Err Val},
    Steps (sem c fuel) (putL real cs ys) rest r →
    (∃ e, Steps (sem c fuel) real s (.error e)) ∨ Steps (sem c fuel) real s r
  | n, s, used, cs, rest, h, real, ys, hys, r, hr => by
    rcases ctorBlock_cases h with ⟨rfl, rfl⟩ | ⟨n', l, a, k, mk, cc, cs', rfl, rfl, -, hcc, rfl, hk⟩
    · cases hys; exact Or.inr hr
    · cases hys with
      | cons hy hys =>
        rename_i y ys
        obtain ⟨a', ha', hrun⟩ := hy
        rw [L.ctorAt_some hcc] at ha'; cases ha'
        cases hcall : (sem c fuel).call a [] with
        | error e => exact Or.inl ⟨e, .bindCallErr evals_nil' hcall⟩
        | ok succs =>
          have hmem : y ∈ succs := (call_sem_ok hcall _).2 hrun
          rcases ctorBlock_bwd n' k hk hys hr with ⟨e, he⟩ | hst
          · exact Or.inl ⟨e, .bind evals_nil' hcall hmem he⟩
          · exact Or.inr (.bind evals_nil' hcall hmem hst)

/-- A nodup list of numbers below `n` of length `n` holds each. -/
theorem mem_of_nodup_lt {l : List Nat} {n : Nat} (hn : l.Nodup) (hs : ∀ x ∈ l, x < n)
    (hl : l.length = n) {x : Nat} (hx : x < n) : x ∈ l := by
  apply Classical.byContradiction
  intro hnot
  have hsub : l ⊆ (List.range n).erase x := fun y hy =>
    (List.mem_erase_of_ne (fun (h : y = x) => hnot (h ▸ hy))).2 (List.mem_range.2 (hs y hy))
  have := hn.length_le_of_subset hsub
  rw [List.length_erase_of_mem (List.mem_range.2 hx), List.length_range] at this
  omega

/-- The value the row bound for the carrier field `c'`. -/
def pick : List (LocalId × Nat) → List Val → Nat → Val
  | (_, cc) :: cs, y :: ys, c' => if cc = c' then y else pick cs ys c'
  | _, _, _ => P

theorem pick_zip : ∀ {cs : List (LocalId × Nat)} {ys : List Val}, (cs.map (·.2)).Nodup →
    ∀ lc y, (lc, y) ∈ cs.zip ys → pick cs ys lc.2 = y
  | [], _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | (l0, c0) :: cs, y0 :: ys, hn, lc, y, h => by
    simp only [List.map_cons] at hn
    have hn' := List.nodup_cons.1 hn
    rcases List.mem_cons.1 h with he | hm
    · cases he; simp [pick]
    · have hne : c0 ≠ lc.2 := fun he =>
        hn'.1 (he ▸ List.mem_map_of_mem (List.of_mem_zip hm).1)
      simp only [pick, hne, ↓reduceIte]
      exact pick_zip hn'.2 lc y hm

theorem forall₂_zip {α β : Type} {R R' : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, All2 R l₁ l₂ →
    (∀ a b, (a, b) ∈ l₁.zip l₂ → R a b → R' a b) → All2 R' l₁ l₂
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hs, f =>
    .cons (f _ _ (List.mem_cons_self ..) h)
      (forall₂_zip hs fun a b hm => f a b (List.mem_cons_of_mem _ hm))

theorem forall₂_map {α β : Type} {R : α → β → Prop} {f : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, R a (f a)) → All2 R l (l.map f)
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (List.mem_cons_self ..)) (forall₂_map fun a hm => h a (List.mem_cons_of_mem _ hm))

theorem forall₂_zip_of {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, All2 R l₁ l₂ → ∀ a ∈ l₁, ∃ b, (a, b) ∈ l₁.zip l₂ ∧ R a b
  | [], [], .nil, _, h => by cases h
  | _ :: _, _ :: _, .cons h hs, a, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_zip_of hs a hm
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩


/-! ## The constructor row on a model with several carrier fields -/

theorem upd_self_eq {env : CEnv} {x : Var} {v : Source.Val Val Val} (h : env x = v) :
    upd env x v = env := by
  funext y
  simp only [Source.upd]
  split
  · subst_vars; rfl
  · rfl

/-- The locals the row binds are related to the components of the handle. -/
theorem ctor_loc {env : CEnv} {hc : Var} : ∀ (cs : List (LocalId × Nat)) {sh : Shapes}
    {real ph : SpockIR.Env} {ys : List Val}, Loc L.cf env sh real ph →
    All2 (fun lc y => hndAt L.cf lc.2 (env hc) y) cs ys →
    Loc L.cf env (ctorShapes hc sh cs) (putL real cs ys) (phL ph cs)
  | [], _, _, _, _, h, .nil => h
  | (l, cc) :: cs, _, _, ph, _, h, .cons hy hys =>
    ctor_loc cs (h.put (l := l) (shp := .inst hc hc cc none)
      (w := Wrap.hnd.apply (encEnv ph)) hy) hys

theorem ctor_frok {fr hc : Var} {k : Nat} (hk : hc < k) (hne : hc ≠ fr) :
    ∀ (cs : List (LocalId × Nat)) {sh : Shapes}, FrOK fr sh k → FrOK fr (ctorShapes hc sh cs) k
  | [], _, h => h
  | (l, cc) :: cs, _, h => ctor_frok hk hne cs (h.set l (shp := .inst hc hc cc none) fun hh hhv => by
      simp only [Discipline.hvar, Option.toList, List.mem_cons, List.not_mem_nil, or_false,
        or_self] at hhv
      subst hhv; exact ⟨hk, hne⟩)

theorem ctor_hndok {env : CEnv} {hc : Var} :
    ∀ (cs : List (LocalId × Nat)) {sh : Shapes}, HndOK env sh → HndOK env (ctorShapes hc sh cs)
  | [], _, h => h
  | (l, cc) :: cs, _, h => ctor_hndok cs (h.set l (shp := .inst hc hc cc none) fun hh e => by cases e)

/-- The invariant once the constructor row has bound the components of the handle. -/
theorem PreE.minv (hm : L.multi = true) (h : PreE F.fr k hc real env t₀)
    (hd : ∀ l, F.sh.get l = .data) (hS : F.steps = []) (hL : F.live = hc) {ts : List Val}
    (ht : t₀ = .tuple ts) (hlen : ts.length = L.cf.length) {cs : List (LocalId × Nat)}
    {ys : List Val} (hys : All2 (fun lc y => ts.getD lc.2 P = y) cs ys) :
    Inv L { F with sh := ctorShapes hc F.sh cs, ctor := none } k (putL real cs ys) (phL real cs)
      (upd env F.fr (.data (encEnv (phL real cs)))) := by
  have hm' := Layout.multi_iff.1 hm
  have hok : FrOK F.fr (ctorShapes hc F.sh cs) k :=
    ctor_frok h.hk h.hne cs ⟨h.frk, fun l0 hh hl0 => by rw [hd l0] at hl0; cases hl0⟩
  have hys' : All2 (fun lc y => hndAt L.cf lc.2 (env hc) y) cs ys :=
    forall₂_zip hys fun lc y _ hy => (hndAt_multi hm' _ _ _).2 ⟨t₀, h.hd, by rw [ht, part_multi hm']; exact hy⟩
  have hne : F.live ≠ F.fr := hL ▸ h.hne
  refine ⟨rfl, hok, (ctor_loc cs (loc_refl hd env real) hys').upd_env _ hok.frame,
    (ctor_hndok cs fun l0 hh hl0 => by rw [hd l0] at hl0; cases hl0).upd hok.frame _,
    Source.upd_same _ _ _, ?_⟩
  refine CurOK.start (F := { F with sh := ctorShapes hc F.sh cs, ctor := none }) hS
    (hL ▸ h.hk) hne (t := t₀) ?_ (ht ▸ TupOK.of_multi hlen)
  show upd env F.fr _ F.live = _
  rw [Source.upd_other _ _ hne, hL]; exact h.hd

variable (ob : Val → Val)

/-- The constructor row's term, forward. -/
theorem ctorTerm_fwd (fr : Var) : ∀ (cs : List (LocalId × Nat)) {ph : SpockIR.Env} {env : CEnv}
    {t : ITm} {log : List (Event OpE)} {o : Out Unit Err (Val × Val)},
    env fr = .data (encEnv ph) →
    SEval (hd (L.den c fuel)) ob (t.toTm (L.den c fuel))
      (upd env fr (.data (encEnv (phL ph cs)))) () log o →
    SEval (hd (L.den c fuel)) ob ((ctorTerm fr cs t).toTm (L.den c fuel)) env () log o
  | [], _, _, _, _, _, he, hs => by
    simp only [phL, ctorTerm] at hs ⊢
    rwa [upd_self_eq he] at hs
  | (l, _) :: cs, ph, env, t, log, o, he, hs => by
    simp only [ctorTerm, ITm.toTm]
    refine SEval.actOk (s' := ()) (d := encEnv (ph.put l (Wrap.hnd.apply (encEnv ph)))) ?_ ?_
    · rw [obs2 he he, run_put]; exact Act.run_pure.2 rfl
    · refine ctorTerm_fwd fr cs (Source.upd_same _ _ _) ?_
      rw [Source.upd_upd]; exact hs

/-- The constructor row's term, backward. -/
theorem ctorTerm_bwd (fr : Var) : ∀ (cs : List (LocalId × Nat)) {ph : SpockIR.Env} {env : CEnv}
    {t : ITm} {log : List (Event OpE)} {o : Out Unit Err (Val × Val)},
    env fr = .data (encEnv ph) →
    SEval (hd (L.den c fuel)) ob ((ctorTerm fr cs t).toTm (L.den c fuel)) env () log o →
    SEval (hd (L.den c fuel)) ob (t.toTm (L.den c fuel))
      (upd env fr (.data (encEnv (phL ph cs)))) () log o
  | [], _, _, _, _, _, he, hs => by
    simp only [phL, ctorTerm] at hs ⊢
    rwa [upd_self_eq he]
  | (l, _) :: cs, ph, env, t, log, o, he, hs => by
    simp only [ctorTerm, ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs2 he he, run_put] at ha
      cases Act.run_pure.1 ha
      have := ctorTerm_bwd fr cs (Source.upd_same _ _ _) hk
      rwa [Source.upd_upd] at this
    · rw [obs2 he he, run_put] at ha
      cases Act.run_pure.1 ha

/-- A frame whose locals are all data has no handle to read. -/
theorem RdAt.not_data {recv : Expr} {hv : Var} {pre : List PathV}
    (hD : ∀ l, F.sh.get l = .data) (h : RdAt L F recv hv pre) : False := by
  cases h with
  | one _ hr =>
    obtain ⟨l0, hl0⟩ := hr.hvar
    rw [hD l0] at hl0; cases hl0
  | many _ hmr =>
    cases hmr with
    | st _ _ _ hs _ => rw [hD _] at hs; cases hs

/-- **Successors of `init` are good runs.** A successor of a step before the constructor is a
good run of the step's term from a handle the constructor makes. -/
theorem pre_fwd (H : Hyp L c fuel S) {s : Step} {t : ITm} (h : Tr L S F k s t) :
    ∀ {hc : Var} {real : SpockIR.Env}, F.ctor = some hc → F.live = hc → F.steps = [] →
    (∀ l, F.sh.get l = .data) →
    ∀ {s' : Val}, Steps (sem c fuel) real s (.ok s') →
    ∃ t₀, CtorRun L c fuel t₀ ∧
      ∀ {env : CEnv}, PreE F.fr k hc real env t₀ →
      ∃ log o, SEval (hd (L.den c fuel)) ob (t.toTm (L.den c fuel)) env () log o ∧ Good L o s' := by
  induction h with
  | @rdIte F k cnd nm recv rest hv pre av x b st se t e hrc hrd =>
    intro hc real hC hL hS hD s' hst
    exact (hrd.not_data hD).elim
  | @rdLet F k l v nm recv rest hv pre av x ks t hrc hrd =>
    intro hc real hC hL hS hD s' hst
    exact (hrd.not_data hD).elim
  | @yield F k e h x hsg hy hx =>
    intro hc real hC hL hS hD s' hst
    obtain ⟨l0, hl0⟩ := hy.hvar
    rw [hD l0] at hl0; cases hl0
  | stop => intro hc real hC hL hS hD s' hst; cases hst
  | anyNil =>
    intro hc real hC hL hS hD s' hst
    cases hst with
    | any hb _ => cases hb
  | @let_ F k l v ks shp t hl _ ih =>
    intro hc real hC hL hS hD s' hst
    cases hst with
    | let_ hev hrest =>
    cases hl.data hD
    obtain ⟨t₀, hct, hk⟩ := ih hC hL hS (allData_set hD l) hrest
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
    intro hc real hC hL hS hD s' hst
    cases hst with
    | oneOf hdom hx hrest =>
    obtain ⟨t₀, hct, hk⟩ := ih hC hL hS (allData_set hD l) hrest
    refine ⟨t₀, hct, fun {env} hE => ?_⟩
    obtain ⟨log, o, hk, hg⟩ := hk (hE.rebind _)
    refine ⟨log, o, ?_, hg⟩
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) ?_ hk
    rw [obs1 hE.fr]
    exact (run_oneOf_ok _ real l d hdom).2 ⟨_, hx, rfl⟩
  | @any F k cv bs ts hne hc' hlen hts ih =>
    intro hc real hC hL hS hD s' hst
    cases hst with
    | any hb hrest =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hit : i < ts.length := hlen ▸ hi
    obtain ⟨t₀, hct, hk⟩ := ih i bs[i] ts[i] (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hit) hC hL hS hD hrest
    refine ⟨t₀, hct, fun {env} hE => ?_⟩
    obtain ⟨log, o, hk, hg⟩ := hk (hE.fresh hc' (.data (.int (Int.ofNat i))))
    refine ⟨log, o, ?_, hg⟩
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) (d := .int (Int.ofNat i)) ((run_choice _ _ _).2 ⟨i, hi, rfl⟩) ?_
    exact (seval_chain _ (i := i) (fun m => by rw [Source.upd_same]; exact idx_int m i) ts 0
      (Nat.zero_le _) (by simpa using hit)).2 ⟨ts[i], by simp, hk⟩
  | @ite F k cnd b st se t e hcl hb _ _ iht ihe =>
    intro hc real hC hL hS hD s' hst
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
      obtain ⟨t₀, hct, hk⟩ := iht hC hL hS hD hrest
      refine ⟨t₀, hct, fun {env} hE => ?_⟩
      obtain ⟨log, o, hk, hg⟩ := hk (hE.fresh hb (.data (.bool true)))
      simp only [ITm.toTm]
      exact ⟨log, o, SEval.actOk (s' := ()) (hact hE.fr)
        (SEval.iteT (by rw [Source.upd_same]; rfl) hk), hg⟩
    | false =>
      obtain ⟨t₀, hct, hk⟩ := ihe hC hL hS hD hrest
      refine ⟨t₀, hct, fun {env} hE => ?_⟩
      obtain ⟨log, o, hk, hg⟩ := hk (hE.fresh hb (.data (.bool false)))
      simp only [ITm.toTm]
      exact ⟨log, o, SEval.actOk (s' := ()) (hact hE.fr)
        (SEval.iteF (by rw [Source.upd_same]; rfl) hk), hg⟩
  | @match_ F k sc arms m ts hcl hm hlen hbinds hts ih =>
    intro hc real hC hL hS hD s' hst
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
      obtain ⟨t₀, hct, hk⟩ := ih i p _ ts[i] hi (List.getElem?_eq_getElem hit) hC hL hS hD hrest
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
  | @op F k l a recv rest ks mk h av h' x kk t hsg hm himpl hrecv hclean hav hh' hx hne hlt1 hlt2 _ ih =>
    intro hc real hC hL hS hD s' hst
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | opK _ _ _ hrecv =>
    intro hc real hC hL hS hD s' hst
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | opI _ _ _ hrecv =>
    intro hc real hC hL hS hD s' hst
    obtain ⟨l0, hl0, -⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | keyed hsg hky =>
    intro hc real hC hL hS hD s' hst
    cases hky with
    | upd _ _ _ hsl => rw [hD] at hsl; cases hsl
    | fill _ hc' _ hb _ _ hy =>
      rw [L.single hsg H.ne] at hy
      obtain ⟨hsh, -⟩ := fill_form hc' hb hy
      rw [hD] at hsh; cases hsh
  | call _ _ _ _ _ hct =>
    intro hc real hC hL hS hD s' hst
    rw [hct] at hC; cases hC
  | @ctor F k l a ks h t hsg hct ha htr _ =>
    intro hc real hC hL hS hD s' hst
    rw [hct] at hC; cases hC
    subst ha
    cases hst with
    | bind hv hcall hmem hrest =>
    rename_i vals succs t₀
    cases evals_nil hv
    refine ⟨t₀, ⟨fun _ => (call_sem_ok hcall _).1 hmem, fun hm' => (by rw [hsg] at hm'; cases hm')⟩,
      fun {env} hE => ?_⟩
    obtain ⟨log, o, hk, hg⟩ :=
      tr_fwd ob H htr (hE.inv hsg hD l (Wrap.hnd.apply (encEnv real))) hrest
    refine ⟨log, o, ?_, hg⟩
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) ?_ hk
    rw [obs2 hE.fr hE.fr, run_put]
    exact Act.run_pure.2 rfl
  | myLoc _ _ hs =>
    intro hc real hC hL hS hD s' hst
    rw [hD] at hs; cases hs
  | myUpd _ _ hs =>
    intro hc real hC hL hS hD s' hst
    rw [hD] at hs; cases hs
  | myStruct _ _ _ hct =>
    intro hc real hC hL hS hD s' hst
    rw [hct] at hC; cases hC
  | mop _ _ _ _ hr =>
    intro hc real hC hL hS hD s' hst
    cases hr with
    | st _ _ _ hs => rw [hD] at hs; cases hs
    | stK _ _ _ hs => rw [hD] at hs; cases hs
    | inst _ hs => rw [hD] at hs; cases hs
  | @mctor F k l a args ks mk h cs rest t hm hmk hn hct hb hl hnd htr _ =>
    intro hc real hC hL hS hD s' hst
    rw [hct] at hC; cases hC
    obtain ⟨ys, hys, hrest⟩ := ctorBlock_fwd _ _ hb hst
    have hlt : ∀ x ∈ cs.map (·.2), x < L.cf.length := by
      intro x hx
      obtain ⟨lc, hlc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a', ha'⟩ := ctorBlock_lt _ _ hb lc hlc
      exact H.clen ▸ (List.getElem?_eq_some_iff.1 ha').1
    have hts : ∀ x, x < L.cf.length →
        ((List.range L.cf.length).map (pick cs ys)).getD x P = pick cs ys x := by
      intro x hx
      simp [List.getD_eq_getElem?_getD, hx]
    have hys' : All2 (fun lc y => ((List.range L.cf.length).map (pick cs ys)).getD lc.2 P = y)
        cs ys := forall₂_zip hys fun lc y hz _ => by
      rw [hts _ (hlt _ (List.mem_map_of_mem (List.of_mem_zip hz).1))]
      exact pick_zip hnd lc y hz
    refine ⟨.tuple ((List.range L.cf.length).map (pick cs ys)),
      ⟨fun hm' => (by rw [hm] at hm'; cases hm'), fun _ => ⟨_, rfl, by simp [H.clen], ?_⟩⟩,
      fun {env} hE => ?_⟩
    · intro i a' y ha' hy
      simp only [List.getElem?_map] at hy
      by_cases hi : i < L.cf.length
      · rw [List.getElem?_range hi] at hy
        cases hy
        obtain ⟨lc, hlc, hlc2⟩ := List.mem_map.1 (mem_of_nodup_lt hnd hlt (by simp [hl]) hi)
        obtain ⟨y', hz, a'', ha'', hrun⟩ := forall₂_zip_of hys lc hlc
        rw [hlc2, ha'] at ha''
        cases ha''
        rw [← hlc2, pick_zip hnd lc y' hz]
        exact hrun
      · rw [List.getElem?_eq_none (by simpa using hi)] at hy
        cases hy
    · obtain ⟨log, o, hk, hg⟩ := tr_fwd ob H htr
        (hE.minv hm hD hS hL rfl (by simp) hys') hrest
      exact ⟨log, o, ctorTerm_fwd ob F.fr cs hE.fr hk, hg⟩

/-- **Runs of `init` are successors, unless the step can fail.** A run of the term of a step
before the constructor, from a handle the constructor makes, is good for a successor of the
step, or the step has a failing run. -/
theorem pre_bwd (H : Hyp L c fuel S) {s : Step} {t : ITm} (h : Tr L S F k s t) :
    ∀ {hc : Var} {real : SpockIR.Env} {env : CEnv} {t₀ : Val}, F.ctor = some hc → F.live = hc →
    F.steps = [] → (∀ l, F.sh.get l = .data) → CtorRun L c fuel t₀ →
    PreE F.fr k hc real env t₀ →
    ∀ {log : List (Event OpE)} {o : Out Unit Err (Val × Val)},
    SEval (hd (L.den c fuel)) ob (t.toTm (L.den c fuel)) env () log o →
    (∃ e, Steps (sem c fuel) real s (.error e)) ∨
      ∃ s', Good L o s' ∧ Steps (sem c fuel) real s (.ok s') := by
  induction h with
  | @rdIte F k cnd nm recv rest hv pre av x b st se t e hrc hrd =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    exact (hrd.not_data hD).elim
  | @rdLet F k l v nm recv rest hv pre av x ks t hrc hrd =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    exact (hrd.not_data hD).elim
  | @yield F k e h x hsg hy hx =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    obtain ⟨l0, hl0⟩ := hy.hvar
    rw [hD l0] at hl0; cases hl0
  | stop =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, _⟩ | ⟨er, ha, _⟩
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
  | anyNil =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, _⟩ | ⟨er, ha, _⟩
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
  | @let_ F k l v ks shp t hl _ ih =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    cases hl.data hD
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hE.fr, run_letE] at ha
      obtain ⟨y, hp, hd⟩ := M.bind_ok (run_liftM_ok.1 ha)
      cases hd
      have hp' : (sem c fuel).eval real v = .ok y := hp
      rcases ih hC hL hS (allData_set hD l) hT (hE.rebind _) hk with ⟨e, he⟩ | ⟨s', hg, hst⟩
      · exact Or.inl ⟨e, .let_ hp' he⟩
      · exact Or.inr ⟨s', hg, .let_ hp' hst⟩
    · rw [obs1 hE.fr, run_letE] at ha
      have hp : (sem c fuel).eval real v = .error er := M.bind_pure_err (run_liftM_err.1 ha)
      exact Or.inl ⟨er, .letErr hp⟩
  | @oneOf F k l d ks t hd _ ih =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    simp only [ITm.toTm] at hs
    cases hdm : (sem c fuel).domain real d with
    | error er => exact Or.inl ⟨er, .oneOfErr hdm⟩
    | ok xs =>
      rcases seval_act_iff.1 hs with ⟨d', ha, hk⟩ | ⟨er, ha, -, rfl⟩
      · rw [obs1 hE.fr] at ha
        obtain ⟨x, hx, hd'⟩ := (run_oneOf_ok _ real l d hdm).1 ha
        cases hd'
        rcases ih hC hL hS (allData_set hD l) hT (hE.rebind _) hk with ⟨e, he⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e, .oneOf hdm hx he⟩
        · exact Or.inr ⟨s', hg, .oneOf hdm hx hst⟩
      · rw [obs1 hE.fr] at ha
        obtain ⟨x, hx, hd'⟩ := (run_oneOf_ok _ real l d hdm).1 ha
        cases hd'
  | @any F k cv bs ts hne hc' hlen hts ih =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · obtain ⟨i, hi, hd⟩ := (run_choice _ _ _).1 ha
      cases hd
      have hit : i < ts.length := hlen ▸ hi
      obtain ⟨t', ht', hk'⟩ := (seval_chain _ (i := i)
        (fun m => by rw [Source.upd_same]; exact idx_int m i) ts 0 (Nat.zero_le _)
        (by simpa using hit)).1 hk
      rw [Nat.sub_zero] at ht'
      rcases ih i bs[i] t' (List.getElem?_eq_getElem hi) ht' hC hL hS hD hT (hE.fresh hc' _) hk' with
        ⟨e, he⟩ | ⟨s', hg, hst⟩
      · exact Or.inl ⟨e, .any (List.getElem_mem hi) he⟩
      · exact Or.inr ⟨s', hg, .any (List.getElem_mem hi) hst⟩
    · obtain ⟨i, hi, hd⟩ := (run_choice _ _ _).1 ha
      cases hd
  | @ite F k cnd b st se t e hcl hb _ _ iht ihe =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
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
        rcases iht hC hL hS hD hT (hE.fresh hb _) he with ⟨e', he'⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e', .ite hbv' he'⟩
        · exact Or.inr ⟨s', hg, .ite hbv' hst⟩
      · rw [Source.upd_same] at hp
        have hbf : bv = false := hp
        subst hbf
        rcases ihe hC hL hS hD hT (hE.fresh hb _) he with ⟨e', he'⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e', .ite hbv' he'⟩
        · exact Or.inr ⟨s', hg, .ite hbv' hst⟩
    · rw [obs1 hE.fr, run_cond'] at ha
      have hbv := M.bind_pure_err (run_liftM_err.1 ha)
      exact Or.inl ⟨er, .iteErr hbv⟩
  | @match_ F k sc arms m ts hcl hm hlen hbinds hts ih =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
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
          rcases ih i p b ts[i] hi (List.getElem?_eq_getElem hit) hC hL hS hD hT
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
  | @op F k l a recv rest ks mk h av h' x kk t hsg hm himpl hrecv hclean hav hh' hx hne hlt1 hlt2 _ ih =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | opK _ _ _ hrecv =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | opI _ _ _ hrecv =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    obtain ⟨l0, hl0, -⟩ := hrecv.hvar
    rw [hD l0] at hl0; cases hl0
  | keyed hsg hky =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    cases hky with
    | upd _ _ _ hsl => rw [hD] at hsl; cases hsl
    | fill _ hc' _ hb _ _ hy =>
      rw [L.single hsg H.ne] at hy
      obtain ⟨hsh, -⟩ := fill_form hc' hb hy
      rw [hD] at hsh; cases hsh
  | call _ _ _ _ _ hct =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    rw [hct] at hC; cases hC
  | @ctor F k l a ks h t hsg hct ha htr _ =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    rw [hct] at hC; cases hC
    subst ha
    have hv : (sem c fuel).evals real [] = .ok [] := by rw [sem_evals]; simp only [evalsF]; rfl
    cases hcall : (sem c fuel).call L.ctor0 [] with
    | error e => exact Or.inl ⟨e, .bindCallErr hv hcall⟩
    | ok succs =>
      have hmem : t₀ ∈ succs := (call_sem_ok hcall _).2 (hT.1 hsg)
      simp only [ITm.toTm] at hs
      rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
      · rw [obs2 hE.fr hE.fr, run_put] at ha
        cases Act.run_pure.1 ha
        rcases tr_bwd ob H htr (hE.inv hsg hD l _) hk with ⟨e, he⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e, .bind hv hcall hmem he⟩
        · exact Or.inr ⟨s', hg, .bind hv hcall hmem hst⟩
      · rw [obs2 hE.fr hE.fr, run_put] at ha
        cases Act.run_pure.1 ha
  | myLoc _ _ hs =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs'
    rw [hD] at hs; cases hs
  | myUpd _ _ hs =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs'
    rw [hD] at hs; cases hs
  | myStruct _ _ _ hct =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    rw [hct] at hC; cases hC
  | mop _ _ _ _ hr =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs'
    cases hr with
    | st _ _ _ hs => rw [hD] at hs; cases hs
    | stK _ _ _ hs => rw [hD] at hs; cases hs
    | inst _ hs => rw [hD] at hs; cases hs
  | @mctor F k l a args ks mk h cs rest t hm hmk hn hct hb hl hnd htr _ =>
    intro hc real env t₀ hC hL hS hD hT hE log o hs
    rw [hct] at hC; cases hC
    obtain ⟨ts, rfl, htl, hruns⟩ := hT.2 hm
    have hys : All2 (fun lc y => ts.getD lc.2 P = y) cs (cs.map fun lc => ts.getD lc.2 P) :=
      forall₂_map fun _ _ => rfl
    have hcr : All2 (CRun L c fuel) cs (cs.map fun lc => ts.getD lc.2 P) :=
      forall₂_map fun lc hlc => by
        obtain ⟨a', ha'⟩ := ctorBlock_lt _ _ hb lc hlc
        have hi : lc.2 < ts.length := htl ▸ (List.getElem?_eq_some_iff.1 ha').1
        exact ⟨a', ha', hruns _ a' _ ha'
          (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])⟩
    have hk := ctorTerm_bwd ob F.fr cs hE.fr hs
    rcases tr_bwd ob H htr (hE.minv hm hD hS hL rfl (htl.trans H.clen) hys) hk with
      ⟨e, he⟩ | ⟨s', hg, hst⟩
    · rcases ctorBlock_bwd _ _ hb hcr he with h1 | h1
      · exact Or.inl h1
      · exact Or.inl ⟨e, h1⟩
    · rcases ctorBlock_bwd _ _ hb hcr hst with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨s', hg, h1⟩

end Discipline
