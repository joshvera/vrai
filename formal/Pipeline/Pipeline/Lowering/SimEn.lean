import Pipeline.Lowering.LiftS

/-!
# `enabled` (F0020, L3)

The IR's `enabled(a(args))` reads the action's outcomes in order up to the first
(`SpockIR.firstOk`): an error before the first successor is the answer, one after it is not
raised. `elabModel` writes it as `enabledOf` of the action: `any` a disjunction, a choice an
`exists`, a `require` a conjunction, each evaluated left to right with short circuits, and a
yield's value evaluated.

The two read the outcomes in the same order where a choice ranges over a domain in the IR's
order, which `SimD` gives (an increasing list, which `sortVals` fixes), and where every call of
another action is a tail call. The IR finds all of a callee's successors before it continues
the caller, so an error of the callee after a successor still counts; when the caller's rest
only yields the callee's successor, that rest has an outcome for every successor, and
`enabled` of the callee is `enabled` of the call. `liftSW` with `en` lifts only these forms:
no choice of a map, no `match`, tail calls only. `EnS` states the agreement for a lifted step
and `liftSW_en_sound` proves it.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Action Cfg evalExistsList sortVals)
open SpockIR (Ctx Env LocalId evalF evalsF domainF TyId Step stepD anyD semAt Prog collect outs
  outsF actionD firstOk Outs)
open Pipeline.Surface (enabledOf enabledAny)
open Pipeline.IR (bind_ok pure_ok sortVals_inc)
open Composed (Act)

/-! ### Outcomes in order -/

section outs

theorem outs_lift_ok {α : Type} {a : α} {k : α → Prog} : outs (Prog.lift (.ok a) k) = outs (k a) :=
  rfl

theorem outs_lift_err {α : Type} {e : SpockIR.Err} {k : α → Prog} :
    outs (Prog.lift (.error e) k) = [some (.err e default)] := rfl

theorem outs_none : outs Prog.none = [] := rfl

theorem outs_set {v : IVal} : outs (Act.set v : Prog) = [some (.ok () v)] := rfl

theorem outs_oneOf {α : Type} (xs : List α) (k : α → Prog) :
    outs (Prog.oneOf xs k) = xs.flatMap fun x => outs (k x) := by
  unfold outs Prog.oneOf
  simp only [Composed.Act.eval, Composed.Act.pick, Composed.Dom.enum, List.map_map]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, Function.comp, ih]; rfl

theorem outs_or (p q : Prog) : outs (Prog.or p q) = outs p ++ outs q := by
  unfold Prog.or; rw [outs_oneOf]; simp

theorem firstOk_err {e : SpockIR.Err} {s : IVal} {rest : Outs} {b : Bool} :
    firstOk (some (.err e s) :: rest) = .ok b ↔ False := by
  simp [firstOk, throw, throwThe, MonadExceptOf.throw]

theorem firstOk_none {rest : Outs} {b : Bool} : firstOk (none :: rest) = .ok b ↔ False := by
  simp [firstOk, throw, throwThe, MonadExceptOf.throw]

theorem firstOk_ok {s : IVal} {rest : Outs} {b : Bool} :
    firstOk (some (.ok () s) :: rest) = .ok b ↔ b = true := by
  simp [firstOk, pure, Except.pure, eq_comm]

/-- An empty list has no successor; a non-empty one is decided by its first outcome. -/
theorem firstOk_append {l₁ l₂ : Outs} {b : Bool} (h : firstOk (l₁ ++ l₂) = .ok b) :
    (l₁ = [] ∧ firstOk l₂ = .ok b) ∨ (firstOk l₁ = .ok true ∧ b = true) := by
  cases l₁ with
  | nil => exact .inl ⟨rfl, h⟩
  | cons o rest =>
    right
    match o with
    | none => exact (firstOk_none.1 h).elim
    | some (.err e s) => exact (firstOk_err.1 h).elim
    | some (.ok () s) => exact ⟨firstOk_ok.2 rfl, firstOk_ok.1 h⟩

theorem firstOk_nil_iff {b : Bool} : firstOk [] = .ok b ↔ b = false := by
  simp [firstOk, pure, Except.pure, eq_comm]

/-- Outcomes that collect without error: there is a successor iff there is one. -/
theorem firstOk_of_collect : ∀ {l : Outs} {succs : List IVal}, collect l = .ok succs →
    firstOk l = .ok (!succs.isEmpty)
  | [], succs, h => by
    simp only [collect, pure_ok] at h; subst h; rfl
  | none :: _, _, h => by simp [collect, Pipeline.IR.throw_ok] at h
  | some (.err _ _) :: _, _, h => by simp [collect, Pipeline.IR.throw_ok] at h
  | some (.ok () s) :: rest, succs, h => by
    simp only [collect, bind_ok, pure_ok] at h
    obtain ⟨r, -, rfl⟩ := h
    rfl

end outs

/-! ### The relation -/

/-- The continuation `κ` is enabled for every value of type `ty` the step may yield: what
`enabled` reads off a tail call's rest. -/
def KEn (C : Cx) (Φ : ValEnv → Prop) (κ : Kont) (ty : TyId) : Prop :=
  ∀ (fuel : Nat) (δ : GEnv C fuel) (ρ : ValEnv) (t : TypedTLA.Expr) (w : IVal), Φ ρ →
    evalM cfgE δ ρ t = .ok (bk C.c.prog w) → VT C.c.prog ty w →
    evalM cfgE δ ρ (enabledOf (κ.ap t)) = .ok (.bool true)

/-- **`enabled` of the lift `a` of the step `st` is the IR's**: where the IR reads its outcomes
up to the first successor without error, `enabledOf a` gives the same answer. -/
def EnS (C : Cx) (N : Nat) (sc : Scope) (U : List Var) (κ : Kont) (ty : TyId) (st : Step)
    (a : Action) : Prop :=
  ∀ (Φ : ValEnv → Prop) (n fuel : Nat) (δ : GEnv C fuel) (ρ : ValEnv) (env : Env) (b : Bool),
    Stable Φ U → KEn C Φ κ ty → Rel C N sc ρ env → Φ ρ →
    firstOk (outs (stepD (semAt n C.c fuel) env st)) = .ok b →
    evalM cfgE δ ρ (enabledOf a) = .ok (.bool b)

/-- One `EnS` per branch, in order. -/
def EnSs (C : Cx) (N : Nat) (sc : Scope) (U : List Var) (κ : Kont) (ty : TyId) :
    List Step → List Action → Prop
  | [], [] => True
  | b :: bs, a :: as => EnS C N sc U κ ty b a ∧ EnSs C N sc U κ ty bs as
  | _, _ => False

theorem kEn_ret {C : Cx} {Φ : ValEnv → Prop} {ty : TyId} : KEn C Φ .ret ty := by
  intro fuel δ ρ t w _ ht _
  simp [Kont.ap, enabledOf, evalM, ht]

/-! ### The rules -/

variable {C : Cx} {N : Nat} {sc : Scope} {U : List Var} {κ : Kont} {ty : TyId}

theorem enS_yield {e : SpockIR.Expr} {t : TypedTLA.Expr} {f : Nat} (he : Sim C N sc e t)
    (hty : tyEqv C.c.prog f (tyOf e) ty = true) : EnS C N sc U κ ty (.yield e) (κ.ap t) := by
  intro Φ n fuel δ ρ env b _ hK hR hΦ h
  have hp : stepD (semAt n C.c fuel) env (.yield e) =
      Prog.lift (evalF n C.c fuel env e) Act.set := by simp only [stepD, semAt]
  rw [hp] at h
  cases hw : evalF n C.c fuel env e with
  | error err => rw [hw, outs_lift_err] at h; exact (firstOk_err.1 h).elim
  | ok w =>
    rw [hw, outs_lift_ok, outs_set] at h
    cases firstOk_ok.1 h
    obtain ⟨e1, v1⟩ := he n fuel δ ρ env w hR hw
    exact hK fuel δ ρ t w hΦ e1 (VT.eqv f hty v1)

theorem enS_stop : EnS C N sc U κ ty .stop (.any []) := by
  intro Φ n fuel δ ρ env b _ _ _ _ h
  simp only [stepD, outs_none] at h
  cases firstOk_nil_iff.1 h
  rfl

theorem enS_let {l : LocalId} {v : SpockIR.Expr} {s : Step} {x : Var} {tv : TypedTLA.Expr}
    {a : Action} (hl : l < N) (hf : freshFor sc l x = true) (hx : x ∉ U)
    (hv : Sim C N sc v tv) (ha : EnS C N ((l, x, tyOf v) :: sc) U κ ty s a) :
    EnS C N sc U κ ty (.let_ l v s) (.letAct x tv a) := by
  intro Φ n fuel δ ρ env b hst hK hR hΦ h
  have hp : stepD (semAt n C.c fuel) env (.let_ l v s) =
      Prog.lift (evalF n C.c fuel env v) fun w => stepD (semAt n C.c fuel) (env.put l w) s := by
    simp only [stepD, semAt]
  rw [hp] at h
  cases hw : evalF n C.c fuel env v with
  | error err => rw [hw, outs_lift_err] at h; exact (firstOk_err.1 h).elim
  | ok w =>
    rw [hw, outs_lift_ok] at h
    obtain ⟨e1, v1⟩ := hv n fuel δ ρ env w hR hw
    simp only [enabledOf, evalM, e1]
    exact ha Φ n fuel δ _ _ b hst hK (hR.put hl hf v1) (hst ρ x _ hx hΦ) h

/-- A choice over the values `xs`, in order: the first with a successor decides. -/
theorem exists_first {f : Val → TypedTLA.EvalRes} {g : IVal → Outs} {p : SpockIR.Program} :
    ∀ {xs : List IVal} {b : Bool},
    (∀ x ∈ xs, ∀ b', firstOk (g x) = .ok b' → f (bk p x) = .ok (.bool b')) →
    firstOk (xs.flatMap g) = .ok b → evalExistsList f (bkL p xs) = .ok (.bool b)
  | [], b, _, h => by
    simp only [List.flatMap_nil] at h
    cases firstOk_nil_iff.1 h; rfl
  | x :: xs, b, hf, h => by
    rw [List.flatMap_cons] at h
    rcases firstOk_append h with ⟨hx, hr⟩ | ⟨hx, rfl⟩
    · have := hf x List.mem_cons_self false (by rw [hx]; rfl)
      simp only [bkL, evalExistsList, this]
      exact exists_first (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hr
    · have := hf x List.mem_cons_self true hx
      simp only [bkL, evalExistsList, this]

theorem enS_oneOf {l : LocalId} {d : SpockIR.Domain} {s : Step} {x : Var} {el : TyId}
    {td : TypedTLA.Expr} {a : Action} (hl : l < N) (hf : freshFor sc l x = true) (hx : x ∉ U)
    (hd : SimD C N sc d el td) (ha : EnS C N ((l, x, el) :: sc) U κ ty s a) :
    EnS C N sc U κ ty (.oneOf l d s) (.oneOf x td a) := by
  intro Φ n fuel δ ρ env b hst hK hR hΦ h
  have hp : stepD (semAt n C.c fuel) env (.oneOf l d s) =
      Prog.lift (domainF n C.c fuel env d) fun xs =>
        Prog.oneOf xs fun w => stepD (semAt n C.c fuel) (env.put l w) s := by
    simp only [stepD, semAt]
  rw [hp] at h
  cases hxs : domainF n C.c fuel env d with
  | error err => rw [hxs, outs_lift_err] at h; exact (firstOk_err.1 h).elim
  | ok xs =>
    rw [hxs, outs_lift_ok, outs_oneOf] at h
    obtain ⟨e1, v1, i1⟩ := hd n fuel δ ρ env xs hR hxs
    simp only [enabledOf, evalM, e1, sortVals_inc (inc_bkL v1 i1)]
    refine exists_first (fun w hw b' hb => ?_) h
    have hvt : VT C.c.prog el w := (VTE_iff.1 v1) w hw
    exact ha Φ n fuel δ _ _ b' hst hK (hR.put hl hf hvt) (hst ρ x _ hx hΦ) hb

theorem enS_anyL {Φ : ValEnv → Prop} {n fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env}
    (hst : Stable Φ U) (hK : KEn C Φ κ ty) (hR : Rel C N sc ρ env) (hΦ : Φ ρ) :
    ∀ {bs : List Step} {as : List Action} {b : Bool}, EnSs C N sc U κ ty bs as →
    firstOk (outs (anyD (semAt n C.c fuel) env bs)) = .ok b →
    evalM cfgE δ ρ (enabledAny as) = .ok (.bool b)
  | [], [], b, _, h => by
    simp only [anyD, outs_none] at h
    cases firstOk_nil_iff.1 h; rfl
  | [b₁], [a₁], b, hs, h => by
    simp only [anyD, outs_or, outs_none, List.append_nil] at h
    exact hs.1 Φ n fuel δ ρ env b hst hK hR hΦ h
  | b₁ :: b₂ :: bs, a₁ :: a₂ :: as, b, hs, h => by
    rw [anyD, outs_or] at h
    rcases firstOk_append h with ⟨h1, hr⟩ | ⟨h1, rfl⟩
    · have e1 := hs.1 Φ n fuel δ ρ env false hst hK hR hΦ (by rw [h1]; rfl)
      have e2 := enS_anyL (δ := δ) hst hK hR hΦ (bs := b₂ :: bs) (as := a₂ :: as) hs.2 hr
      simp only [enabledAny] at e2 ⊢
      simp only [evalM, e1, e2]
    · have e1 := hs.1 Φ n fuel δ ρ env true hst hK hR hΦ h1
      simp only [enabledAny, evalM, e1]
  | [], _ :: _, _, hs, _ | _ :: _, [], _, hs, _ => hs.elim
  | [_], _ :: _ :: _, _, hs, _ => hs.2.elim
  | _ :: _ :: _, [_], _, hs, _ => hs.2.elim

theorem enS_any {bs : List Step} {as : List Action} (hs : EnSs C N sc U κ ty bs as) :
    EnS C N sc U κ ty (.any bs) (.any as) := by
  intro Φ n fuel δ ρ env b hst hK hR hΦ h
  simp only [stepD] at h
  exact enS_anyL hst hK hR hΦ hs h

/-- The condition of an `if`, read once. -/
theorem enS_cond {cnd : SpockIR.Expr} {tc : TypedTLA.Expr} {t e : Step} {n fuel : Nat}
    {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {b : Bool} (hc : Sim C N sc cnd tc)
    (hR : Rel C N sc ρ env)
    (h : firstOk (outs (stepD (semAt n C.c fuel) env (.ite cnd t e))) = .ok b) :
    ∃ c, evalM cfgE δ ρ tc = .ok (.bool c) ∧
      firstOk (outs (stepD (semAt n C.c fuel) env (if c then t else e))) = .ok b := by
  have hp : stepD (semAt n C.c fuel) env (.ite cnd t e) =
      Prog.lift (evalF n C.c fuel env cnd >>= SpockIR.Val.asBool) fun c =>
        if c then stepD (semAt n C.c fuel) env t else stepD (semAt n C.c fuel) env e := by
    simp only [stepD, semAt]
  rw [hp] at h
  cases hb : (evalF n C.c fuel env cnd >>= SpockIR.Val.asBool) with
  | error err => rw [hb, outs_lift_err] at h; exact (firstOk_err.1 h).elim
  | ok c =>
    rw [hb, outs_lift_ok] at h
    obtain ⟨w, hw, hwb⟩ := bind_ok.1 hb
    refine ⟨c, hc.bool (δ := δ) hR (by rw [hw, Pipeline.IR.asBool_ok.1 hwb]), ?_⟩
    cases c <;> simpa using h

theorem enS_req {cnd : SpockIR.Expr} {t : Step} {tc : TypedTLA.Expr} {aT : Action}
    (hc : Sim C N sc cnd tc) (ht : EnS C N sc U κ ty t aT) :
    EnS C N sc U κ ty (.ite cnd t .stop) (.req tc aT) := by
  intro Φ n fuel δ ρ env b hst hK hR hΦ h
  obtain ⟨c, ec, h⟩ := enS_cond (δ := δ) hc hR h
  cases c with
  | true =>
    have := ht Φ n fuel δ ρ env b hst hK hR hΦ (by simpa using h)
    simp only [enabledOf, evalM, ec, this]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, stepD, outs_none] at h
    cases firstOk_nil_iff.1 h
    simp only [enabledOf, evalM, ec]

theorem enS_ite {cnd : SpockIR.Expr} {t e : Step} {tc : TypedTLA.Expr} {aT ae : Action}
    (hc : Sim C N sc cnd tc) (ht : EnS C N sc U κ ty t aT) (he : EnS C N sc U κ ty e ae) :
    EnS C N sc U κ ty (.ite cnd t e) (.any [.req tc aT, .req (.not tc) ae]) := by
  intro Φ n fuel δ ρ env b hst hK hR hΦ h
  obtain ⟨c, ec, h⟩ := enS_cond (δ := δ) hc hR h
  cases c with
  | true =>
    have := ht Φ n fuel δ ρ env b hst hK hR hΦ (by simpa using h)
    cases b <;> simp [enabledAny, enabledOf, evalM, ec, this]
  | false =>
    have := he Φ n fuel δ ρ env b hst hK hR hΦ (by simpa using h)
    simp [enabledAny, enabledOf, evalM, ec, this]

/-! ### Tail calls of actions -/

theorem enabledOf_letsA : ∀ (ls : List (Var × TypedTLA.Expr)) (a : Action),
    enabledOf (letsA ls a) = letsE ls (enabledOf a)
  | [], _ => rfl
  | (x, e) :: ls, a => by simp [letsA, enabledOf, letsE, enabledOf_letsA ls a]

/-- The local `l` read where it holds `w`. -/
theorem outs_yield_local {l : LocalId} {ty' : TyId} {fuel : Nat} {env : Env} {w : IVal}
    (hw : env[l]? = some w) :
    outs (stepD (semAt 1 C.c fuel) env (.yield (.mk (.local_ l) ty'))) = [some (.ok () w)] := by
  have : evalF 1 C.c fuel env (.mk (.local_ l) ty') = .ok w := by
    rw [evalF_ty, evalF]; simp [hw, pure, Except.pure]
  simp only [stepD, semAt, this, outs_lift_ok, outs_set]

/-- `bind l a args s` with `s` yielding `l`: the callee `act`'s body inlined, on a frame of its
own with the parameters `xs`, continued by the caller's rest `ar`. -/
theorem enS_bind {l : LocalId} {a : SpockIR.ActionId} {act : SpockIR.Action}
    {args : List SpockIR.Expr} {targs : List TypedTLA.Expr} {ty' ly : TyId} {y : Var}
    {xs : List Var} {ar body : Action}
    (hact : C.c.prog.actions[a]? = some act) (hs : Sims C N sc args targs)
    (hl : l < N) (hf : freshFor sc l y = true) (hy : y ∉ U)
    (hxl : xs.length = args.length) (hn : xs.Nodup) (hu : ∀ x ∈ xs, unused sc x = true)
    (hxU : ∀ x ∈ xs, x ∉ U ++ sc.map (·.2.1))
    (har : EnS C N ((l, y, ly) :: sc) U κ ty (.yield (.mk (.local_ l) ty')) ar)
    (hbody : EnS C act.locals.length (paramScope 0 xs (args.map tyOf)) (U ++ sc.map (·.2.1))
      (.bind y ar) ly act.body body) :
    EnS C N sc U κ ty (.bind l a args (.yield (.mk (.local_ l) ty')))
      (letsA (xs.zip targs) body) := by
  intro Φ n fuel δ ρ env b hst hK hR hΦ h
  have hp : stepD (semAt n C.c fuel) env (.bind l a args (.yield (.mk (.local_ l) ty'))) =
      Prog.lift (evalsF n C.c fuel env args) fun vals =>
        Prog.lift (collect (outsF n C.c fuel a vals)) fun succs =>
          Prog.oneOf succs fun w =>
            stepD (semAt n C.c fuel) (env.put l w) (.yield (.mk (.local_ l) ty')) := by
    simp only [stepD, semAt]
  rw [hp] at h
  cases hvals : evalsF n C.c fuel env args with
  | error err => rw [hvals, outs_lift_err] at h; exact (firstOk_err.1 h).elim
  | ok vals =>
  rw [hvals, outs_lift_ok] at h
  cases hsuccs : collect (outsF n C.c fuel a vals) with
  | error err => rw [hsuccs, outs_lift_err] at h; exact (firstOk_err.1 h).elim
  | ok succs =>
  rw [hsuccs, outs_lift_ok, outs_oneOf] at h
  cases n with
  | zero => simp [outsF, collect, Pipeline.IR.throw_ok] at hsuccs
  | succ n =>
  -- The caller's rest yields each successor: `enabled` is whether there is one.
  have hb : b = !succs.isEmpty := by
    cases succs with
    | nil => simp only [List.flatMap_nil] at h; exact firstOk_nil_iff.1 h
    | cons w ws =>
      have hw : (env.put l w)[l]? = some w := by
        simp [Env.put, Array.set!, hR.size, hl]
      have e1 : outs (stepD (semAt (n + 1) C.c fuel) (env.put l w)
          (.yield (.mk (.local_ l) ty'))) = [some (.ok () w)] := by
        have : evalF (n + 1) C.c fuel (env.put l w) (.mk (.local_ l) ty') = .ok w := by
          rw [evalF_ty, evalF]; simp [hw, pure, Except.pure]
        simp only [stepD, semAt, this, outs_lift_ok, outs_set]
      rw [List.flatMap_cons, e1] at h
      simpa using (firstOk_ok.1 h)
  subst hb
  rw [SpockIR.outsF_succ] at hsuccs
  obtain ⟨-, hcne, -⟩ := SpockIR.collect_outs_ok (SpockIR.img_actionD _ _ _ _) hsuccs
  -- The callee's program is its body on the frame of the arguments.
  have hcall : actionD (semAt n C.c fuel) C.c a vals =
      stepD (semAt n C.c fuel) (Env.ofArgs vals act.locals.length) act.body ∧
      vals.length = act.params ∧ act.params ≤ act.locals.length := by
    have hc := hcne
    unfold actionD at hc ⊢
    rw [hact] at hc ⊢
    simp only at hc ⊢
    split at hc
    · exact absurd (Act.run_fail.2 rfl) (hc _ default)
    · next hcond =>
      simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or,
        Decidable.not_not, Nat.not_lt] at hcond
      rw [if_neg (by simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]; omega)]
      exact ⟨rfl, hcond.1, hcond.2⟩
  obtain ⟨hcall, hlen, hle⟩ := hcall
  rw [hcall] at hsuccs
  have hfirst := firstOk_of_collect hsuccs
  -- The TT side: the arguments bound, then the body.
  obtain ⟨m₀, hv'⟩ := inv_evalsF hvals
  obtain ⟨heq, hvt⟩ := eval_lets (δ := δ) rfl (enabledOf body) hs hxl hu hR hv'
  have hvl : vals.length = args.length := by
    have := hvt.length; rw [List.length_map] at this; omega
  have hRc := rel_params (C := C) (ρ := ρ) hn (by omega) (by omega) hvt (n := act.locals.length)
  rw [enabledOf_letsA, heq]
  -- The callee's continuation: the caller's rest, under the caller's scope.
  let Φ' : ValEnv → Prop := fun ρ' => Φ ρ' ∧ Rel C N sc ρ' env
  have hst' : Stable Φ' (U ++ sc.map (·.2.1)) := by
    intro ρ' z v hz ⟨h1, h2⟩
    refine ⟨hst ρ' z v (fun h => hz (List.mem_append_left _ h)) h1, h2.extend ?_ v⟩
    refine List.all_eq_true.2 fun ⟨l', z', t'⟩ hm => ?_
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    exact hz (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))
  have hK' : KEn C Φ' (.bind y ar) ly := by
    intro fuel' δ' ρ' t w ⟨h1, h2⟩ ht hw
    simp only [Kont.ap, enabledOf, evalM, ht]
    have hR' := h2.put hl hf hw
    obtain ⟨w', hw', -, -⟩ := hR'.get l y ly (by simp)
    exact har Φ 1 fuel' δ' _ _ true hst hK hR' (hst ρ' y _ hy h1)
      (by rw [outs_yield_local hw']; rfl)
  have hΦ' : Φ' (extendAll ρ xs (bkL C.c.prog vals)) := hst'.extendAll hxU ⟨hΦ, hR⟩
  exact hbody Φ' n fuel δ _ _ _ hst' hK' hRc hΦ' hfirst

/-! ### The lift for `enabled` is sound -/

theorem enSs_of_mapM {g : Step → Option Action}
    (hg : ∀ b a, g b = some a → EnS C N sc U κ ty b a) :
    ∀ {bs : List Step} {as : List Action}, bs.mapM g = some as → EnSs C N sc U κ ty bs as
  | [], as, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; trivial
  | b :: bs, as, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    exact ⟨hg b a ha, enSs_of_mapM hg has⟩

theorem tailOf_eq {l : LocalId} {s : Step} (h : tailOf l s = true) :
    ∃ ty', s = .yield (.mk (.local_ l) ty') := by
  unfold tailOf at h
  split at h
  · next l' ty' => simp only [beq_iff_eq] at h; subst h; exact ⟨ty', rfl⟩
  · cases h

/-- **The restricted lift of steps reads `enabled` as the IR does.** -/
theorem liftSW_en_sound {lp : Nat → Nat → Scope → SpockIR.Expr → Option TypedTLA.Expr}
    (hlp : ∀ {k N sc e t}, lp k N sc e = some t → Sim C N sc e t) :
    ∀ (f k : Nat) (ls : List SpockIR.Local) (sc : Scope) (U : List Var)
    (κ : Kont) (ty : TyId) (st : Step) (a : Action),
    liftSW C lp true f k ls sc U κ ty st = some a → EnS C ls.length sc U κ ty st a
  | 0, _, _, _, _, _, _, _, _, h => by simp [liftSW] at h
  | f + 1, k, ls, sc, U, κ, ty, st, a, h => by
    have ih : ∀ {k ls sc U κ ty st a}, liftSW C lp true f k ls sc U κ ty st = some a →
        EnS C ls.length sc U κ ty st a :=
      fun h => liftSW_en_sound hlp f _ _ _ _ _ _ _ _ h
    have hr : ∀ {e t}, lp k ls.length sc e = some t → Sim C ls.length sc e t := hlp
    cases st with
    | yield e =>
      simp only [liftSW] at h; peel h
      obtain ⟨t, ht, h⟩ := h
      split at h
      · next he => cases h; exact enS_yield (hr ht) he
      · cases h
    | stop => simp only [liftSW, Option.some.injEq] at h; subst h; exact enS_stop
    | let_ l v s =>
      simp only [liftSW] at h; peel h
      obtain ⟨tv, htv, a', ha', h⟩ := h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        exact enS_let hc.1.1 hc.1.2 (not_mem_of_contains hc.2) (hr htv) (ih ha')
      · cases h
    | oneOf l d s =>
      cases hmd : mapsDom d with
      | some q => simp [liftSW, hmd] at h
      | none =>
        simp only [liftSW, hmd] at h; peel h
        obtain ⟨⟨el, td⟩, hd, a', ha', h⟩ := h
        split at h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
          exact enS_oneOf hc.1.1 hc.1.2 (not_mem_of_contains hc.2)
            (liftDom_sound (fun _ _ h => hr h) hd) (ih ha')
        · cases h
    | any bs =>
      simp only [liftSW] at h; peel h
      obtain ⟨as, has, h⟩ := h; cases h
      exact enS_any (enSs_of_mapM (fun _ _ h => ih h) has)
    | ite cnd t e =>
      cases e with
      | stop =>
        simp only [liftSW] at h; peel h
        obtain ⟨tc, htc, aT, haT, h⟩ := h; cases h
        exact enS_req (hr htc) (ih haT)
      | _ =>
        simp only [liftSW] at h; peel h
        obtain ⟨tc, htc, aT, haT, ae, hae, h⟩ := h; cases h
        exact enS_ite (hr htc) (ih haT) (ih hae)
    | bind l b args s =>
      simp only [liftSW] at h
      split at h
      · cases h
      next htl =>
      simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at htl
      obtain ⟨ty', rfl⟩ := tailOf_eq (by simpa using htl)
      peel h
      obtain ⟨act, hact, lc, hlc, targs, htargs, ar, har, body, hbody, h⟩ := h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true]
          at hc
        obtain ⟨⟨⟨⟨⟨hl, hf⟩, hy⟩, hn⟩, hu⟩, hxU⟩ := hc
        exact enS_bind hact (sims_of_mapM (fun _ _ h => hr h) htargs) hl hf
          (not_mem_of_contains hy) (by simp [paramVars]) hn hu
          (fun x hx => not_mem_of_contains (by simpa using hxU x hx)) (ih har) (ih hbody)
      · cases h
    | match_ scrut arms => simp [liftSW] at h
    | random _ _ _ => simp [liftSW] at h

/-! ### Tail calls as `elab` writes them -/

/-- The continuation `c` only yields `y`, through aliases: the rest of a tail call. -/
def tailRet (y : Var) : Action → Bool
  | .ret (.var z) => z == y
  | .letAct z (.var y') c => y' == y && tailRet z c
  | _ => false

/-- The lift with each tail call's rest dropped: a callee's yield `letAct y t rest`, where `rest`
only yields `y`, is the yield `ret t`, as `elab` inlines a tail call. -/
def dropTail : Action → Action
  | .letAct y t c => if tailRet y c then .ret t else .letAct y t (dropTail c)
  | .req c a => .req c (dropTail a)
  | .any as => .any (as.map dropTail)
  | .oneOf x d a => .oneOf x d (dropTail a)
  | a => a

theorem tailRet_true {fuel : Nat} {δ : GEnv C fuel} : ∀ {y : Var} {c : Action} {ρ : ValEnv} {v : Val},
    tailRet y c = true → ρ y = some v → evalM cfgE δ ρ (enabledOf c) = .ok (.bool true)
  | y, .ret (.var z), ρ, v, h, hy => by
    simp only [tailRet, beq_iff_eq] at h; subst h
    simp [enabledOf, evalM, hy]
  | y, .letAct z (.var y') c, ρ, v, h, hy => by
    simp only [tailRet, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [enabledOf, evalM, hy]
    exact tailRet_true (v := v) h (by simp [ValEnv.extend])

mutual
theorem dropTail_eval {fuel : Nat} (δ : GEnv C fuel) : ∀ (a : Action) (ρ : ValEnv),
    evalM cfgE δ ρ (enabledOf (dropTail a)) = evalM cfgE δ ρ (enabledOf a)
  | .ret _, _ => by simp only [dropTail]
  | .letAct y t c, ρ => by
    simp only [dropTail]
    split
    · next hc =>
      simp only [enabledOf, evalM]
      cases ht : evalM cfgE δ ρ t with
      | ok v => simp [tailRet_true hc (by simp [ValEnv.extend] : (ρ.extend y v) y = some v)]
      | err => rfl
    · simp only [enabledOf, evalM]
      cases evalM cfgE δ ρ t with
      | ok v => exact dropTail_eval δ c _
      | err => rfl
  | .req c a, ρ => by simp only [dropTail, enabledOf, evalM, dropTail_eval δ a ρ]
  | .any as, ρ => by simp only [dropTail, enabledOf]; exact dropTail_evalAny δ as ρ
  | .oneOf x d a, ρ => by
    simp only [dropTail, enabledOf, evalM]
    cases evalM cfgE δ ρ d with
    | ok r =>
      cases r <;> try rfl
      simp only [dropTail_eval δ a]
    | err => rfl
theorem dropTail_evalAny {fuel : Nat} (δ : GEnv C fuel) : ∀ (as : List Action) (ρ : ValEnv),
    evalM cfgE δ ρ (enabledAny (as.map dropTail)) = evalM cfgE δ ρ (enabledAny as)
  | [], _ => rfl
  | [a], ρ => by simp only [List.map_cons, List.map_nil, enabledAny]; exact dropTail_eval δ a ρ
  | a :: b :: as, ρ => by
    simp only [List.map_cons, enabledAny, evalM]
    rw [dropTail_eval δ a ρ]
    have := dropTail_evalAny δ (b :: as) ρ
    simp only [List.map_cons] at this
    rw [this]
end

/-! ### `enabled` -/

theorem inv_enabled {n : Nat} {c : Ctx} {fuel : Nat} {env : Env} {a : SpockIR.ActionId}
    {args : List SpockIR.Expr} {w : IVal}
    (h : evalF n c fuel env (Pipeline.IR.mk (.enabled a args)) = .ok w) :
    ∃ m vals b, evalsF m c fuel env args = .ok vals ∧ firstOk (outsF m c fuel a vals) = .ok b ∧
      w = .bool b := by
  cases n with
  | zero => exact (Pipeline.IR.evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    simp only [bind_ok, pure_ok] at h
    obtain ⟨vals, hv, b, hb, rfl⟩ := h
    exact ⟨n, vals, b, hv, hb, rfl⟩

/-- `enabled(a(args))`: the callee's body lifted for `enabled` on a frame of its own, its
arguments bound around it, its tail calls' rests dropped. -/
theorem sim_enabled {a : SpockIR.ActionId} {act : SpockIR.Action} {args : List SpockIR.Expr}
    {targs : List TypedTLA.Expr} {xs : List Var} {body : Action} {sty ty : TyId}
    (hact : C.c.prog.actions[a]? = some act) (hs : Sims C N sc args targs)
    (hxl : xs.length = args.length) (hn : xs.Nodup) (hu : ∀ x ∈ xs, unused sc x = true)
    (hbody : EnS C act.locals.length (paramScope 0 xs (args.map tyOf)) [] .ret sty act.body body)
    (ht : IsBool C ty) :
    Sim C N sc (.mk (.enabled a args) ty) (enabledOf (dropTail (letsA (xs.zip targs) body))) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, vals, b, hvals, hb, rfl⟩ := inv_enabled h
  refine ⟨?_, ht⟩
  cases m with
  | zero => simp [outsF, firstOk_err] at hb
  | succ m =>
  rw [SpockIR.outsF_succ] at hb
  -- The callee's program is its body on the frame of the arguments.
  have hcall : actionD (semAt m C.c fuel) C.c a vals =
      stepD (semAt m C.c fuel) (Env.ofArgs vals act.locals.length) act.body ∧
      vals.length = act.params ∧ act.params ≤ act.locals.length := by
    unfold actionD at hb ⊢
    rw [hact] at hb ⊢
    simp only at hb ⊢
    split at hb
    · exact (firstOk_err.1 hb).elim
    · next hcond =>
      simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or,
        Decidable.not_not, Nat.not_lt] at hcond
      rw [if_neg (by simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]; omega)]
      exact ⟨rfl, hcond.1, hcond.2⟩
  obtain ⟨hcall, hlen, hle⟩ := hcall
  rw [hcall] at hb
  obtain ⟨m₀, hv'⟩ := inv_evalsF hvals
  obtain ⟨heq, hvt⟩ := eval_lets (δ := δ) rfl (enabledOf body) hs hxl hu hR hv'
  have hvl : vals.length = args.length := by
    have := hvt.length; rw [List.length_map] at this; omega
  have hRc := rel_params (C := C) (ρ := ρ) hn (by omega) (by omega) hvt (n := act.locals.length)
  rw [dropTail_eval, enabledOf_letsA]
  rw [show evalM Pipeline.Surface.elabCfg δ ρ (letsE (xs.zip targs) (enabledOf body)) = _ from heq]
  simpa [bk] using hbody (fun _ => True) m fuel δ _ _ b (fun _ _ _ _ _ => trivial) kEn_ret hRc
    trivial hb

end Pipeline.Lowering
