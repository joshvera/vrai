import Pipeline.Lowering.SimS
import Pipeline.Lowering.Types

/-!
# Match steps (F0020)

A `match` step on a variant value takes the first arm whose pattern matches the value
(`SpockIR.armsD`). `elabModel` writes it as one branch per constructor `i`, guarded by
`isCtor`, which binds the payload (`payloadAt`) and the fields its arm names (`fld`) and goes on
with the arm (`matchBranch`). The lift writes the same where every pattern decides by the
constructor alone: a wildcard, or a constructor whose arguments are variables and wildcards
(`ctorPat`). `simS_match` is the soundness of that reading.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var ValEnv evalM evalActionM evalActionsM Action)
open SpockIR (Env LocalId TyId Step stepD semAt Prog Pattern)
open Pipeline.IR (NoErr noErr_lift)
open Pipeline.Surface (tupV payloadV injectV)

/-! ### The arm of a constructor -/

/-- The fields the argument patterns `ps`, from field `k` on, bind, when each is a variable or
a wildcard. -/
def patFields : List Pattern → Nat → Option (List (Nat × LocalId))
  | [], _ => some []
  | .wild :: ps, k => patFields ps (k + 1)
  | .bind l :: ps, k => (patFields ps (k + 1)).map ((k, l) :: ·)
  | _ :: _, _ => none

/-- How the pattern `p` reads constructor `i` of `m` fields: `none` if it never matches it,
`some (some bs)` if it always does, binding the fields `bs`, and `some none` if the lift does
not read the pattern. -/
def ctorPat (i m : Nat) : Pattern → Option (Option (List (Nat × LocalId)))
  | .wild => some (some [])
  | .ctor _ j args =>
    if j = i then some (if args.length = m then patFields args 0 else none) else none
  | _ => some none

/-- The arm constructor `i` of `m` fields takes, and the fields it binds. -/
def armFor (i m : Nat) (arms : List (Pattern × Step)) :
    Option (Option (List (Nat × LocalId)) × Step) :=
  arms.findSome? fun (p, b) => (ctorPat i m p).map (·, b)

/-- The environment `env` with the fields `bs` of `fs` bound, in order. -/
def putFields (fs : List IVal) (env : Env) : List (Nat × LocalId) → Env
  | [] => env
  | (j, l) :: bs => putFields fs (env.put l (fs.getD j (.bool false))) bs

theorem matchAll_patFields : ∀ (ps : List Pattern) (k : Nat) (pre fs : List IVal) (env : Env)
    (bs : List (Nat × LocalId)), pre.length = k → ps.length = fs.length →
    patFields ps k = some bs → SpockIR.matchAll ps fs env = some (putFields (pre ++ fs) env bs)
  | [], _, pre, fs, env, bs, _, hl, h => by
    cases fs with
    | nil =>
      simp only [patFields, Option.some.injEq] at h; subst h
      simp [SpockIR.matchAll, putFields]
    | cons => simp at hl
  | p :: ps, k, pre, fs, env, bs, hk, hl, h => by
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      cases p with
      | wild =>
        simp only [patFields] at h
        have := matchAll_patFields ps (k + 1) (pre ++ [f]) fs env bs (by simp [hk]) hl h
        simp only [List.append_assoc, List.singleton_append] at this
        simp [SpockIR.matchAll, SpockIR.matchPat, this]
      | bind l =>
        simp only [patFields, Option.map_eq_some_iff] at h
        obtain ⟨bs', h, rfl⟩ := h
        have := matchAll_patFields ps (k + 1) (pre ++ [f]) fs (env.put l f) bs' (by simp [hk]) hl h
        simp only [List.append_assoc, List.singleton_append] at this
        have hget : (pre ++ f :: fs)[k]? = some f := by subst hk; simp
        simp [SpockIR.matchAll, SpockIR.matchPat, this, putFields, List.getD_eq_getElem?_getD, hget]
      | _ => simp [patFields] at h

theorem matchPat_none {i m : Nat} {p : Pattern} (h : ctorPat i m p = none)
    (d : SpockIR.TypeId) (fs : List IVal) (env : Env) :
    SpockIR.matchPat p (.ctor d i fs) env = none := by
  cases p with
  | ctor t j args =>
    simp only [ctorPat] at h
    split at h
    · cases h
    · next hj => simp [SpockIR.matchPat, hj]
  | _ => simp [ctorPat] at h

theorem matchPat_some {i m : Nat} {p : Pattern} {bs : List (Nat × LocalId)}
    (h : ctorPat i m p = some (some bs)) {d : SpockIR.TypeId} {fs : List IVal} {env : Env}
    (hm : fs.length = m) : SpockIR.matchPat p (.ctor d i fs) env = some (putFields fs env bs) := by
  cases p with
  | wild =>
    simp only [ctorPat, Option.some.injEq] at h; subst h
    simp [SpockIR.matchPat, putFields]
  | ctor t j args =>
    simp only [ctorPat] at h
    split at h
    · next hj =>
      subst hj
      simp only [Option.some.injEq] at h
      split at h
      · next hl =>
        have := matchAll_patFields args 0 [] fs env bs rfl (by omega) h
        simp [SpockIR.matchPat, hl, hm, this]
      · cases h
    · cases h
  | _ => simp [ctorPat] at h

/-- At constructor `i`, the match runs the arm `armFor` names, with its fields bound. -/
theorem armsD_ctor {S : SpockIR.Sem} {env : Env} {d : SpockIR.TypeId} {i m : Nat}
    {fs : List IVal} {bs : List (Nat × LocalId)} {b : Step} (hm : fs.length = m) :
    ∀ {arms : List (Pattern × Step)}, armFor i m arms = some (some bs, b) →
      SpockIR.armsD S env (.ctor d i fs) arms = stepD S (putFields fs env bs) b
  | [], h => by simp [armFor] at h
  | (p, b0) :: arms, h => by
    simp only [armFor, List.findSome?_cons] at h
    cases hp : ctorPat i m p with
    | none =>
      simp only [hp, Option.map_none] at h
      simp only [SpockIR.armsD, matchPat_none hp]
      exact armsD_ctor hm h
    | some r =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [SpockIR.armsD, matchPat_some hp hm]

/-- The variant `ty` names, and its constructors. -/
def variantOf (C : Cx) (ty : TyId) : Option (SpockIR.TypeId × List SpockIR.Ctor) :=
  match C.c.prog.tys[ty]? with
  | some (.defn d) => match kindOf C.c.prog d with
    | some (.variant cs) => some (d, cs)
    | _ => none
  | _ => none

theorem variantOf_some {C : Cx} {ty : TyId} {d : SpockIR.TypeId} {cs : List SpockIR.Ctor}
    (h : variantOf C ty = some (d, cs)) :
    C.c.prog.tys[ty]? = some (.defn d) ∧ kindOf C.c.prog d = some (.variant cs) := by
  unfold variantOf at h
  split at h
  · next d' hd =>
    split at h
    · next cs' hk => cases h; exact ⟨hd, hk⟩
    · cases h
  · cases h

/-! ### `elabModel`'s branch of a constructor -/

/-- `let x = fld j m pv` for each bound field `(j, x)`, around `b`. -/
def letFields (m : Nat) (pv : Var) : List (Nat × Var) → Action → Action
  | [], b => b
  | (j, x) :: xs, b => .letAct x (Pipeline.fld j m (.var pv)) (letFields m pv xs b)

/-- The branch of constructor `i` of `n`, of `m` fields, the scrutinee in `sv`: its guard, its
payload in `pv` and its fields `xs`, then `b`. -/
def matchBranch (tmp sv pv : Var) (n i m : Nat) (xs : List (Nat × Var)) (b : Action) : Action :=
  .req (Pipeline.Surface.isCtor tmp n i (.var sv))
    (if xs.isEmpty then letFields m pv xs b
     else .letAct pv (Pipeline.Surface.payloadAt tmp pv n i (.var sv)) (letFields m pv xs b))

/-- The scope of an arm that binds the fields `bs` of types `ftys`. -/
def bindScope (k : Nat) (ftys : List TyId) : Scope → List (Nat × LocalId) → Scope
  | sc, [] => sc
  | sc, (j, l) :: bs => bindScope k ftys ((l, localVar k l, ftys.getD j 0) :: sc) bs

/-- Each bound field is a field, and its variable is fresh, outside `U` and not `pv`. -/
def bindsOk (N k : Nat) (pv : Var) (U : List Var) (ftys : List TyId) :
    Scope → List (Nat × LocalId) → Bool
  | _, [] => true
  | sc, (j, l) :: bs => decide (l < N) && decide (j < ftys.length) &&
      freshFor sc l (localVar k l) && !U.contains (localVar k l) && localVar k l != pv &&
      bindsOk N k pv U ftys ((l, localVar k l, ftys.getD j 0) :: sc) bs

/-- The variables of the fields `bs`. -/
def fieldVars (k : Nat) (bs : List (Nat × LocalId)) : List (Nat × Var) :=
  bs.map fun (j, l) => (j, localVar k l)

variable {C : Cx} {N : Nat} {U : List Var} {κ : Kont} {ty fty : TyId}

theorem agree_fields {Φ : ValEnv → Prop} {KE : IVal → Prop} {K : IVal → IVal → Prop}
    {n fuel k m : Nat} {ftys : List TyId} {fs : List IVal} {pv : Var} {body : Step} {b : Action}
    (hst : Stable Φ U) (hK : KSpec C Φ KE K κ ty fty) (hm : fs.length = m)
    (hfs : VTL C.c.prog ftys fs) :
    ∀ (bs : List (Nat × LocalId)) (sc : Scope) (ρ : ValEnv) (env : Env),
      bindsOk N k pv U ftys sc bs = true → Rel C N sc ρ env → Φ ρ →
      ρ pv = some (tupV (bkL C.c.prog fs)) →
      SimS C N (bindScope k ftys sc bs) U κ ty fty body b →
      NoErr (stepD (semAt n C.c fuel) (putFields fs env bs) body) default →
      (∀ w, Yields (stepD (semAt n C.c fuel) (putFields fs env bs) body) w → KE w) →
      AgreeV C (fun u => ∃ w, Yields (stepD (semAt n C.c fuel) (putFields fs env bs) body) w ∧
        K w u) (evalActionM cfgE ρ (letFields m pv (fieldVars k bs) b)) fty
  | [], sc, ρ, env, _, hR, hΦ, _, hb, hne, hke => hb Φ KE K n fuel ρ env hst hR hΦ hK hne hke
  | (j, l) :: bs, sc, ρ, env, hok, hR, hΦ, hpv, hb, hne, hke => by
    simp only [bindsOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨⟨⟨⟨hl, hj⟩, hf⟩, hU⟩, hpx⟩, hrest⟩ := hok
    have hlen := VTL.length hfs
    have hjf : j < fs.length := hlen ▸ hj
    have hget : fs[j]? = some (fs.getD j (.bool false)) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf]
    have hvt : VT C.c.prog (ftys.getD j 0) (fs.getD j (.bool false)) :=
      VTL.get hfs (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]) hget
    have he : evalM cfgE .empty ρ (Pipeline.fld j m (.var pv)) =
        .ok (bk C.c.prog (fs.getD j (.bool false))) :=
      eval_fld (vs := bkL C.c.prog fs) j (by simp [evalM, hpv]) (by simp [bkL_eq_map, hm])
        (by rw [bkL_eq_map, List.getElem?_map, hget]; rfl)
    simp only [fieldVars, List.map_cons, letFields, evalActionM, he]
    exact agree_fields hst hK hm hfs bs _ _ _ hrest (hR.put hl hf hvt)
      (hst ρ _ _ (not_mem_of_contains hU) hΦ) (by simp [ValEnv.extend, Ne.symm hpx, hpv]) hb
      hne hke

theorem evalActionsM_none {ρ : ValEnv} : ∀ {as : List Action},
    (∀ (j : Nat) (b : Action), as[j]? = some b → evalActionM cfgE ρ b = ([], false)) →
      evalActionsM cfgE ρ as = ([], false)
  | [], _ => rfl
  | b :: as, hz => by
    have h0 := hz 0 b rfl
    have := evalActionsM_none (as := as) fun j c hc => hz (j + 1) c (by simpa using hc)
    simp [evalActionsM, h0, this]

/-- An `any` whose branches other than `i` have no candidates and no error is its branch `i`. -/
theorem evalActionsM_one {ρ : ValEnv} {i : Nat} {a : Action} :
    ∀ {as : List Action}, as[i]? = some a →
      (∀ (j : Nat) (b : Action), as[j]? = some b → j ≠ i → evalActionM cfgE ρ b = ([], false)) →
      evalActionsM cfgE ρ as = evalActionM cfgE ρ a
  | [], h, _ => by simp at h
  | b :: as, h, hz => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      have := evalActionsM_none (ρ := ρ) (as := as) fun j c hc =>
        hz (j + 1) c (by simpa using hc) (by omega)
      simp [evalActionsM, this]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have h0 := hz 0 b rfl (by omega)
      have := evalActionsM_one (as := as) h fun j c hc hj => hz (j + 1) c (by simpa using hc)
        (by omega)
      simp [evalActionsM, h0, this]

/-- **A match step**, as `elabModel` writes it: the scrutinee in `sv`, then one branch per
constructor (`matchBranch`), each its arm's lift. -/
theorem simS_match {sc : Scope} {k : Nat} {scrut : SpockIR.Expr} {arms : List (Pattern × Step)}
    {ts : TypedTLA.Expr} {d : SpockIR.TypeId} {cs : List SpockIR.Ctor} {sv pv tmp : Var}
    {brs : List Action} (hs : Sim C N sc scrut ts)
    (ht : C.c.prog.tys[tyOf scrut]? = some (.defn d))
    (hk : kindOf C.c.prog d = some (.variant cs))
    (hsv : unused sc sv = true) (hsvU : sv ∉ U) (hpv : unused sc pv = true) (hpvU : pv ∉ U)
    (hbr : ∀ i c, cs[i]? = some c → ∃ bs body b,
      armFor i c.fields.length arms = some (some bs, body) ∧
      bindsOk N k pv U (c.fields.map (·.ty)) sc bs = true ∧
      SimS C N (bindScope k (c.fields.map (·.ty)) sc bs) U κ ty fty body b ∧
      brs[i]? = some (matchBranch tmp sv pv cs.length i c.fields.length (fieldVars k bs) b))
    (hlen : brs.length = cs.length) :
    SimS C N sc U κ ty fty (.match_ scrut arms) (.letAct sv ts (.any brs)) := by
  intro Φ KE K n fuel ρ env hst hR hΦ hK hne hke
  have hp : stepD (semAt n C.c fuel) env (.match_ scrut arms) =
      Prog.lift (SpockIR.evalF n C.c fuel env scrut) fun v =>
        SpockIR.armsD (semAt n C.c fuel) env v arms := by
    simp only [stepD, semAt]
  rw [hp] at hne hke ⊢
  obtain ⟨v, hv, hne⟩ := noErr_lift hne
  obtain ⟨e1, v1⟩ := hs n fuel .empty ρ env v hR hv
  rw [hv, lift_ok] at hke ⊢
  obtain ⟨i, c, fs, rfl, hci, hfs⟩ := VT.ctor_inv ht hk v1
  obtain ⟨bs, body, b, harm, hok, hb, hbri⟩ := hbr i c hci
  have hm : fs.length = c.fields.length := by simpa using (VTL.length hfs).symm
  rw [armsD_ctor hm harm] at hne hke ⊢
  have hi : i < cs.length := (List.getElem?_eq_some_iff.1 hci).1
  have hR1 := hR.extend hsv (bk C.c.prog (.ctor d i fs))
  have hΦ1 := hst ρ sv (bk C.c.prog (.ctor d i fs)) hsvU hΦ
  have hs1 : evalM cfgE .empty (ρ.extend sv (bk C.c.prog (.ctor d i fs))) (.var sv) =
      .ok (injectV i cs.length (payloadV (bkL C.c.prog fs))) := by
    simp [evalM, ValEnv.extend, bk, nCtors, hk]
  have hguard : ∀ j, evalM cfgE .empty (ρ.extend sv (bk C.c.prog (.ctor d i fs)))
      (Pipeline.Surface.isCtor tmp cs.length j (.var sv)) = .ok (.bool (decide (i = j))) :=
    fun j => by
      unfold Pipeline.Surface.isCtor
      exact eval_matchChain (r := .bool (decide (i = j))) (x := "_") (b := .boolLit (decide (i = j))) ((List.range cs.length).map fun k =>
          ("_", TypedTLA.Expr.boolLit (decide (k = j)))) i
        (by rw [List.length_map, List.length_range]; exact hs1)
        (by rw [List.getElem?_map, List.getElem?_range hi]; rfl) fun _ _ => by simp [evalM]
  have hlet : evalActionM cfgE ρ (.letAct sv ts (.any brs)) =
      evalActionsM cfgE (ρ.extend sv (bk C.c.prog (.ctor d i fs))) brs := by
    simp [evalActionM, e1]
  rw [hlet, evalActionsM_one hbri fun j a ha hj => by
    have hjl : j < cs.length := hlen ▸ (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨_, _, _, _, _, _, hbj⟩ := hbr j cs[j] (List.getElem?_eq_getElem hjl)
    rw [hbj, Option.some.injEq] at ha
    subst ha
    simp [matchBranch, evalActionM, hguard j, Ne.symm hj]]
  simp only [matchBranch, evalActionM, hguard i, decide_true]
  cases bs with
  | nil =>
    simpa [fieldVars, letFields, bindScope, putFields] using
      hb Φ KE K n fuel _ env hst hR1 hΦ1 hK hne hke
  | cons jl bs' =>
    obtain ⟨j, l⟩ := jl
    have hj : j < fs.length := by
      simp only [bindsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      simpa [hm] using hok.1.1.1.1.2
    have hne0 : bkL C.c.prog fs ≠ [] := by
      cases fs with
      | nil => simp at hj
      | cons => simp [bkL]
    have hpay : evalM cfgE .empty (ρ.extend sv (bk C.c.prog (.ctor d i fs)))
        (Pipeline.Surface.payloadAt tmp pv cs.length i (.var sv)) =
        .ok (tupV (bkL C.c.prog fs)) := by
      unfold Pipeline.Surface.payloadAt
      refine eval_matchChain (r := tupV (bkL C.c.prog fs)) (x := pv) (b := .var pv) ((List.range cs.length).map fun k =>
          if k = i then (pv, TypedTLA.Expr.var pv) else ("_", TypedTLA.Expr.boolLit false)) i
        (by rw [List.length_map, List.length_range]; exact hs1) (by simp [hi]) fun ρ' h => ?_
      cases hfs' : bkL C.c.prog fs with
      | nil => exact absurd hfs' hne0
      | cons => simp [evalM, h, payloadV, hfs']
    simp only [fieldVars, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      evalActionM, hpay]
    exact agree_fields hst hK hm hfs ((j, l) :: bs') sc _ env hok (hR1.extend hpv _)
      (hst _ pv _ hpvU hΦ1) (by simp [ValEnv.extend]) hb hne hke

end Pipeline.Lowering
