import Pipeline.Lowering.Types

/-!
# Patterns of a match (F0020)

The reading of a `match` arm whose pattern decides by the constructor alone: a wildcard, or a
constructor whose arguments are variables and wildcards (`ctorPat`). Match steps
(`SimMatch`) and match expressions (`sim_matchE`, `elabModel`'s `matchChain`) share it.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var ValEnv evalM FnEnv)
open SpockIR (Env LocalId TyId Pattern evalF)
open Pipeline.Surface (tupV payloadV injectV)
open Pipeline.IR (evalF_zero bind_ok pure_ok undef_ok)

/-- The variable of a local, parameter or temporary at inline depth `k`. -/
def nm (k : Nat) (s : String) : Var := s!"{k}.{s}"

def localVar (k : Nat) (l : LocalId) : Var := nm k s!"l{l}"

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
def armFor {β : Type} (i m : Nat) (arms : List (Pattern × β)) :
    Option (Option (List (Nat × LocalId)) × β) :=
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

/-! ### Match expressions -/

/-- At constructor `i`, the first matching arm is the one `armFor` names, with its fields
bound. -/
theorem findArm_ctor {β : Type} {env : Env} {d : SpockIR.TypeId} {i m : Nat}
    {fs : List IVal} {bs : List (Nat × LocalId)} {b : β} (hm : fs.length = m) :
    ∀ {arms : List (Pattern × β)}, armFor i m arms = some (some bs, b) →
      SpockIR.findArm (.ctor d i fs) env arms = some (putFields fs env bs, b)
  | [], h => by simp [armFor] at h
  | (p, b0) :: arms, h => by
    simp only [armFor, List.findSome?_cons] at h
    cases hp : ctorPat i m p with
    | none =>
      simp only [hp, Option.map_none] at h
      simp only [SpockIR.findArm, matchPat_none hp]
      exact findArm_ctor hm h
    | some r =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [SpockIR.findArm, matchPat_some hp hm]

theorem inv_matchE {n : Nat} {c : SpockIR.Ctx} {fuel : Nat} {env : Env} {w : IVal}
    {s : SpockIR.Expr} {arms : List (Pattern × SpockIR.Expr)}
    (h : evalF n c fuel env (Pipeline.IR.mk (.match_ s arms)) = .ok w) :
    ∃ m v env' body, evalF m c fuel env s = .ok v ∧
      SpockIR.findArm v env arms = some (env', body) ∧ evalF m c fuel env' body = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [SpockIR.evalF] at h
    obtain ⟨v, hv, h⟩ := bind_ok.1 h
    cases hf : SpockIR.findArm v env arms with
    | none => rw [hf] at h; exact (undef_ok.1 h).elim
    | some r =>
      obtain ⟨env', body⟩ := r
      rw [hf] at h
      exact ⟨n, v, env', body, hv, hf, h⟩

/-- The arm `i` of `Surface.matchChain` is taken at a value injected at `i`, in an environment
that a property `P` kept by binding `tmp` holds of. -/
theorem eval_matchChainP {cfg : TypedTLA.Cfg} {δ : FnEnv} {tmp : Var} {r : Val}
    {P : ValEnv → Prop} (hP : ∀ ρ v, P ρ → P (ρ.extend tmp v)) :
    ∀ (arms : List (Var × TypedTLA.Expr)) (i : Nat) {s : TypedTLA.Expr} {ρ : ValEnv} {p : Val}
      {x : Var} {b : TypedTLA.Expr}, P ρ →
      evalM cfg δ ρ s = .ok (injectV i arms.length p) → arms[i]? = some (x, b) →
      (∀ ρ', P ρ' → evalM cfg δ (ρ'.extend x p) b = .ok r) →
      evalM cfg δ ρ (Pipeline.Surface.matchChain tmp s arms) = .ok r
  | [], _, _, _, _, _, _, _, _, ha, _ => by simp at ha
  | [(x0, b0)], 0, s, ρ, p, x, b, hρ, hs, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simp only [List.length_singleton, injectV] at hs
    simp only [Pipeline.Surface.matchChain, evalM, hs]
    exact hb ρ hρ
  | [_], _ + 1, _, _, _, _, _, _, _, ha, _ => by simp at ha
  | (x0, b0) :: a1 :: rest, 0, s, ρ, p, x, b, hρ, hs, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simp only [List.length_cons, injectV] at hs
    simp only [Pipeline.Surface.matchChain, evalM, hs]
    exact hb ρ hρ
  | (x0, b0) :: a1 :: rest, j + 1, s, ρ, p, x, b, hρ, hs, ha, hb => by
    simp only [List.getElem?_cons_succ] at ha
    simp only [List.length_cons, injectV] at hs
    simp only [Pipeline.Surface.matchChain, evalM, hs]
    exact eval_matchChainP hP (a1 :: rest) j (hP ρ _ hρ) (by simp [evalM, ValEnv.extend]) ha hb

/-- `let x = fld j m pv` for each bound field `(j, x)`, around `b`. -/
def letFieldsE (m : Nat) (pv : Var) : List (Nat × Var) → TypedTLA.Expr → TypedTLA.Expr
  | [], b => b
  | (j, x) :: xs, b => .letIn x (Pipeline.fld j m (.var pv)) (letFieldsE m pv xs b)

variable {C : Cx} {N : Nat}

/-- The `let`s of the bound fields extend the environment as the IR's pattern does its frame. -/
theorem eval_letFieldsE {δ : FnEnv} {k m : Nat} {ftys : List TyId} {fs : List IVal} {pv : Var}
    {U : List Var} (hm : fs.length = m) (hfs : VTL C.c.prog ftys fs) :
    ∀ (bs : List (Nat × LocalId)) (sc : Scope) (ρ : ValEnv) (env : Env),
      bindsOk N k pv U ftys sc bs = true → Rel C N sc ρ env →
      ρ pv = some (tupV (bkL C.c.prog fs)) →
      ∃ ρ', Rel C N (bindScope k ftys sc bs) ρ' (putFields fs env bs) ∧
        ∀ t, evalM Pipeline.Surface.elabCfg δ ρ (letFieldsE m pv (fieldVars k bs) t) =
          evalM Pipeline.Surface.elabCfg δ ρ' t
  | [], sc, ρ, env, _, hR, _ => ⟨ρ, hR, fun _ => rfl⟩
  | (j, l) :: bs, sc, ρ, env, hok, hR, hpv => by
    simp only [bindsOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨⟨⟨⟨hl, hj⟩, hf⟩, -⟩, hpx⟩, hrest⟩ := hok
    have hlen := VTL.length hfs
    have hjf : j < fs.length := hlen ▸ hj
    have hget : fs[j]? = some (fs.getD j (.bool false)) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf]
    have hvt : VT C.c.prog (ftys.getD j 0) (fs.getD j (.bool false)) :=
      VTL.get hfs (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]) hget
    have he : evalM Pipeline.Surface.elabCfg δ ρ (Pipeline.fld j m (.var pv)) =
        .ok (bk C.c.prog (fs.getD j (.bool false))) :=
      eval_fld (vs := bkL C.c.prog fs) j (by simp [evalM, hpv]) (by simp [bkL_eq_map, hm])
        (by rw [bkL_eq_map, List.getElem?_map, hget]; rfl)
    obtain ⟨ρ', hR', heq⟩ := eval_letFieldsE hm hfs bs _ _ _ hrest (hR.put hl hf hvt)
      (by simp [ValEnv.extend, Ne.symm hpx, hpv])
    exact ⟨ρ', hR', fun t => by simp only [fieldVars, List.map_cons, letFieldsE, evalM, he]; exact heq t⟩

/-- **A match expression**, as `elabModel` writes it (`matchChain`): one arm per constructor,
binding the payload in `pv` (or `_` when the arm binds no field), then its fields. -/
theorem sim_matchE {sc : Scope} {k : Nat} {scrut : SpockIR.Expr}
    {arms : List (Pattern × SpockIR.Expr)} {ts : TypedTLA.Expr} {d : SpockIR.TypeId}
    {cs : List SpockIR.Ctor} {tmp pv : Var} {ty : TyId} {brs : List (Var × TypedTLA.Expr)}
    (hs : Sim C N sc scrut ts) (hv : variantOf C (tyOf scrut) = some (d, cs))
    (htmp : unused sc tmp = true) (hpv : unused sc pv = true) (hw : unused sc "_" = true)
    (hbr : ∀ i c, cs[i]? = some c → ∃ bs body tb,
      armFor i c.fields.length arms = some (some bs, body) ∧
      bindsOk N k pv [] (c.fields.map (·.ty)) sc bs = true ∧
      Sim C N (bindScope k (c.fields.map (·.ty)) sc bs) body tb ∧
      tyEqv C.c.prog tyFuel (tyOf body) ty = true ∧
      brs[i]? = some (if bs.isEmpty then "_" else pv,
        letFieldsE c.fields.length pv (fieldVars k bs) tb))
    (hlen : brs.length = cs.length) :
    Sim C N sc (.mk (.match_ scrut arms) ty) (Pipeline.Surface.matchChain tmp ts brs) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, v, env', body', hv', hf, hb'⟩ := inv_matchE h
  obtain ⟨e1, v1⟩ := hs m fuel δ ρ env v hR hv'
  obtain ⟨vd, vk⟩ := variantOf_some hv
  obtain ⟨i, c, fs, rfl, hci, hfs⟩ := VT.ctor_inv vd vk v1
  obtain ⟨bs, body, tb, harm, hok, hsim, hty, hbri⟩ := hbr i c hci
  have hm : fs.length = c.fields.length := by simpa using (VTL.length hfs).symm
  rw [findArm_ctor hm harm] at hf
  simp only [Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have e1' : evalM Pipeline.Surface.elabCfg δ ρ ts =
      .ok (injectV i brs.length (payloadV (bkL C.c.prog fs))) := by
    rw [e1]; simp [bk, nCtors, vk, hlen]
  have key : ∀ ρ', Rel C N sc ρ' env →
      evalM Pipeline.Surface.elabCfg δ
        (ρ'.extend (if bs.isEmpty then "_" else pv) (payloadV (bkL C.c.prog fs)))
        (letFieldsE c.fields.length pv (fieldVars k bs) tb) = .ok (bk C.c.prog w) ∧
      VT C.c.prog (tyOf body) w := by
    intro ρ' hR'
    cases bs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, fieldVars, List.map_nil, letFieldsE]
      exact hsim m fuel δ _ env w (hR'.extend hw _) hb'
    | cons b bs' =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hne : fs ≠ [] := by
        obtain ⟨j, l⟩ := b
        simp only [bindsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        have := hok.1.1.1.1.2
        simp only [List.length_map] at this
        intro h0; rw [h0] at hm; simp at hm; omega
      have hpay : payloadV (bkL C.c.prog fs) = tupV (bkL C.c.prog fs) := by
        cases fs with
        | nil => exact absurd rfl hne
        | cons f fs => simp [payloadV, bkL]
      rw [hpay]
      obtain ⟨ρ'', hR'', heq⟩ := eval_letFieldsE (δ := δ) hm hfs (b :: bs') sc
        (ρ'.extend pv (tupV (bkL C.c.prog fs))) env hok
        (hR'.extend hpv _) (by simp [ValEnv.extend])
      rw [heq]
      exact hsim m fuel δ ρ'' _ w hR'' hb'
  refine ⟨eval_matchChainP (P := fun ρ' => Rel C N sc ρ' env) (fun ρ' u h => h.extend htmp u)
    brs i hR e1' hbri fun ρ' hR' => (key ρ' hR').1, VT.eqv _ hty (key ρ hR).2⟩

end Pipeline.Lowering
