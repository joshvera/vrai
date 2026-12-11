import Pipeline.Lowering.SimS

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

variable {C : Cx} {N : Nat} {U : List Var} {κ : Kont} {ty fty : TyId}

theorem agree_fields {Φ : ValEnv → Prop} {KE : IVal → Prop} {K : IVal → IVal → Prop}
    {n fuel k m : Nat} {ftys : List TyId} {fs : List IVal} {pv : Var} {body : Step} {b : Action}
    (hG : Good C .empty fuel) (hst : Stable Φ U) (hK : KSpec C Φ KE K κ ty fty)
    (hm : fs.length = m) (hfs : VTL C.c.prog ftys fs) :
    ∀ (bs : List (Nat × LocalId)) (sc : Scope) (ρ : ValEnv) (env : Env),
      bindsOk N k pv U ftys sc bs = true → Rel C N sc ρ env → Φ ρ →
      ρ pv = some (tupV (bkL C.c.prog fs)) →
      SimS C N (bindScope k ftys sc bs) U κ ty fty body b →
      NoErr (stepD (semAt n C.c fuel) (putFields fs env bs) body) default →
      (∀ w, Yields (stepD (semAt n C.c fuel) (putFields fs env bs) body) w → KE w) →
      AgreeV C (fun u => ∃ w, Yields (stepD (semAt n C.c fuel) (putFields fs env bs) body) w ∧
        K w u) (evalActionM cfgE ρ (letFields m pv (fieldVars k bs) b)) fty
  | [], sc, ρ, env, _, hR, hΦ, _, hb, hne, hke => hb Φ KE K n fuel ρ env hG hst hR hΦ hK hne hke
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
    exact agree_fields hG hst hK hm hfs bs _ _ _ hrest (hR.put hl hf hvt)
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
  intro Φ KE K n fuel ρ env hG hst hR hΦ hK hne hke
  have hp : stepD (semAt n C.c fuel) env (.match_ scrut arms) =
      Prog.lift (SpockIR.evalF n C.c fuel env scrut) fun v =>
        SpockIR.armsD (semAt n C.c fuel) env v arms := by
    simp only [stepD, semAt]
  rw [hp] at hne hke ⊢
  obtain ⟨v, hv, hne⟩ := noErr_lift hne
  obtain ⟨e1, v1⟩ := hs n fuel ⟨.empty, hG⟩ ρ env v hR hv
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
      hb Φ KE K n fuel _ env hG hst hR1 hΦ1 hK hne hke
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
          if k = i then (pv, TypedTLA.Expr.var pv) else ("_", Pipeline.Surface.unreachable)) i
        (by rw [List.length_map, List.length_range]; exact hs1) (by simp [hi]) fun ρ' h => ?_
      cases hfs' : bkL C.c.prog fs with
      | nil => exact absurd hfs' hne0
      | cons => simp [evalM, h, payloadV, hfs']
    simp only [fieldVars, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      evalActionM, hpay]
    exact agree_fields hG hst hK hm hfs ((j, l) :: bs') sc _ env hok (hR1.extend hpv _)
      (hst _ pv _ hpvU hΦ1) (by simp [ValEnv.extend]) hb hne hke

/-! ### `require let` -/

/-- A match step that goes on for constructor `i` only (spock's `require let K(..) = e`): its
arm for `i`, and a wildcard arm that stops. -/
def reqLetOf : List (Pattern × Step) → Option (Nat × Step)
  | [(.ctor _ i _, body), (.wild, .stop)] => some (i, body)
  | _ => none

theorem reqLetOf_other {arms : List (Pattern × Step)} {i j m : Nat} {body : Step}
    (h : reqLetOf arms = some (i, body)) (hj : j ≠ i) : armFor j m arms = some (some [], .stop) := by
  unfold reqLetOf at h
  split at h
  · next t i' args body' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [armFor, ctorPat, Ne.symm hj, List.findSome?_cons]
  · cases h

/-- **`require let`**, as `elabModel` writes it: the scrutinee in `sv`, then constructor `i`'s
branch (`matchBranch`) alone; another constructor fails the guard and has no step. -/
theorem simS_reqLet {sc : Scope} {k : Nat} {scrut : SpockIR.Expr} {arms : List (Pattern × Step)}
    {ts : TypedTLA.Expr} {d : SpockIR.TypeId} {cs : List SpockIR.Ctor} {sv pv tmp : Var}
    {i : Nat} {c : SpockIR.Ctor} {bs : List (Nat × LocalId)} {body : Step} {b : Action}
    (hs : Sim C N sc scrut ts)
    (ht : C.c.prog.tys[tyOf scrut]? = some (.defn d))
    (hk : kindOf C.c.prog d = some (.variant cs))
    (hsv : unused sc sv = true) (hsvU : sv ∉ U) (hpv : unused sc pv = true) (hpvU : pv ∉ U)
    (hrl : reqLetOf arms = some (i, body)) (hci : cs[i]? = some c)
    (harm : armFor i c.fields.length arms = some (some bs, body))
    (hok : bindsOk N k pv U (c.fields.map (·.ty)) sc bs = true)
    (hb : SimS C N (bindScope k (c.fields.map (·.ty)) sc bs) U κ ty fty body b) :
    SimS C N sc U κ ty fty (.match_ scrut arms)
      (.letAct sv ts (matchBranch tmp sv pv cs.length i c.fields.length (fieldVars k bs) b)) := by
  intro Φ KE K n fuel ρ env hG hst hR hΦ hK hne hke
  have hp : stepD (semAt n C.c fuel) env (.match_ scrut arms) =
      Prog.lift (SpockIR.evalF n C.c fuel env scrut) fun v =>
        SpockIR.armsD (semAt n C.c fuel) env v arms := by
    simp only [stepD, semAt]
  rw [hp] at hne hke ⊢
  obtain ⟨v, hv, hne⟩ := noErr_lift hne
  obtain ⟨e1, v1⟩ := hs n fuel ⟨.empty, hG⟩ ρ env v hR hv
  rw [hv, lift_ok] at hke ⊢
  obtain ⟨i', c', fs, rfl, hci', hfs⟩ := VT.ctor_inv ht hk v1
  have hm : fs.length = c'.fields.length := by simpa using (VTL.length hfs).symm
  have hi' : i' < cs.length := (List.getElem?_eq_some_iff.1 hci').1
  have hR1 := hR.extend hsv (bk C.c.prog (.ctor d i' fs))
  have hΦ1 := hst ρ sv (bk C.c.prog (.ctor d i' fs)) hsvU hΦ
  have hs1 : evalM cfgE .empty (ρ.extend sv (bk C.c.prog (.ctor d i' fs))) (.var sv) =
      .ok (injectV i' cs.length (payloadV (bkL C.c.prog fs))) := by
    simp [evalM, ValEnv.extend, bk, nCtors, hk]
  have hguard : ∀ j, evalM cfgE .empty (ρ.extend sv (bk C.c.prog (.ctor d i' fs)))
      (Pipeline.Surface.isCtor tmp cs.length j (.var sv)) = .ok (.bool (decide (i' = j))) :=
    fun j => by
      unfold Pipeline.Surface.isCtor
      exact eval_matchChain (r := .bool (decide (i' = j))) (x := "_") (b := .boolLit (decide (i' = j))) ((List.range cs.length).map fun k =>
          ("_", TypedTLA.Expr.boolLit (decide (k = j)))) i'
        (by rw [List.length_map, List.length_range]; exact hs1)
        (by rw [List.getElem?_map, List.getElem?_range hi']; rfl) fun _ _ => by simp [evalM]
  have hlet : evalActionM cfgE ρ (.letAct sv ts
      (matchBranch tmp sv pv cs.length i c.fields.length (fieldVars k bs) b)) =
      evalActionM cfgE (ρ.extend sv (bk C.c.prog (.ctor d i' fs)))
        (matchBranch tmp sv pv cs.length i c.fields.length (fieldVars k bs) b) := by
    simp [evalActionM, e1]
  rw [hlet]
  by_cases hii : i' = i
  · subst hii
    rw [hci, Option.some.injEq] at hci'
    subst hci'
    rw [armsD_ctor hm harm] at hne hke ⊢
    simp only [matchBranch, evalActionM, hguard i', decide_true]
    cases bs with
    | nil =>
      simpa [fieldVars, letFields, bindScope, putFields] using
        hb Φ KE K n fuel _ env hG hst hR1 hΦ1 hK hne hke
    | cons jl bs' =>
      obtain ⟨j, l⟩ := jl
      have hj : j < fs.length := by
        simp only [bindsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        simpa [hm] using hok.1.1.1.1.2
      have hne0 : bkL C.c.prog fs ≠ [] := by
        cases fs with
        | nil => simp at hj
        | cons => simp [bkL]
      have hpay : evalM cfgE .empty (ρ.extend sv (bk C.c.prog (.ctor d i' fs)))
          (Pipeline.Surface.payloadAt tmp pv cs.length i' (.var sv)) =
          .ok (tupV (bkL C.c.prog fs)) := by
        unfold Pipeline.Surface.payloadAt
        refine eval_matchChain (r := tupV (bkL C.c.prog fs)) (x := pv) (b := .var pv) ((List.range cs.length).map fun k =>
            if k = i' then (pv, TypedTLA.Expr.var pv) else ("_", Pipeline.Surface.unreachable)) i'
          (by rw [List.length_map, List.length_range]; exact hs1) (by simp [hi']) fun ρ' h => ?_
        cases hfs' : bkL C.c.prog fs with
        | nil => exact absurd hfs' hne0
        | cons => simp [evalM, h, payloadV, hfs']
      simp only [fieldVars, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false,
        evalActionM, hpay]
      exact agree_fields hG hst hK hm hfs ((j, l) :: bs') sc _ env hok (hR1.extend hpv _)
        (hst _ pv _ hpvU hΦ1) (by simp [ValEnv.extend]) hb hne hke
  · rw [armsD_ctor (bs := []) (b := .stop) hm (reqLetOf_other hrl hii)] at hne hke ⊢
    have hz : evalActionM cfgE (ρ.extend sv (bk C.c.prog (.ctor d i' fs)))
        (matchBranch tmp sv pv cs.length i c.fields.length (fieldVars k bs) b) =
        evalActionM cfgE ρ (.any []) := by
      simp [matchBranch, evalActionM, hguard i, hii]; rfl
    rw [hz]
    simpa [putFields] using simS_stop (C := C) (N := N) (sc := sc) (U := U) (κ := κ) (ty := ty)
      (fty := fty) Φ KE K n fuel ρ env hG hst hR hΦ hK (by simpa [putFields] using hne)
      (by simpa [putFields] using hke)

end Pipeline.Lowering
