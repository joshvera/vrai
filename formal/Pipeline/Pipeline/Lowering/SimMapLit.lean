import Pipeline.Lowering.SimUpd
import Pipeline.Lowering.SimCall

/-!
# Map literals (F0020, L3)

spock evaluates `{k₁: v₁, …}` key, then value, entry by entry into a sorted entry list, and
errs on a key given twice. `elabModel` writes it as `mapUpdate`s from the empty map. Where the
IR succeeds every key is new, so each `put` is Typed TLA's update of the image (`put_bk`).
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg updateMapEntries)
open SpockIR (Ctx Env TyId Program M evalF undef)
open Pipeline.IR (evalF_zero bind_ok pure_ok undef_ok)

/-- The IR's loop over a map literal's entries, as a list recursion. -/
def litM (ev : SpockIR.Expr → M IVal) :
    List (SpockIR.Expr × SpockIR.Expr) → List (IVal × IVal) → M IVal
  | [], out => pure (SpockIR.Val.map out)
  | (k, v) :: es, out => do
    let kv ← ev k
    if (SpockIR.Val.lookup kv out).isSome then undef "a map literal with a key twice"
    litM ev es (SpockIR.Val.put kv (← ev v) out)

theorem inv_mapLit {n : Nat} {c : Ctx} {fuel : Nat} {env : Env} {w : IVal}
    {es : List (SpockIR.Expr × SpockIR.Expr)}
    (h : evalF n c fuel env (Pipeline.IR.mk (.map es)) = .ok w) :
    ∃ m, litM (evalF m c fuel env) es [] = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    refine ⟨n, ?_⟩
    generalize ([] : List (IVal × IVal)) = out at h ⊢
    induction es generalizing out with
    | nil => simpa [litM] using h
    | cons q es ih =>
      obtain ⟨k, v⟩ := q
      simp only [List.forIn_cons, bind_assoc, litM] at h ⊢
      cases hk : evalF n c fuel env k with
      | error e => simp [hk, bind, Except.bind] at h
      | ok kv =>
        simp only [hk, bind, Except.bind] at h ⊢
        cases hs : (SpockIR.Val.lookup kv out).isSome with
        | true => simp [hs, undef, throw, throwThe, MonadExceptOf.throw] at h
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hv : evalF n c fuel env v with
          | error e => simp [hv] at h
          | ok vv =>
            simp only [hv, pure, Except.pure] at h ⊢
            exact ih _ h

/-- `elabModel`'s map literal: the entries' updates from `acc`, in order. -/
def mapLitE (acc : TypedTLA.Expr) : List TypedTLA.Expr → List TypedTLA.Expr → TypedTLA.Expr
  | k :: ks, v :: vs => mapLitE (.mapUpdate acc k v) ks vs
  | _, _ => acc

variable {C : Cx} {N : Nat} {sc : Scope}

theorem eval_mapLit {kt vt : TyId} {m fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env}
    (hR : Rel C N sc ρ env) :
    ∀ {es : List (SpockIR.Expr × SpockIR.Expr)} {tks tvs : List TypedTLA.Expr}
      {acc : TypedTLA.Expr} {out : List (IVal × IVal)} {w : IVal},
      Sims C N sc (es.map Prod.fst) tks → Sims C N sc (es.map Prod.snd) tvs →
      (∀ q ∈ es, tyEqv C.c.prog tyFuel (tyOf q.1) kt = true ∧
        tyEqv C.c.prog tyFuel (tyOf q.2) vt = true) →
      evalM Pipeline.Surface.elabCfg δ ρ acc = .ok (.map (bkP C.c.prog out)) →
      VTM C.c.prog kt vt out → IIncK out →
      litM (evalF m C.c fuel env) es out = .ok w →
      ∃ es', w = .map es' ∧
        evalM Pipeline.Surface.elabCfg δ ρ (mapLitE acc tks tvs) = .ok (.map (bkP C.c.prog es')) ∧
        VTM C.c.prog kt vt es' ∧ IIncK es'
  | [], tks, tvs, acc, out, w, hk, hv, _, ea, va, ia, h => by
    cases tks <;> cases tvs <;> simp only [Sims, List.map_nil] at hk hv
    simp only [litM, pure_ok] at h
    exact ⟨out, h.symm, by simpa [mapLitE] using ea, va, ia⟩
  | (k, v) :: es, tk :: tks, tv :: tvs, acc, out, w, hk, hv, hty, ea, va, ia, h => by
    simp only [List.map_cons, Sims] at hk hv
    obtain ⟨hk1, hk2⟩ := hk
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨tk1, tv1⟩ := hty (k, v) List.mem_cons_self
    simp only [litM] at h
    obtain ⟨kv, hkv, h⟩ := bind_ok.1 h
    split at h
    · exact (undef_ok.1 h).elim
    · obtain ⟨vv, hvv, h⟩ := bind_ok.1 h
      obtain ⟨ek, vk⟩ := hk1 m fuel δ ρ env kv hR hkv
      obtain ⟨ev, vv'⟩ := hv1 m fuel δ ρ env vv hR hvv
      have vk' := VT.eqv _ tk1 vk
      have vv'' := VT.eqv _ tv1 vv'
      have ea' : evalM Pipeline.Surface.elabCfg δ ρ (.mapUpdate acc tk tv) =
          .ok (.map (bkP C.c.prog (SpockIR.Val.put kv vv out))) := by
        simp only [evalM, ea, ek, ev, put_bk vk' va ia]
      simp only [mapLitE]
      exact eval_mapLit (acc := .mapUpdate acc tk tv) hR hk2 hv2 (fun q hq => hty q (List.mem_cons_of_mem _ hq)) ea'
        (vtm_put vk' vv'' va) (incK_put vk' va ia) h
  | (_, _) :: _, [], _, _, _, _, hk, _, _, _, _, _, _ => by simp [Sims] at hk
  | (_, _) :: _, _ :: _, [], _, _, _, _, hv, _, _, _, _, _ => by simp [Sims] at hv

/-- **A map literal**, as `elabModel`'s updates from the empty map. -/
theorem sim_mapLit {es : List (SpockIR.Expr × SpockIR.Expr)} {tks tvs : List TypedTLA.Expr}
    {ty kt vt : TyId} (hk : Sims C N sc (es.map Prod.fst) tks)
    (hv : Sims C N sc (es.map Prod.snd) tvs) (he : mapTys C ty = some (kt, vt))
    (hty : ∀ q ∈ es, tyEqv C.c.prog tyFuel (tyOf q.1) kt = true ∧
      tyEqv C.c.prog tyFuel (tyOf q.2) vt = true) :
    Sim C N sc (.mk (.map es) ty) (mapLitE .mapEmpty tks tvs) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, h⟩ := inv_mapLit h
  obtain ⟨es', rfl, e1, v1, i1⟩ := eval_mapLit (δ := δ) (acc := .mapEmpty) (out := []) hR hk hv hty (by simp [evalM, bkP]) trivial
    List.Pairwise.nil h
  exact ⟨by simpa [bk] using e1, mapTys_mk he v1 i1⟩

end Pipeline.Lowering
