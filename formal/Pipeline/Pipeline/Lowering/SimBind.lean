import Pipeline.Lowering.SimSets
import SpockIR.Mono

/-!
# The lift of binders (F0020, L3)

A quantifier, comprehension, map comprehension or choice binds one local to each element of a
domain, in spock's order. Typed TLA visits a set's elements in its own order, which `bk` keeps
(`inc_bkL`), so both sides visit the images of the same elements in the same order; short
circuits and `choose` therefore agree.

A domain is a set expression, or a type written out. A type domain is lifted as the literal of
its values, computed when the lift runs (`typeVals` at a fixed budget); the evaluator's values
at any budget that answers are the same (`typeVals_eq`, from budget monotonicity).
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv EvalRes evalM Cfg canonSet sortVals evalForallList evalExistsList
  evalCompList evalMapOfList evalChooseSorted sortEntries)
open SpockIR (Ctx Env LocalId evalF evalsF domainF TyId Program M)
open Pipeline.IR (Inc IncK evalF_zero bind_ok pure_ok unsup_ok undef_ok throw_ok quantL flatM putM
  asBool_ok canonL_iff)

variable {p : Program}

/-! ### Domains -/

/-- The lift `t` of the binder domain `d`, whose elements have the type `el`. -/
def SimD (C : Cx) (N : Nat) (sc : Scope) (d : SpockIR.Domain) (el : TyId) (t : TypedTLA.Expr) :
    Prop :=
  ∀ (m fuel : Nat) (δ : GEnv C fuel) (ρ : ValEnv) (env : Env) (xs : List IVal),
    Rel C N sc ρ env → domainF m C.c fuel env d = .ok xs →
    evalM Pipeline.Surface.elabCfg δ ρ t = .ok (.set (bkL C.c.prog xs)) ∧
      VTE C.c.prog el xs ∧ IInc xs

variable {C : Cx} {N : Nat} {sc : Scope}

theorem simD_set {e : SpockIR.Expr} {t : TypedTLA.Expr} {el : TyId} (h : Sim C N sc e t)
    (he : setElem C (tyOf e) = some el) : SimD C N sc (.set e) el t := by
  intro m fuel δ ρ env xs hR hd
  obtain ⟨m', hd'⟩ := Pipeline.IR.domainF_set_ok hd
  obtain ⟨_, h1, e1, v1, i1⟩ := h.set (δ := δ) he hR hd'
  cases h1
  exact ⟨e1, v1, i1⟩

/-- Two budgets at which `typeVals` answers give the same values. -/
theorem typeVals_eq {c : Ctx} {t : TyId} {a b : Nat} {xs ys : List IVal}
    (ha : SpockIR.typeVals c a t = .ok xs) (hb : SpockIR.typeVals c b t = .ok ys) : xs = ys := by
  have step := fun k => SpockIR.typeVals_le c k t
  rcases Nat.le_total a b with hab | hab
  · rcases SpockIR.le_of_step (f := fun k => SpockIR.typeVals c k t) step hab with
      ⟨_, -, h⟩ | h
    · rw [ha] at h; cases h
    · rw [ha, hb] at h; cases h; rfl
  · rcases SpockIR.le_of_step (f := fun k => SpockIR.typeVals c k t) step hab with
      ⟨_, -, h⟩ | h
    · rw [hb] at h; cases h
    · rw [ha, hb] at h; cases h; rfl

/-- The budget the lift writes a type's values out at. -/
def typeBudget : Nat := 64

/-- A type domain, as the literal of the type's values. -/
theorem simD_type {t : TyId} {vs : List IVal} {e : TypedTLA.Expr}
    (hv : SpockIR.typeVals C.c typeBudget t = .ok vs) (hb : vtBE C.c.prog t vs = true)
    (hc : chainB vs = true) (hq : qv (.set (bkL C.c.prog vs)) = some e) :
    SimD C N sc (.type t) t e := by
  intro m fuel δ ρ env xs hR hd
  have vv := vtE_of vs hb
  have iv := inc_of_chain vv hc
  cases m with
  | zero => rw [domainF] at hd; exact (throw_ok.1 hd).elim
  | succ m =>
    rw [domainF] at hd
    cases typeVals_eq hv hd
    refine ⟨eval_qv _ ⟨canonL_iff.2 fun z hz => ?_, inc_bkL vv iv⟩ hq, vv, iv⟩
    obtain ⟨x, hx, rfl⟩ := mem_bkL.1 hz
    exact canon_bk x (VTE_iff.1 vv x hx)

/-! ### The body at one element -/

/-- The body of a binder at one element of the domain. -/
theorem Sim.atElem {l : LocalId} {x : Var} {el : TyId} {body : SpockIR.Expr} {tb : TypedTLA.Expr}
    (hl : l < N) (hf : freshFor sc l x = true) (hb : Sim C N ((l, x, el) :: sc) body tb)
    {m fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} (hR : Rel C N sc ρ env) {v : IVal}
    (hv : VT C.c.prog el v) {w : IVal} (h : evalF m C.c fuel (env.put l v) body = .ok w) :
    evalM Pipeline.Surface.elabCfg δ (ρ.extend x (bk C.c.prog v)) tb = .ok (bk C.c.prog w) ∧
      VT C.c.prog (tyOf body) w :=
  hb m fuel δ _ _ w (hR.put hl hf hv) h

theorem Sim.atElemBool {l : LocalId} {x : Var} {el : TyId} {body : SpockIR.Expr}
    {tb : TypedTLA.Expr} (hl : l < N) (hf : freshFor sc l x = true)
    (hb : Sim C N ((l, x, el) :: sc) body tb) {m fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env}
    (hR : Rel C N sc ρ env) {v : IVal} (hv : VT C.c.prog el v) {s : Bool}
    (h : (evalF m C.c fuel (env.put l v) body >>= SpockIR.Val.asBool) = .ok s) :
    evalM Pipeline.Surface.elabCfg δ (ρ.extend x (bk C.c.prog v)) tb = .ok (.bool s) := by
  obtain ⟨u, hu, hs⟩ := bind_ok.1 h
  rw [asBool_ok.1 hs] at hu
  exact (hb.atElem hl hf hR hv hu).1

/-! ### Quantifiers -/

theorem quantL_bk {ex : Bool} {f : IVal → M Bool} {g : Val → EvalRes} {r : Bool} {el : TyId} :
    ∀ {xs : List IVal}, VTE p el xs →
      (∀ v, VT p el v → ∀ s, f v = .ok s → g (bk p v) = .ok (.bool s)) →
      quantL ex f xs = .ok r →
      (if ex then evalExistsList g (bkL p xs) else evalForallList g (bkL p xs)) = .ok (.bool r)
  | [], _, _, h => by cases pure_ok.1 h; cases ex <;> rfl
  | v :: xs, hv, hf, h => by
    simp only [quantL] at h
    obtain ⟨s, hs, h⟩ := bind_ok.1 h
    have hg := hf v hv.1 s hs
    have ih := fun {r' : Bool} (h : quantL ex f xs = .ok r') => quantL_bk (ex := ex) hv.2 hf h
    cases ex <;> cases s <;> simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
      beq_iff_eq, reduceCtorEq] at h
    · cases pure_ok.1 h; simp [bkL, evalForallList, hg]
    · exact (by simpa [bkL, evalForallList, hg] using ih h)
    · exact (by simpa [bkL, evalExistsList, hg] using ih h)
    · cases pure_ok.1 h; simp [bkL, evalExistsList, hg]

/-- `all`/`any` over one binder, as `\A`/`\E`. -/
theorem sim_quant {ex : Bool} {l : LocalId} {d : SpockIR.Domain} {body : SpockIR.Expr}
    {td tb : TypedTLA.Expr} {x : Var} {el ty : TyId} (hd : SimD C N sc d el td) (hl : l < N)
    (hf : freshFor sc l x = true) (hb : Sim C N ((l, x, el) :: sc) body tb) (ht : IsBool C ty) :
    Sim C N sc (.mk (.quant ex [(l, d)] body) ty)
      (if ex then .existsIn x td tb else .forallIn x td tb) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, m', xs, r, h1, h2, rfl⟩ := Pipeline.IR.inv_quantD h
  obtain ⟨e1, v1, i1⟩ := hd m fuel δ ρ env xs hR h1
  have hq := quantL_bk (g := fun v => evalM Pipeline.Surface.elabCfg δ (ρ.extend x v) tb) v1
    (fun v hv s hs => hb.atElemBool hl hf hR hv hs) h2
  refine ⟨?_, ht⟩
  cases ex <;> simpa [evalM, e1, Pipeline.IR.sortVals_inc (inc_bkL v1 i1), bk] using hq

/-! ### Comprehensions -/

theorem flatM_bk {f : IVal → M (List IVal)} {gp gb : Val → EvalRes} {el vt : TyId} :
    ∀ {xs vals : List IVal}, VTE p el xs →
      (∀ v, VT p el v → ∀ r, f v = .ok r → (gp (bk p v) = .ok (.bool false) ∧ r = []) ∨
        ∃ u, gp (bk p v) = .ok (.bool true) ∧ gb (bk p v) = .ok (bk p u) ∧ VT p vt u ∧ r = [u]) →
      flatM f xs = .ok vals → evalCompList gp gb (bkL p xs) = some (bkL p vals) ∧ VTE p vt vals
  | [], _, _, _, h => by cases pure_ok.1 h; exact ⟨rfl, trivial⟩
  | v :: xs, vals, hv, hf, h => by
    simp only [flatM] at h
    obtain ⟨r, hr, h⟩ := bind_ok.1 h
    obtain ⟨rest, hrest, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨ih, ihv⟩ := flatM_bk hv.2 hf hrest
    rcases hf v hv.1 r hr with ⟨hp, rfl⟩ | ⟨u, hp, hb, hu, rfl⟩
    · exact ⟨by simp [bkL, evalCompList, hp, ih], by simpa using ihv⟩
    · exact ⟨by simp [bkL, evalCompList, hp, hb, ih], ⟨hu, ihv⟩⟩

/-- A comprehension's filter: the lift of `p`, or `true` where there is none. -/
def SimFilt (C : Cx) (N : Nat) (sc : Scope) : Option SpockIR.Expr → TypedTLA.Expr → Prop
  | some p, t => Sim C N sc p t
  | none, t => t = .boolLit true

/-- A comprehension's body over the elements of its domain: Typed TLA's comprehension is the
canonical set of the images of the IR's values. -/
theorem comp_core {l : LocalId} {d : SpockIR.Domain} {filt : Option SpockIR.Expr}
    {v : SpockIR.Expr} {td tp tv : TypedTLA.Expr} {x : Var} {el vt : TyId}
    (hd : SimD C N sc d el td) (hl : l < N)
    (hf : freshFor sc l x = true) (hp : SimFilt C N ((l, x, el) :: sc) filt tp)
    (hv : Sim C N ((l, x, el) :: sc) v tv)
    (hvt : tyEqv C.c.prog tyFuel (tyOf v) vt = true)
    {m m' fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {xs vals : List IVal}
    (hR : Rel C N sc ρ env) (h1 : domainF m C.c fuel env d = .ok xs)
    (h2 : flatM (fun x => match (generalizing := false) filt with
        | some p => do
          if ← (← evalF m' C.c fuel (env.put l x) p).asBool then
            return [← evalF m' C.c fuel (env.put l x) v]
          else return []
        | none => do return [← evalF m' C.c fuel (env.put l x) v]) xs = .ok vals) :
    evalM Pipeline.Surface.elabCfg δ ρ (.comp x td tp tv) =
        .ok (.set (canonSet (bkL C.c.prog vals))) ∧ VTE C.c.prog vt vals := by
  obtain ⟨e1, v1, i1⟩ := hd m fuel δ ρ env xs hR h1
  obtain ⟨hc, hvv⟩ := flatM_bk (vt := vt)
    (gp := fun u => evalM Pipeline.Surface.elabCfg δ (ρ.extend x u) tp)
    (gb := fun u => evalM Pipeline.Surface.elabCfg δ (ρ.extend x u) tv) v1 (fun u hu r hr => by
      have yes : ∀ bw, evalF m' C.c fuel (env.put l u) v = .ok bw → r = [bw] →
          evalM Pipeline.Surface.elabCfg δ (ρ.extend x (bk C.c.prog u)) tp = .ok (.bool true) →
          ∃ u', evalM Pipeline.Surface.elabCfg δ (ρ.extend x (bk C.c.prog u)) tp =
              .ok (.bool true) ∧
            evalM Pipeline.Surface.elabCfg δ (ρ.extend x (bk C.c.prog u)) tv =
              .ok (bk C.c.prog u') ∧ VT C.c.prog vt u' ∧ r = [u'] := fun bw hbw hr hpred => by
        obtain ⟨eb, vb⟩ := hv.atElem hl hf hR hu hbw
        exact ⟨bw, hpred, eb, VT.eqv _ hvt vb, hr⟩
      cases filt with
      | none =>
        cases hp
        obtain ⟨bw, hbw, hr⟩ := bind_ok.1 hr
        exact Or.inr (yes bw hbw (pure_ok.1 hr).symm rfl)
      | some pr =>
        obtain ⟨pv, hpv, hr⟩ := bind_ok.1 hr
        obtain ⟨s, hs, hr⟩ := bind_ok.1 hr
        have hpred := (show Sim _ _ _ pr tp from hp).atElemBool (δ := δ) hl hf hR hu
          (by rw [hpv]; exact hs)
        cases s with
        | false => exact Or.inl ⟨hpred, (pure_ok.1 hr).symm⟩
        | true =>
          simp only [↓reduceIte] at hr
          obtain ⟨bw, hbw, hr⟩ := bind_ok.1 hr
          exact Or.inr (yes bw hbw (pure_ok.1 hr).symm hpred)) h2
  exact ⟨by simp [evalM, e1, hc], hvv⟩

/-- `{v : x in d, p}` (or `{v : x in d}`) over one binder, as a Typed TLA comprehension. -/
theorem sim_setOf {l : LocalId} {d : SpockIR.Domain} {filt : Option SpockIR.Expr}
    {v : SpockIR.Expr} {td tp tv : TypedTLA.Expr} {x : Var} {el ty vt : TyId}
    (hd : SimD C N sc d el td) (hl : l < N)
    (hf : freshFor sc l x = true) (hp : SimFilt C N ((l, x, el) :: sc) filt tp)
    (hv : Sim C N ((l, x, el) :: sc) v tv) (he : setElem C ty = some vt)
    (hvt : tyEqv C.c.prog tyFuel (tyOf v) vt = true) :
    Sim C N sc (.mk (.setOf [(l, d)] filt v) ty) (.comp x td tp tv) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, m', xs, vals, h1, h2, rfl⟩ := Pipeline.IR.inv_setOfD h
  obtain ⟨hc, hvv⟩ := comp_core (δ := δ) hd hl hf hp hv hvt hR h1 h2
  obtain ⟨hb', hv', hi'⟩ := bk_normSet hvv
  exact ⟨by simp [hc, bk, hb'], setElem_mk he hv' hi'⟩

/-! ### Map comprehensions -/

theorem put_last {k v : IVal} : ∀ {out : List (IVal × IVal)},
    (∀ q ∈ out, SpockIR.Val.cmp q.1 k = .lt) → SpockIR.Val.put k v out = out ++ [(k, v)]
  | [], _ => rfl
  | (k', v') :: out, h => by
    have hlt := h (k', v') List.mem_cons_self
    have hgt : SpockIR.Val.cmp k k' = .gt := by
      rw [SpockIR.Val.cmp_swap, hlt]; rfl
    simp only [SpockIR.Val.put, hgt, List.cons_append]
    rw [put_last fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem putM_bk {f : IVal → M IVal} {g : Val → EvalRes} {kt vt : TyId} :
    ∀ {xs : List IVal} {acc out : List (IVal × IVal)}, VTE p kt xs →
      (∀ v, VT p kt v → ∀ r, f v = .ok r → g (bk p v) = .ok (bk p r) ∧ VT p vt r) →
      (acc.map Prod.fst ++ xs).Pairwise (fun a b => SpockIR.Val.cmp a b = .lt) →
      putM f xs acc = .ok out →
      ∃ es, out = acc ++ es ∧ evalMapOfList g (bkL p xs) = some (bkP p es) ∧ VTM p kt vt es ∧
        es.map Prod.fst = xs
  | [], acc, out, _, _, _, h => by
    cases pure_ok.1 h; exact ⟨[], by simp, rfl, trivial, rfl⟩
  | v :: xs, acc, out, hv, hf, hi, h => by
    simp only [putM] at h
    obtain ⟨r, hr, h⟩ := bind_ok.1 h
    obtain ⟨hg, hvr⟩ := hf v hv.1 r hr
    have hi' := List.pairwise_append.1 hi
    have hlt : ∀ q ∈ acc, SpockIR.Val.cmp q.1 v = .lt := fun q hq =>
      hi'.2.2 q.1 (List.mem_map_of_mem hq) v List.mem_cons_self
    rw [put_last hlt] at h
    obtain ⟨es, rfl, hes, hves, hk⟩ := putM_bk hv.2 hf (by simpa using hi) h
    exact ⟨(v, r) :: es, by simp, by simp [bkL, evalMapOfList, hg, hes, bkP],
      ⟨⟨hv.1, hvr⟩, hves⟩, by simp [hk]⟩

/-- `{x: v for x in d}` as a Typed TLA map comprehension. -/
theorem sim_mapOf {l : LocalId} {d : SpockIR.Domain} {v : SpockIR.Expr}
    {td tv : TypedTLA.Expr} {x : Var} {el ty vt : TyId} (hd : SimD C N sc d el td) (hl : l < N)
    (hf : freshFor sc l x = true) (hv : Sim C N ((l, x, el) :: sc) v tv)
    (he : mapTys C ty = some (el, vt)) (hvt : tyEqv C.c.prog tyFuel (tyOf v) vt = true) :
    Sim C N sc (.mk (.mapOf l d v) ty) (.mapOf x td tv) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, m', xs, out, h1, h2, rfl⟩ := Pipeline.IR.inv_mapOfD h
  obtain ⟨e1, v1, i1⟩ := hd m fuel δ ρ env xs hR h1
  obtain ⟨es, hout, hes, hv', hk⟩ := putM_bk (acc := [])
    (g := fun u => evalM Pipeline.Surface.elabCfg δ (ρ.extend x u) tv) v1
    (fun u hu r hr => (fun h => ⟨h.1, VT.eqv _ hvt h.2⟩) (hv.atElem hl hf hR hu hr))
    (by simpa using i1) h2
  rw [List.nil_append] at hout
  subst hout
  have hik : IIncK out := by
    have : (out.map Prod.fst).Pairwise (fun a b => SpockIR.Val.cmp a b = .lt) := hk ▸ i1
    exact List.pairwise_map.1 this
  refine ⟨?_, mapTys_mk he hv' hik⟩
  simp [evalM, e1, Pipeline.IR.canonSet_inc (inc_bkL v1 i1), hes, bk,
    Pipeline.IR.sortEntries_incK (incK_bkP hv' hik)]

/-! ### Choice -/

theorem findM_bk {f : IVal → M Bool} {g : Val → EvalRes} {el : TyId} :
    ∀ {xs : List IVal} {w : IVal}, VTE p el xs →
      (∀ v, VT p el v → ∀ s, f v = .ok s → g (bk p v) = .ok (.bool s)) →
      xs.findM? f = .ok (some w) → evalChooseSorted g (bkL p xs) = .ok (bk p w) ∧ VT p el w
  | [], _, _, _, h => by cases pure_ok.1 h
  | v :: xs, w, hv, hf, h => by
    simp only [List.findM?] at h
    obtain ⟨s, hs, h⟩ := bind_ok.1 h
    have hg := hf v hv.1 s hs
    cases s with
    | true => cases pure_ok.1 h; exact ⟨by simp [bkL, evalChooseSorted, hg], hv.1⟩
    | false =>
      obtain ⟨hc, hw⟩ := findM_bk hv.2 hf h
      exact ⟨by simp [bkL, evalChooseSorted, hg, hc], hw⟩

/-- `choose x in d: p`. -/
theorem sim_choose {l : LocalId} {d : SpockIR.Domain} {pr : SpockIR.Expr}
    {td tp : TypedTLA.Expr} {x : Var} {el : TyId} (hd : SimD C N sc d el td) (hl : l < N)
    (hf : freshFor sc l x = true) (hp : Sim C N ((l, x, el) :: sc) pr tp) :
    Sim C N sc (.mk (.choose l d pr) el) (.choose x td tp) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, m', xs, h1, h2⟩ := Pipeline.IR.inv_chooseD h
  obtain ⟨e1, v1, i1⟩ := hd m fuel δ ρ env xs hR h1
  obtain ⟨hc, hw⟩ := findM_bk (g := fun u => evalM Pipeline.Surface.elabCfg δ (ρ.extend x u) tp) v1
    (fun u hu s hs => hp.atElemBool hl hf hR hu hs) h2
  exact ⟨by simpa [evalM, e1, Pipeline.IR.sortVals_inc (inc_bkL v1 i1)] using hc, hw⟩

end Pipeline.Lowering
