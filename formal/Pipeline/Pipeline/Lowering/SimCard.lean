import Pipeline.Lowering.SimSets

/-!
# The lift of `len` on a set of a closed type (F0020, L3)

`elab` counts a set `s` whose element type has few values written out (`Elab.cardOf`):
`(if v₁ \in s then 1 else 0) + … + 0` over the type's values `v₁ …`, with `s` bound once by a
`let` unless it is a variable. The IR's `len` is the length of the set's elements. The two
agree when every element of the set is among the values, which value typing (`VT`) gives for
`Bool` and atom types: their IR values cannot leave the type. Range types are left out: an
IR value of a range-typed set may lie outside the range.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg EvalRes)
open SpockIR (Ctx Env LocalId evalF TyId Program)
open Pipeline.IR (Inc bind_ok pure_ok unsup_ok undef_ok)

/-- The values of a `Bool` or atom type, in Typed TLA's order. -/
def closedVals (p : Program) (el : TyId) : Option (List Val) :=
  match p.tys[el]? with
  | some .bool => some [.bool false, .bool true]
  | some (.defn d) => match kindOf p d with
    | some (.atoms ns) => some ((List.range ns.length).map Val.atom)
    | _ => none
  | _ => none

/-- A value of `closedVals` as a literal. -/
def litE : Val → TypedTLA.Expr
  | .bool b => .boolLit b
  | .atom i => .atomLit i
  | _ => .boolLit false

/-- The variable a set is bound to when it is not one. -/
def cardS : Var := "card.s"

/-- `k s` with `s` bound once, as `elab`'s `once`. -/
def onceE (ta : TypedTLA.Expr) (k : TypedTLA.Expr → TypedTLA.Expr) : TypedTLA.Expr :=
  match ta with
  | .var x => k (.var x)
  | _ => .letIn cardS ta (k (.var cardS))

theorem closedVals_lit {p : Program} {el : TyId} {vs : List Val} (h : closedVals p el = some vs) :
    ∀ v ∈ vs, ∀ {m : Cfg} {δ : FnEnv} {ρ : ValEnv}, evalM m δ ρ (litE v) = .ok v := by
  unfold closedVals at h
  split at h
  · cases h; intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [litE, evalM]
  · split at h
    · cases h; intro v hv
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      simp [litE, evalM]
    · cases h
  · cases h

theorem closedVals_nodup {p : Program} {el : TyId} {vs : List Val} (h : closedVals p el = some vs) :
    vs.Nodup := by
  unfold closedVals at h
  split at h
  · cases h; simp
  · split at h
    · cases h; exact List.pairwise_map.2 (List.nodup_range.imp fun h e => h (by injection e))
    · cases h
  · cases h

theorem closedVals_mem {p : Program} {el : TyId} {vs : List Val} (h : closedVals p el = some vs) :
    ∀ {x : IVal}, VT p el x → bk p x ∈ vs := by
  intro x hx
  unfold closedVals at h
  split at h
  · next hb =>
    cases h
    cases x <;> simp_all [VT, IsInt, bk]
  · next d hd =>
    split at h
    · next ns hk =>
      cases h
      cases x <;> simp_all [VT, IsInt, bk]
    · cases h
  · cases h

/-- `cardOf` counts the values among `vs` that are in the set. -/
theorem eval_cardOf {δ : FnEnv} {ρ : ValEnv} {s : TypedTLA.Expr} {L : List Val}
    (hs : evalM Pipeline.Surface.elabCfg δ ρ s = .ok (.set L)) :
    ∀ {vs : List Val}, (∀ v ∈ vs, evalM Pipeline.Surface.elabCfg δ ρ (litE v) = .ok v) →
      vs.length < 2 ^ 62 →
      evalM Pipeline.Surface.elabCfg δ ρ (Pipeline.Surface.cardOf (vs.map litE) s) =
        .ok (.int ((vs.filter (· ∈ L)).length))
  | [], _, _ => by simp [Pipeline.Surface.cardOf, evalM, chk_elab (k := 0) (by unfold TypedTLA.inI64; omega)]
  | v :: vs, hl, hn => by
    have ih := eval_cardOf hs (vs := vs) (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      (by simp at hn; omega)
    have hk : ((vs.filter (· ∈ L)).length : Int) < 2 ^ 62 := by
      have := List.length_filter_le (· ∈ L) vs
      simp at hn; omega
    have c : ∀ k : Int, 0 ≤ k → k ≤ 2 ^ 62 →
        Pipeline.Surface.elabCfg.ints.chk k = .ok (.int k) :=
      fun k h0 h1 => chk_elab (by unfold TypedTLA.inI64; omega)
    simp only [Pipeline.Surface.cardOf, List.map_cons, List.foldr_cons] at ih ⊢
    simp only [evalM, hl v List.mem_cons_self, hs, ih, c 1 (by omega) (by omega), c 0 (by omega) (by omega)]
    by_cases hv : v ∈ L
    · simp only [hv, decide_true, List.filter_cons_of_pos (p := fun x => decide (x ∈ L)) (by simpa using hv),
        List.length_cons]
      rw [c _ (by omega) (by omega)]
      congr 2; push_cast; omega
    · simp only [hv, decide_false, List.filter_cons_of_neg (p := fun x => decide (x ∈ L)) (by simpa using hv)]
      rw [c _ (by omega) (by omega)]
      simp

/-- Counting a duplicate-free list inside a duplicate-free list. -/
theorem filter_mem_length {vs L : List Val} (hv : vs.Nodup) (hL : L.Nodup) (hs : ∀ x ∈ L, x ∈ vs) :
    (vs.filter (· ∈ L)).length = L.length := by
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (hv.filter _) hL]
  intro x
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hs x h, h⟩⟩

variable {C : Cx} {N : Nat} {sc : Scope}

theorem nodup_inc {L : List Val} (h : Inc L) : L.Nodup :=
  h.imp fun {a b} hab => by rintro rfl; simp [(TypedTLA.Val.cmp_eq_iff a a).mpr rfl] at hab

/-- **`len` of a set of `Bool`s or atoms**, as `elab` writes it. -/
theorem sim_lenCard {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty el : TyId} {vs : List Val}
    (ha : Sim C N sc a ta) (he : setElem C (tyOf a) = some el)
    (hv : closedVals C.c.prog el = some vs) (hn : vs.length < 2 ^ 62) (ht : IsInt C.c.prog ty) :
    Sim C N sc (.mk (.builtin .len [a]) ty) (onceE ta (Pipeline.Surface.cardOf (vs.map litE))) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (b := .len) (fun h => nomatch h)
    (fun _ h => nomatch h) h
  obtain ⟨xs, rfl, ea, va, ia⟩ := ha.set (δ := δ) he hR hx
  simp only [SpockIR.builtinVals, pure_ok] at h
  subst h
  refine ⟨?_, ht⟩
  have hcount : ((vs.filter (· ∈ bkL C.c.prog xs)).length : Int) = xs.length := by
    rw [filter_mem_length (closedVals_nodup hv) (nodup_inc (inc_bkL va ia)) fun z hz => by
      obtain ⟨y, hy, rfl⟩ := mem_bkL.1 hz
      exact closedVals_mem hv ((VTE_iff.1 va) y hy), length_bkL]
  simp only [bk, ← hcount]
  unfold onceE
  split
  · exact eval_cardOf ea (fun v hv' => closedVals_lit hv v hv') hn
  · simp only [evalM, ea]
    exact eval_cardOf (by simp [evalM, TypedTLA.ValEnv.extend]) (fun v hv' => closedVals_lit hv v hv') hn

/-- **`len` of a map with `Bool` or atom keys**: the count of its keys, as `elab` writes it. -/
theorem sim_lenCardMap {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty kt vt : TyId} {vs : List Val}
    (ha : Sim C N sc a ta) (he : mapTys C (tyOf a) = some (kt, vt))
    (hv : closedVals C.c.prog kt = some vs) (hn : vs.length < 2 ^ 62) (ht : IsInt C.c.prog ty) :
    Sim C N sc (.mk (.builtin .len [a]) ty)
      (onceE (.mapDom ta) (Pipeline.Surface.cardOf (vs.map litE))) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (b := .len) (fun h => nomatch h)
    (fun _ h => nomatch h) h
  obtain ⟨es, rfl, ea, va, ia⟩ := ha.map (δ := δ) he hR hx
  simp only [SpockIR.builtinVals, pure_ok] at h
  subst h
  refine ⟨?_, ht⟩
  obtain ⟨kv, ki⟩ := keys_vt va ia
  have hcount : ((vs.filter (· ∈ bkL C.c.prog (es.map (·.1)))).length : Int) = es.length := by
    rw [filter_mem_length (closedVals_nodup hv) (nodup_inc (inc_bkL kv ki)) fun z hz => by
      obtain ⟨y, hy, rfl⟩ := mem_bkL.1 hz
      exact closedVals_mem hv ((VTE_iff.1 kv) y hy), length_bkL, List.length_map]
  simp only [bk, ← hcount]
  unfold onceE
  split
  · next h => cases h
  · simp only [evalM, ea, mapDomain_bkP, Pipeline.IR.canonSet_inc (inc_bkL kv ki)]
    exact eval_cardOf (by simp [evalM, TypedTLA.ValEnv.extend]) (fun v hv' => closedVals_lit hv v hv') hn

/-! ### `is_empty` -/

/-- `len(s) == 0`, spock's lowering of `s.is_empty()`. -/
def lenZero : SpockIR.BinOp → SpockIR.Expr → SpockIR.Expr → Option SpockIR.Expr
  | .eq, .mk (.builtin .len [s]) _, .mk (.int 0) _ => some s
  | _, _, _ => none

theorem lenZero_eq {op : SpockIR.BinOp} {a b s : SpockIR.Expr} (h : lenZero op a b = some s) :
    ∃ ti tz, op = .eq ∧ a = .mk (.builtin .len [s]) ti ∧ b = .mk (.int 0) tz := by
  unfold lenZero at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

theorem lenZero_ir {s : SpockIR.Expr} {ti tz ty : TyId} {n fuel : Nat} {env : Env} {w : IVal}
    (h : evalF n C.c fuel env (.mk (.binary .eq (.mk (.builtin .len [s]) ti) (.mk (.int 0) tz)) ty) =
      .ok w) :
    ∃ m x, evalF m C.c fuel env s = .ok x ∧ SpockIR.builtinVals .len [x] >>= (fun l =>
      SpockIR.binaryVals .eq l (.int 0)) = .ok w := by
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  rw [evalF_ty] at hx hy
  obtain ⟨m', x', hx', hl⟩ := Pipeline.IR.inv_builtin1 (b := .len) (fun h => nomatch h)
    (fun _ h => nomatch h) hx
  obtain ⟨rfl, -⟩ := Pipeline.IR.inv_int hy
  exact ⟨m', x', hx', by simp [hl, bind, Except.bind, h]⟩

/-- **`is_empty` on a set**: `s == {}`. -/
theorem sim_emptySet {s : SpockIR.Expr} {ts : TypedTLA.Expr} {ti tz ty el : TyId}
    (hs : Sim C N sc s ts) (he : setElem C (tyOf s) = some el) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .eq (.mk (.builtin .len [s]) ti) (.mk (.int 0) tz)) ty)
      (.eq ts .setEmpty) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, hx, h⟩ := lenZero_ir h
  obtain ⟨xs, rfl, ea, -, -⟩ := hs.set (δ := δ) he hR hx
  simp only [SpockIR.builtinVals, SpockIR.binaryVals, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  refine ⟨?_, ht⟩
  cases xs <;> simp [SpockIR.Val.cmp, evalM, ea, bk, bkL] <;> omega

/-- **`is_empty` on a map**: `m == [:]`. -/
theorem sim_emptyMap {s : SpockIR.Expr} {ts : TypedTLA.Expr} {ti tz ty kt vt : TyId}
    (hs : Sim C N sc s ts) (he : mapTys C (tyOf s) = some (kt, vt)) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .eq (.mk (.builtin .len [s]) ti) (.mk (.int 0) tz)) ty)
      (.eq ts .mapEmpty) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, hx, h⟩ := lenZero_ir h
  obtain ⟨es, rfl, ea, -, -⟩ := hs.map (δ := δ) he hR hx
  simp only [SpockIR.builtinVals, SpockIR.binaryVals, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  refine ⟨?_, ht⟩
  cases es <;> simp [SpockIR.Val.cmp, evalM, ea, bk, bkP] <;> omega

end Pipeline.Lowering
