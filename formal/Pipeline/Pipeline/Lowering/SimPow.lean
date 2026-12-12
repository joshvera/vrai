import Pipeline.Lowering.SimCard

/-!
# The lift of `subsets` and `flatten` (F0020, L3)

`elab` writes `s.subsets()` and `flatten(s)` as Typed TLA's `powerset` and `bigUnion`. The IR's
`subsets` lists the sublists of a sorted set size by size, which is `powerset`'s order on the
values read back (`sublistsLen_bk`); its `unionAll` is the normalised concatenation of the
member sets, which is `bigUnion`'s canonical union (`flattenSets_bk`, `bk_normSet`).
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg EvalRes)
open SpockIR (Ctx Env LocalId evalF TyId Program)
open Pipeline.IR (Inc bind_ok pure_ok unsup_ok undef_ok)

section values
variable {p : Program}

theorem sublistsLen_bk : ∀ (k : Nat) (xs : List IVal),
    TypedTLA.sublistsLen k (bkL p xs) = (SpockIR.sublistsLen k xs).map (bkL p)
  | 0, _ => by simp [SpockIR.sublistsLen, TypedTLA.sublistsLen, bkL]
  | _ + 1, [] => by simp [SpockIR.sublistsLen, TypedTLA.sublistsLen, bkL]
  | k + 1, x :: xs => by
    simp [SpockIR.sublistsLen, TypedTLA.sublistsLen, bkL, sublistsLen_bk k xs,
      sublistsLen_bk (k + 1) xs, Function.comp_def]

theorem sublist_of_mem_sublistsLen : ∀ {k : Nat} {xs ys : List IVal},
    ys ∈ SpockIR.sublistsLen k xs → ys.Sublist xs
  | 0, xs, ys, h => by
    simp only [SpockIR.sublistsLen, List.mem_singleton] at h
    subst h; exact List.nil_sublist _
  | _ + 1, [], ys, h => by simp [SpockIR.sublistsLen] at h
  | k + 1, x :: xs, ys, h => by
    simp only [SpockIR.sublistsLen, List.mem_append, List.mem_map] at h
    rcases h with ⟨zs, hz, rfl⟩ | h
    · exact (sublist_of_mem_sublistsLen hz).cons_cons x
    · exact (sublist_of_mem_sublistsLen h).cons x

/-- Values of one type increase in spock's order when they increase read back. -/
theorem iinc_of_inc {t : TyId} : ∀ {xs : List IVal}, VTE p t xs → Inc (bkL p xs) → IInc xs
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hv, hi => by
    rw [bkL, Inc, List.pairwise_cons] at hi
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, iinc_of_inc hv.2 hi.2⟩
    have := hi.1 (bk p y) (by rw [bkL_eq_map]; exact List.mem_map_of_mem hy)
    rwa [cmp_bk x y hv.1 ((VTE_iff.1 hv.2) y hy)] at this

theorem flattenSets_bk : ∀ {xss : List IVal} {parts : List (List IVal)},
    xss.mapM SpockIR.Val.asSet = .ok parts →
    TypedTLA.flattenSets (bkL p xss) = some (bkL p parts.flatten) ∧
      ∀ q ∈ parts, SpockIR.Val.set q ∈ xss
  | [], parts, h => by
    simp only [List.mapM_nil, pure_ok] at h
    subst h
    exact ⟨rfl, by simp⟩
  | x :: xs, parts, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨px, hpx, ps, hps, rfl⟩ := h
    have ih := flattenSets_bk hps
    cases x with
    | set ys =>
      simp only [SpockIR.Val.asSet, pure_ok] at hpx
      subst hpx
      refine ⟨?_, ?_⟩
      · rw [bkL, bk, TypedTLA.flattenSets, ih.1]
        simp [bkL_eq_map]
      · intro q hq
        simp only [List.mem_cons] at hq ⊢
        rcases hq with rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (ih.2 q hq)
    | _ => simp [SpockIR.Val.asSet, unsup_ok] at hpx

/-! ### The IR's maps -/

theorem builtinVals_maps {x y w : IVal} (h : SpockIR.builtinVals .maps [x, y] = .ok w) :
    ∃ ks vs, x = .set ks ∧ y = .set vs ∧ w = SpockIR.Val.mkSet
      ((SpockIR.product (ks.map fun _ => vs)).map fun row => .map (ks.zip row)) := by
  cases x <;> cases y <;> simp [SpockIR.builtinVals, Pipeline.IR.unsup_ok] at h
  next ks vs =>
    split at h
    · exact (Pipeline.IR.throw_ok.1 h).elim
    · exact ⟨ks, vs, rfl, rfl, (Pipeline.IR.pure_ok.1 h).symm⟩

/-- The rows of `product` over one domain repeated: lists of its elements, of the length. -/
theorem mem_product_rep {vs : List IVal} : ∀ {ks row : List IVal},
    row ∈ SpockIR.product (ks.map fun _ => vs) ↔ row.length = ks.length ∧ ∀ c ∈ row, c ∈ vs
  | [], row => by cases row <;> simp [SpockIR.product]
  | k :: ks, row => by
    cases row with
    | nil => simp [SpockIR.product]
    | cons c row =>
      simp only [List.map_cons, SpockIR.product, List.mem_flatMap, List.mem_map,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨c', hc', row', hrow', rfl, rfl⟩
        exact ⟨(mem_product_rep.1 hrow').1, hc', (mem_product_rep.1 hrow').2⟩
      · rintro ⟨hl, hc, hrow⟩
        exact ⟨c, hc, row, mem_product_rep.2 ⟨hl, hrow⟩, rfl, rfl⟩

theorem iincK_zip : ∀ {ks : List IVal} (row : List IVal), IInc ks → IIncK (ks.zip row)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, [], _ => List.Pairwise.nil
  | k :: ks, c :: row, h => by
    have h := List.pairwise_cons.1 h
    refine List.pairwise_cons.2 ⟨fun q hq => ?_, iincK_zip row h.2⟩
    exact h.1 q.1 (List.of_mem_zip hq).1

theorem vtm_zip {kt vt : TyId} : ∀ {ks row : List IVal}, VTE p kt ks →
    (∀ c ∈ row, VT p vt c) → VTM p kt vt (ks.zip row)
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | k :: ks, c :: row, hk, hc =>
    ⟨⟨(VTE_iff.1 hk) k List.mem_cons_self, hc c List.mem_cons_self⟩,
      vtm_zip (VTE_iff.2 fun x hx => (VTE_iff.1 hk) x (List.mem_cons_of_mem _ hx))
        fun d hd => hc d (List.mem_cons_of_mem _ hd)⟩

/-- The IR's rows of maps, read back, are `mapRows` of the keys and values read back. -/
theorem mapRows_bk (vs : List IVal) : ∀ ks : List IVal,
    (SpockIR.product (ks.map fun _ => vs)).map (fun row => bkP p (ks.zip row)) =
      TypedTLA.mapRows (bkL p ks) (bkL p vs)
  | [] => by simp [SpockIR.product, TypedTLA.mapRows, bkL, bkP]
  | k :: ks => by
    have ih := mapRows_bk vs ks
    simp only [List.map_cons, SpockIR.product, bkL, TypedTLA.mapRows, List.map_flatMap]
    rw [bkL_eq_map p vs, List.flatMap_map]
    congr 1
    funext v
    rw [← bkL_eq_map p vs, ← ih, List.map_map, List.map_map]
    exact List.map_congr_left fun r _ => by simp [bkP]

end values

variable {C : Cx} {N : Nat} {sc : Scope}

/-- **`s.subsets()`** as `powerset`. -/
theorem sim_subsets {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty st el : TyId}
    (ha : Sim C N sc a ta) (he : setElem C (tyOf a) = some el) (hs : setElem C ty = some st)
    (hst : setElem C st = some el) :
    Sim C N sc (.mk (.builtin .subsets [a]) ty) (.powerset ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (b := .subsets) (fun h => nomatch h)
    (fun _ h => nomatch h) h
  obtain ⟨xs, rfl, ea, va, ia⟩ := ha.set (δ := δ) he hR hx
  obtain ⟨xs', hxs, rfl⟩ := Pipeline.IR.builtinVals_subsets h
  cases hxs
  have hinc := inc_bkL va ia
  have hvt : VTE C.c.prog st
      (((List.range (xs.length + 1)).flatMap (SpockIR.sublistsLen · xs)).map SpockIR.Val.set) := by
    rw [VTE_iff]
    intro v hv
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hv
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hs'
    have hsl := sublist_of_mem_sublistsLen hk
    exact setElem_mk hst (VTE_iff.2 fun y hy => (VTE_iff.1 va) y (hsl.subset hy)) (ia.sublist hsl)
  have hbk : bkL C.c.prog
      (((List.range (xs.length + 1)).flatMap (SpockIR.sublistsLen · xs)).map SpockIR.Val.set) =
      (TypedTLA.sublistsBySize (bkL C.c.prog xs)).map Val.set := by
    simp only [TypedTLA.sublistsBySize, length_bkL, sublistsLen_bk]
    simp [bkL_eq_map, List.map_flatMap, Function.comp_def, bk]
  refine ⟨?_, setElem_mk hs hvt ?_⟩
  · simp only [evalM, ea, Pipeline.IR.canonSet_inc hinc, Pipeline.IR.powersetVals_inc hinc, bk, hbk]
  · exact iinc_of_inc hvt (hbk ▸ Pipeline.IR.inc_sublistsBySize hinc)

/-- **`flatten(s)`** as `bigUnion`. -/
theorem sim_unionAll {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty st el : TyId}
    (ha : Sim C N sc a ta) (he : setElem C (tyOf a) = some st) (hst : setElem C st = some el)
    (hs : setElem C ty = some el) :
    Sim C N sc (.mk (.builtin .unionAll [a]) ty) (.bigUnion ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (b := .unionAll) (fun h => nomatch h)
    (fun _ h => nomatch h) h
  obtain ⟨xss, rfl, ea, va, -⟩ := ha.set (δ := δ) he hR hx
  obtain ⟨xss', parts, hx', hp, rfl⟩ := Pipeline.IR.builtinVals_unionAll h
  cases hx'
  obtain ⟨hf, hm⟩ := flattenSets_bk (p := C.c.prog) hp
  have hv : VTE C.c.prog el parts.flatten := by
    rw [VTE_iff]
    intro y hy
    obtain ⟨q, hq, hyq⟩ := List.mem_flatten.1 hy
    have hset := (VTE_iff.1 va) _ (hm q hq)
    exact (VTE_iff.1 (setElem_vt hst hset).1) y hyq
  obtain ⟨hb, hv', hi⟩ := bk_normSet hv
  refine ⟨?_, setElem_mk hs hv' hi⟩
  simp only [evalM, ea, hf, SpockIR.Val.mkSet, bk, hb]

/-- **`maps(D, R)` as a set**: `setMaps`. -/
theorem sim_setMaps {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty mt kt vt : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (hka : setElem C (tyOf a) = some kt)
    (hvb : setElem C (tyOf b) = some vt) (hs : setElem C ty = some mt)
    (hm : mapTys C mt = some (kt, vt)) :
    Sim C N sc (.mk (.builtin .maps [a, b]) ty) (.setMaps ta tb) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, y, hx, hy, h⟩ := Pipeline.IR.inv_builtin2 (b := .maps) (fun h => nomatch h)
    (fun _ h => nomatch h) h
  obtain ⟨ks, rfl, ea, vka, ika⟩ := ha.set (δ := δ) hka hR hx
  obtain ⟨vs, rfl, eb, vvb, ivb⟩ := hb.set (δ := δ) hvb hR hy
  obtain ⟨ks', vs', h1, h2, rfl⟩ := builtinVals_maps h
  cases h1; cases h2
  have hv : VTE C.c.prog mt ((SpockIR.product (ks.map fun _ => vs)).map
      fun row => SpockIR.Val.map (ks.zip row)) := by
    rw [VTE_iff]
    intro z hz
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hz
    exact mapTys_mk hm (vtm_zip vka fun c hc => (VTE_iff.1 vvb) c
      ((mem_product_rep.1 hrow).2 c hc)) (iincK_zip row ika)
  obtain ⟨hb', hv', hi⟩ := bk_normSet hv
  refine ⟨?_, setElem_mk hs hv' hi⟩
  have hrows : bkL C.c.prog ((SpockIR.product (ks.map fun _ => vs)).map
      fun row => SpockIR.Val.map (ks.zip row)) =
      (TypedTLA.mapRows (bkL C.c.prog ks) (bkL C.c.prog vs)).map Val.map := by
    rw [← mapRows_bk, bkL_eq_map, List.map_map, List.map_map]
    exact List.map_congr_left fun r _ => by simp [bk]
  simp only [evalM, ea, eb, Pipeline.IR.canonSet_inc (inc_bkL vka ika),
    Pipeline.IR.canonSet_inc (inc_bkL vvb ivb), SpockIR.Val.mkSet, bk, hb', hrows,
    TypedTLA.mapsVals]

end Pipeline.Lowering
