import Pipeline.Lowering.SimSeq

/-!
# The lift of `lo..<hi` (F0020, L3)

`elab` writes `lo..<hi` as `Elab.rangeExcl`: `lo..=n-1` when `hi` is a literal `n` above the
least integer, and otherwise `lo..=hi` without `hi`, which needs no subtraction and so cannot
overflow under checked i64. The lift writes the same term (`sim_rangeSetExcl` for the literal,
`sim_rangeExclDiff` otherwise).
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg EvalRes)
open SpockIR (Ctx Env LocalId evalF TyId Program)
open Pipeline.IR (Inc bind_ok pure_ok unsup_ok undef_ok)

variable {C : Cx} {N : Nat} {sc : Scope}

/-- `lo..<hi` as `rangeSet lo hi'`, given that `hi'` is `hi - 1` wherever the IR's range is
defined. -/
theorem sim_rangeSetExcl {a b : SpockIR.Expr} {ta tb' : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta)
    (hdec : ∀ {m fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {lo k : Int} {l : List IVal},
      Rel C N sc ρ env → evalF m C.c fuel env a = .ok (.int lo) →
      evalF m C.c fuel env b = .ok (.int k) → SpockIR.rangeVals lo (k - 1) = .ok l →
      evalM Pipeline.Surface.elabCfg δ ρ tb' = .ok (.int (k - 1)))
    (he : setElem C ty = some el)
    (hel : IsInt C.c.prog el) (hlo : IsInt C.c.prog (tyOf a)) :
    Sim C N sc (.mk (.builtin .rangeSetExcl [a, b]) ty) (.rangeSet ta tb') := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, y, hx, hy, h⟩ :=
    Pipeline.IR.inv_builtin2 (b := .rangeSetExcl) (fun h => nomatch h) (fun _ h => nomatch h) h
  obtain ⟨ea, va⟩ := ha m fuel δ ρ env x hR hx
  obtain ⟨lo, rfl⟩ := int_of_isInt hlo va
  cases y with
  | int k =>
    simp only [SpockIR.builtinVals] at h
    obtain ⟨l, hl, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    have eb := hdec (δ := δ) hR hx hy hl
    have hl' := hl
    unfold SpockIR.rangeVals at hl'
    split at hl'
    · next hlt =>
      cases pure_ok.1 hl'
      exact ⟨by simp [evalM, ea, eb, bk, bkL, Pipeline.IR.makeRangeSet_eq, hlt],
        setElem_mk he trivial List.Pairwise.nil⟩
    · next hlt =>
      split at hl'
      · exact (Pipeline.IR.throw_ok.1 hl').elim
      · cases pure_ok.1 hl'
        refine ⟨?_, setElem_mk he (vte_ints hel _ _) (iinc_ints _ _)⟩
        simp [evalM, ea, eb, bk, bkL_eq_map, Pipeline.IR.makeRangeSet_eq, hlt, Pipeline.IR.ints]
  | _ => simp [SpockIR.builtinVals, unsup_ok] at h

theorem chk_elab_inv {n k : Int} (h : Pipeline.Surface.elabCfg.ints.chk n = .ok (.int k)) :
    k = n ∧ TypedTLA.inI64 n := by
  simp only [Pipeline.Surface.elabCfg, TypedTLA.IntMode.chk] at h
  split at h
  · next hn => cases h; exact ⟨rfl, TypedTLA.inI64b_iff.1 hn⟩
  · cases h

/-- `hi` a literal `n` above the least integer: `hi - 1` is the literal `n - 1`. -/
theorem dec_lit {a b : SpockIR.Expr} {n : Int} (hb : Sim C N sc b (.intLit n))
    (hn : TypedTLA.inI64 (n - 1)) :
    ∀ {m fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {lo k : Int} {l : List IVal},
      Rel C N sc ρ env → evalF m C.c fuel env a = .ok (.int lo) →
      evalF m C.c fuel env b = .ok (.int k) → SpockIR.rangeVals lo (k - 1) = .ok l →
      evalM Pipeline.Surface.elabCfg δ ρ (.intLit (n - 1)) = .ok (.int (k - 1)) := by
  intro m fuel δ ρ env lo k l hR _ hy _
  obtain ⟨eb, -⟩ := hb m fuel δ ρ env _ hR hy
  obtain ⟨rfl, -⟩ := chk_elab_inv (by simpa [evalM, bk] using eb)
  exact chk_elab hn

/-- `lo..=k` without `k` is `lo..=k-1`. -/
theorem makeRangeSet_drop_hi (lo k : Int) :
    TypedTLA.canonSet ((TypedTLA.makeRangeSet lo k).filter fun x => decide (¬ x ∈ [Val.int k])) =
      TypedTLA.makeRangeSet lo (k - 1) := by
  rw [Pipeline.IR.makeRangeSet_eq, Pipeline.IR.makeRangeSet_eq]
  by_cases hk : k < lo
  · have hk' : k - 1 < lo := by omega
    simp only [hk, hk', if_true, List.filter_nil]
    exact Pipeline.IR.canonSet_inc List.Pairwise.nil
  · have hk0 : lo ≤ k := Int.not_lt.mp hk
    have hR : (if k - 1 < lo then [] else Pipeline.IR.ints lo (k - 1 - lo + 1).toNat) =
        Pipeline.IR.ints lo (k - 1 - lo + 1).toNat := by
      split
      · simp [Pipeline.IR.ints, show (k - 1 - lo + 1).toNat = 0 by omega]
      · rfl
    have hm : (k - lo + 1).toNat = (k - 1 - lo + 1).toNat + 1 := by omega
    have hlast : lo + ((k - 1 - lo + 1).toNat : Int) = k := by omega
    simp only [hk, ite_false, hR]
    rw [hm]
    simp only [Pipeline.IR.ints, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.filter_append, hlast]
    have hkeep : ((List.range (k - 1 - lo + 1).toNat).map fun (i : Nat) => Val.int (lo + (i : Int))).filter
        (fun x => decide (¬ x ∈ [Val.int k])) =
        (List.range (k - 1 - lo + 1).toNat).map fun (i : Nat) => Val.int (lo + (i : Int)) := by
      rw [List.filter_eq_self]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      simp only [List.mem_range] at hi
      simp only [List.mem_singleton, Val.int.injEq, decide_eq_true_eq]
      omega
    rw [hkeep]
    simp only [List.filter_cons, List.mem_singleton, not_true_eq_false, decide_false,
      Bool.false_eq_true, ite_false, List.filter_nil, List.append_nil]
    exact Pipeline.IR.canonSet_inc (Pipeline.IR.inc_ints _ _)

/-- **`lo..<hi` as `lo..=hi` without `hi`**, for any `hi`. -/
theorem sim_rangeExclDiff {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : setElem C ty = some el)
    (hel : IsInt C.c.prog el) (hlo : IsInt C.c.prog (tyOf a)) (hhi : IsInt C.c.prog (tyOf b)) :
    Sim C N sc (.mk (.builtin .rangeSetExcl [a, b]) ty)
      (.setDiff (.rangeSet ta tb) (Pipeline.setOf [tb])) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, y, hx, hy, h⟩ :=
    Pipeline.IR.inv_builtin2 (b := .rangeSetExcl) (fun h => nomatch h) (fun _ h => nomatch h) h
  obtain ⟨ea, va⟩ := ha m fuel δ ρ env x hR hx
  obtain ⟨eb, vb⟩ := hb m fuel δ ρ env y hR hy
  obtain ⟨lo, rfl⟩ := int_of_isInt hlo va
  obtain ⟨k, rfl⟩ := int_of_isInt hhi vb
  simp only [SpockIR.builtinVals] at h
  obtain ⟨l, hl, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  have hT : evalM Pipeline.Surface.elabCfg δ ρ (.setDiff (.rangeSet ta tb) (Pipeline.setOf [tb])) =
      .ok (.set (TypedTLA.makeRangeSet lo (k - 1))) := by
    simp only [bk] at ea eb
    have hs : TypedTLA.canonSet [Val.int k] = [Val.int k] :=
      Pipeline.IR.canonSet_inc (List.pairwise_singleton _ _)
    simp only [evalM, Pipeline.setOf, ea, eb, hs, makeRangeSet_drop_hi]
  have hl' := hl
  unfold SpockIR.rangeVals at hl'
  split at hl'
  · next hlt =>
    cases pure_ok.1 hl'
    exact ⟨by rw [hT]; simp [bk, bkL, Pipeline.IR.makeRangeSet_eq, hlt],
      setElem_mk he trivial List.Pairwise.nil⟩
  · next hlt =>
    split at hl'
    · exact (Pipeline.IR.throw_ok.1 hl').elim
    · cases pure_ok.1 hl'
      refine ⟨?_, setElem_mk he (vte_ints hel _ _) (iinc_ints _ _)⟩
      rw [hT]; simp [bk, bkL_eq_map, Pipeline.IR.makeRangeSet_eq, hlt, Pipeline.IR.ints]

/-- Mirror the translator's strict membership test on a lifted integer interval. -/
def liftSetMem (x s : TypedTLA.Expr) : TypedTLA.Expr :=
  match s with
  | .rangeSet lo hi =>
    let v := TypedTLA.Expr.var "__range"
    .letIn "__range" (.pair x (.pair lo hi))
      (.and (.le (.fst (.snd v)) (.fst v)) (.le (.fst v) (.snd (.snd v))))
  | _ => .mem x s

theorem int_mem_interval (x lo hi : Int) :
    Val.int x ∈ TypedTLA.makeRangeSet lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  rw [Pipeline.IR.makeRangeSet_eq]
  split
  · simp; omega
  · simp only [Pipeline.IR.ints, List.mem_map, List.mem_range, Val.int.injEq]
    constructor
    · rintro ⟨i, hi, h⟩; omega
    · intro h; exact ⟨(x - lo).toNat, by omega, by omega⟩

theorem sim_intMem {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : setElem C (tyOf b) = some el)
    (hta : tyOf a = el) (ht : IsBool C ty) (hi : IsInt C.c.prog (tyOf a)) :
    Sim C N sc (.mk (.binary .mem a b) ty) (liftSetMem ta tb) := by
  unfold liftSetMem
  split
  · next l u =>
    intro n fuel δ ρ env w hR h
    obtain ⟨hm, hw⟩ := sim_memSet ha hb he hta ht n fuel δ ρ env w hR h
    obtain ⟨m, x, y, hx, hy, -⟩ := Sim.binary (by decide) (by decide) (by decide) h
    obtain ⟨ex, vx⟩ := ha m fuel δ ρ env x hR hx
    obtain ⟨k, rfl⟩ := int_of_isInt hi vx
    obtain ⟨ey, -⟩ := hb m fuel δ ρ env y hR hy
    refine ⟨?_, hw⟩
    rw [← hm]
    simp only [evalM] at ey
    split at ey
    · next lo hi el eu =>
      simp only [bk] at ex
      by_cases hl : lo ≤ k <;> simp [evalM, ex, el, eu, ValEnv.extend, int_mem_interval, hl]
    · cases ey
  · exact sim_memSet ha hb he hta ht

end Pipeline.Lowering
