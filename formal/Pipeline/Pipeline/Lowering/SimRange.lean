import Pipeline.Lowering.SimSeq

/-!
# The lift of `lo..<hi` (F0020, L3)

`elab` writes `lo..<hi` as `lo..=hi-1`: `rangeSet lo (hi - 1)`, with `hi - 1` a literal when
`hi` is one (`Elab.decr`). Under checked i64 the subtraction errs at the least integer, where
the IR's `lo..<hi` is empty, so the lift takes the form only where `hi - 1` cannot overflow:
`hi` a literal above the least integer, or `hi` a `len` (at least `0`) with `lo` a small
literal, so that the IR's element limit bounds `hi`.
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

/-- `hi` a `len`, `lo` a literal in `0 ..= 2^62`: `hi - 1` is at least `-1` and, the IR's
range being defined, at most `lo` plus the IR's element limit. -/
theorem dec_len {a b s : SpockIR.Expr} {ti : TyId} {tb : TypedTLA.Expr} {l0 : Int}
    (ha : Sim C N sc a (.intLit l0)) (hb : Sim C N sc b tb) (hbl : b = .mk (.builtin .len [s]) ti)
    (h0 : 0 ≤ l0) (h1 : l0 ≤ 2 ^ 62) :
    ∀ {m fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {lo k : Int} {l : List IVal},
      Rel C N sc ρ env → evalF m C.c fuel env a = .ok (.int lo) →
      evalF m C.c fuel env b = .ok (.int k) → SpockIR.rangeVals lo (k - 1) = .ok l →
      evalM Pipeline.Surface.elabCfg δ ρ (.sub tb (.intLit 1)) = .ok (.int (k - 1)) := by
  intro m fuel δ ρ env lo k l hR hx hy hl
  obtain ⟨ea, -⟩ := ha m fuel δ ρ env _ hR hx
  obtain ⟨rfl, -⟩ := chk_elab_inv (by simpa [evalM, bk] using ea)
  obtain ⟨eb, -⟩ := hb m fuel δ ρ env _ hR hy
  have hk : 0 ≤ k := by
    subst hbl
    rw [evalF_ty] at hy
    obtain ⟨m', x, -, hv⟩ := Pipeline.IR.inv_builtin1 (b := .len) (fun h => nomatch h)
      (fun _ h => nomatch h) hy
    cases x <;> simp [SpockIR.builtinVals, pure_ok, unsup_ok] at hv <;> omega
  have hk' : k - 1 ≤ lo + 2 ^ 24 := by
    unfold SpockIR.rangeVals at hl
    split at hl
    · omega
    · split at hl
      · exact (Pipeline.IR.throw_ok.1 hl).elim
      · next hle => simp [SpockIR.maxElements] at hle; omega
  have c1 := chk_elab (k := 1) (by unfold TypedTLA.inI64; omega)
  have ck := chk_elab (k := k - 1) (by unfold TypedTLA.inI64; omega)
  simp only [evalM, bk] at eb ⊢
  simp [eb, c1, ck]

end Pipeline.Lowering
