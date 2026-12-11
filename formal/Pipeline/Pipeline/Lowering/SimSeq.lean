import Pipeline.Lowering.SimSets

/-!
# The lift of sequence operations (F0020, L3)

A sequence keeps its order on both sides, so `bk` maps it element by element and each IR
sequence built-in is the Typed TLA operator of the same name. Only the error conditions differ in
form: the IR reports an index or a slice out of range as undefined, Typed TLA as an error.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg)
open SpockIR (Ctx Env LocalId evalF evalsF TyId Program)
open Pipeline.IR (evalF_zero bind_ok pure_ok unsup_ok undef_ok)

variable {C : Cx} {N : Nat} {sc : Scope}

/-- The element type of the sequence type `t`. -/
def seqElem (C : Cx) (t : TyId) : Option TyId :=
  match C.c.prog.tys[t]? with
  | some (.seq e) => some e
  | _ => none

theorem seqElem_mk {t e : TyId} {xs : List IVal} (h : seqElem C t = some e)
    (hx : VTE C.c.prog e xs) : VT C.c.prog t (.seq xs) := by
  unfold seqElem at h
  split at h
  · next e' ht => simp only [Option.some.injEq] at h; subst h; exact ⟨_, ht, hx⟩
  · cases h

/-- A sequence operand. -/
theorem Sim.seq {e : SpockIR.Expr} {t : TypedTLA.Expr} {el : TyId} (h : Sim C N sc e t)
    (he : seqElem C (tyOf e) = some el) {m fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env}
    {w : IVal} (hR : Rel C N sc ρ env) (hw : evalF m C.c fuel env e = .ok w) :
    ∃ xs, w = .seq xs ∧ evalM Pipeline.Surface.elabCfg δ ρ t = .ok (.seq (bkL C.c.prog xs)) ∧
      VTE C.c.prog el xs := by
  obtain ⟨e1, v1⟩ := h m fuel δ ρ env w hR hw
  unfold seqElem at he
  split at he
  · next el' ht =>
    cases he
    cases w with
    | seq xs => obtain ⟨_, h1, hx⟩ := v1; rw [ht] at h1; cases h1; exact ⟨xs, rfl, e1, hx⟩
    | _ => have := shape_VT v1; simp [shapeOf, ht, SpockIR.Val.tagRank] at this
  · cases he

/-- A sequence literal `[e₁, …, eₙ]`. -/
theorem sim_seqLit {es : List SpockIR.Expr} {ts : List TypedTLA.Expr} {ty el : TyId}
    (hs : SimL C N sc es ts) (he : seqElem C ty = some el) (ha : allTy C.c.prog es el = true) :
    Sim C N sc (.mk (.seq es) ty) (Pipeline.Surface.Seq.lit ts) := by
  intro n fuel δ ρ env w hR h
  untype h
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨m, hm⟩ := inv_evalsF hws
    obtain ⟨e1, v1⟩ := hs m fuel δ ρ env ws hR hm
    exact ⟨eval_seqLit e1, seqElem_mk he (vte_of_allTy ha v1)⟩

/-- `s[i]` on a sequence. -/
theorem sim_indexSeq {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : seqElem C (tyOf a) = some ty)
    (hti : IsInt C.c.prog (tyOf b)) :
    Sim C N sc (.mk (.index a b) ty) (.seqIdx ta tb) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, bv, kv, hbv, hkv, h⟩ := Pipeline.IR.inv_index h
  obtain ⟨xs, rfl, ea, va⟩ := ha.seq (δ := δ) he hR hbv
  obtain ⟨ek, vk⟩ := hb m fuel δ ρ env kv hR hkv
  rcases h with ⟨_, h1, -⟩ | ⟨xs', i, h1, hi, rfl⟩
  · cases h1
  · cases h1
    obtain ⟨k, rfl⟩ := int_of_isInt hti vk
    simp only [SpockIR.seqPos] at hi
    msimp at hi
    obtain ⟨k', hk', hi⟩ := hi
    cases hk'
    split at hi
    · exact (undef_ok.1 hi).elim
    · next hr =>
      cases pure_ok.1 hi
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt, ge_iff_le,
        Int.not_le] at hr
      have hl : k.toNat < xs.length := by omega
      refine ⟨?_, ?_⟩
      · simp [evalM, ea, ek, bk, hr.1, hl, bkL_eq_map]
      · simp only [List.getElem?_eq_getElem hl, Option.getD_some]
        exact VTE_iff.1 va _ (List.getElem_mem hl)

/-- `len(s)` on a sequence. -/
theorem sim_lenSeq {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (he : seqElem C (tyOf a) = some el) (ht : IsInt C.c.prog ty) :
    Sim C N sc (.mk (.builtin .len [a]) ty) (.seqLen ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (b := .len) (fun h => nomatch h) (fun _ h => nomatch h) h
  obtain ⟨xs, rfl, ea, -⟩ := ha.seq (δ := δ) he hR hx
  simp only [SpockIR.builtinVals, pure_ok] at h
  subst h
  exact ⟨by simp [evalM, ea, bk, length_bkL], ht⟩

/-- `a ++ b` on sequences of the type `ty`. -/
theorem sim_concat {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : seqElem C ty = some el)
    (hta : tyOf a = ty) (htb : tyOf b = ty) :
    Sim C N sc (.mk (.binary .concat a b) ty) (.seqAppend ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨xs, rfl, ex, vx⟩ := ha.seq (δ := δ) (hta ▸ he) hR hx
  obtain ⟨ys, rfl, ey, vy⟩ := hb.seq (δ := δ) (htb ▸ he) hR hy
  simp only [SpockIR.binaryVals] at h
  msimp at h
  obtain ⟨_, h1, _, h2, rfl⟩ := h
  cases h1; cases h2
  exact ⟨by simp [evalM, ex, ey, bk, bkL_eq_map], seqElem_mk he (vx.append vy)⟩

/-- `push(s, x)` as `s ++ [x]`. -/
theorem sim_push {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : seqElem C ty = some el)
    (hta : tyOf a = ty) (htb : tyEqv C.c.prog tyFuel (tyOf b) el = true) :
    Sim C N sc (.mk (.builtin .push [a, b]) ty) (.seqAppend ta (.seqSingle tb)) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, y, hx, hy, h⟩ :=
    Pipeline.IR.inv_builtin2 (b := .push) (fun h => nomatch h) (fun _ h => nomatch h) h
  obtain ⟨xs, rfl, ex, vx⟩ := ha.seq (δ := δ) (hta ▸ he) hR hx
  obtain ⟨ey, vy⟩ := hb m fuel δ ρ env y hR hy
  simp only [SpockIR.builtinVals, pure_ok] at h
  subst h
  exact ⟨by simp [evalM, ex, ey, bk, bkL_eq_map],
    seqElem_mk he (vx.append (show VTE C.c.prog el [y] from ⟨VT.eqv _ htb vy, trivial⟩))⟩

/-- `head(s)`. -/
theorem sim_head {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty : TyId}
    (ha : Sim C N sc a ta) (he : seqElem C (tyOf a) = some ty) :
    Sim C N sc (.mk (.builtin .head [a]) ty) (.head ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (b := .head) (fun h => nomatch h) (fun _ h => nomatch h) h
  obtain ⟨xs, rfl, ea, va⟩ := ha.seq (δ := δ) he hR hx
  cases xs with
  | nil => simp only [SpockIR.builtinVals] at h; exact (undef_ok.1 h).elim
  | cons y ys =>
    simp only [SpockIR.builtinVals, pure_ok] at h
    subst h
    exact ⟨by simp [evalM, ea, bkL], va.1⟩

/-- `tail(s)`. -/
theorem sim_tail {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (he : seqElem C ty = some el) (hta : tyOf a = ty) :
    Sim C N sc (.mk (.builtin .tail [a]) ty) (.tail ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (b := .tail) (fun h => nomatch h) (fun _ h => nomatch h) h
  obtain ⟨xs, rfl, ea, va⟩ := ha.seq (δ := δ) (hta ▸ he) hR hx
  cases xs with
  | nil => simp only [SpockIR.builtinVals] at h; exact (undef_ok.1 h).elim
  | cons y ys =>
    simp only [SpockIR.builtinVals, pure_ok] at h
    subst h
    exact ⟨by simp [evalM, ea, bk, bkL], seqElem_mk he va.2⟩

/-- `slice(s, lo, hi)`. -/
theorem sim_slice {a b d : SpockIR.Expr} {ta tb td : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (hd : Sim C N sc d td)
    (he : seqElem C ty = some el) (hta : tyOf a = ty) (hlo : IsInt C.c.prog (tyOf b))
    (hhi : IsInt C.c.prog (tyOf d)) :
    Sim C N sc (.mk (.builtin .slice [a, b, d]) ty) (.seqSlice ta tb td) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, y, z, hx, hy, hz, h⟩ :=
    Pipeline.IR.inv_builtin3 (b := .slice) (fun h => nomatch h) (fun _ h => nomatch h) h
  obtain ⟨xs, rfl, ea, va⟩ := ha.seq (δ := δ) (hta ▸ he) hR hx
  obtain ⟨eb, vb⟩ := hb m fuel δ ρ env y hR hy
  obtain ⟨ed, vd⟩ := hd m fuel δ ρ env z hR hz
  obtain ⟨lo, rfl⟩ := int_of_isInt hlo vb
  obtain ⟨hi, rfl⟩ := int_of_isInt hhi vd
  simp only [SpockIR.builtinVals] at h
  split at h
  · exact (undef_ok.1 h).elim
  · next hr =>
    simp only [pure_ok] at h
    subst h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hr
    have hs : TypedTLA.sliceVals (bkL C.c.prog xs) lo hi =
        some (bkL C.c.prog ((xs.drop lo.toNat).take (hi - lo).toNat)) := by
      unfold TypedTLA.sliceVals
      split
      · simp [bkL_eq_map, List.map_take, List.map_drop]
      · next hn => rw [length_bkL] at hn; omega
    refine ⟨by simp only [evalM, ea, eb, ed, bk, hs], seqElem_mk he ?_⟩
    exact va.sub fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)

/-! ### Ranges -/

theorem vte_ints {el : TyId} (hi : IsInt C.c.prog el) (lo : Int) (k : Nat) :
    VTE C.c.prog el ((List.range k).map fun (i : Nat) => SpockIR.Val.int (lo + (i : Int))) := by
  induction k generalizing lo with
  | zero => trivial
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨hi, ?_⟩
    have := ih (lo + 1)
    simp only [Function.comp_def]
    have e : (fun x : Nat => SpockIR.Val.int (lo + ((x.succ : Nat) : Int))) =
        fun (i : Nat) => SpockIR.Val.int (lo + 1 + (i : Int)) :=
      funext fun i => by congr 1; omega
    rw [e]; exact this

theorem iinc_ints (lo : Int) (k : Nat) :
    IInc ((List.range k).map fun (i : Nat) => SpockIR.Val.int (lo + (i : Int))) :=
  List.pairwise_map.2 (List.pairwise_lt_range.imp fun {i j} h => by
    have : lo + (i : Int) < lo + (j : Int) := by omega
    simp only [SpockIR.Val.cmp, compare, compareOfLessAndEq, this, ↓reduceIte])

/-- `lo..=hi`. -/
theorem sim_rangeSet {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : setElem C ty = some el)
    (hel : IsInt C.c.prog el) (hlo : IsInt C.c.prog (tyOf a)) (hhi : IsInt C.c.prog (tyOf b)) :
    Sim C N sc (.mk (.builtin .rangeSet [a, b]) ty) (.rangeSet ta tb) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, y, hx, hy, h⟩ :=
    Pipeline.IR.inv_builtin2 (b := .rangeSet) (fun h => nomatch h) (fun _ h => nomatch h) h
  obtain ⟨ea, va⟩ := ha m fuel δ ρ env x hR hx
  obtain ⟨eb, vb⟩ := hb m fuel δ ρ env y hR hy
  obtain ⟨lo, rfl⟩ := int_of_isInt hlo va
  obtain ⟨hi, rfl⟩ := int_of_isInt hhi vb
  simp only [SpockIR.builtinVals] at h
  obtain ⟨l, hl, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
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

end Pipeline.Lowering
