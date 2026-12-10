import Pipeline.Lowering.SimSets

/-!
# The lift of `min` and `max` (F0020, L3)

`elab` writes the least element of a set `s` of integers as
`choose x \in s : \A y \in s : x <= y` (the greatest with `y <= x`), with `s` bound once by a
`let` unless it is a variable. The IR's `min` is the first element of the set's sorted
elements, `max` the last. In a strictly increasing list of integers the one element below
(above) all others is the first (last), and `choose` over sorted elements finds it.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg EvalRes evalForallList evalChooseSorted)
open SpockIR (Ctx Env LocalId evalF TyId Program)
open Pipeline.IR (Inc bind_ok pure_ok unsup_ok undef_ok)

/-- The binders of `minMaxE`; no IR local lifts to these names. -/
def mmX : Var := "min.x"
def mmY : Var := "min.y"
def mmS : Var := "min.s"

/-- `choose x \in sv : \A y \in sv : x <= y` (`y <= x` for the greatest). -/
def minMaxBody (mx : Bool) (sv : TypedTLA.Expr) : TypedTLA.Expr :=
  .choose mmX sv (.forallIn mmY sv (if mx then .le (.var mmY) (.var mmX) else .le (.var mmX) (.var mmY)))

/-- The least (`mx = false`) or greatest element of the set `ta`, as `elab` writes it. -/
def minMaxE (mx : Bool) : TypedTLA.Expr → TypedTLA.Expr
  | .var v => minMaxBody mx (.var v)
  | ta => .letIn mmS ta (minMaxBody mx (.var mmS))

/-- The set is not read through a name the body binds. -/
def minMaxOk : TypedTLA.Expr → Bool
  | .var v => v != mmX && v != mmY
  | _ => true

/-! ### Lists -/

theorem forall_bool {f : Val → EvalRes} {q : Val → Bool} : ∀ {L : List Val},
    (∀ v ∈ L, f v = .ok (.bool (q v))) → evalForallList f L = .ok (.bool (L.all q))
  | [], _ => rfl
  | v :: L, h => by
    have ih := forall_bool (L := L) fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [evalForallList, h v List.mem_cons_self, List.all_cons]
    cases q v <;> simp [ih]

theorem choose_bool {f : Val → EvalRes} {q : Val → Bool} : ∀ {L : List Val} {a : Val},
    (∀ v ∈ L, f v = .ok (.bool (q v))) → L.find? q = some a → evalChooseSorted f L = .ok a
  | [], _, _, h => by simp at h
  | v :: L, a, h, hf => by
    simp only [evalChooseSorted, h v List.mem_cons_self]
    simp only [List.find?_cons] at hf
    cases hq : q v
    · simp only [hq] at hf ⊢
      exact choose_bool (fun u hu => h u (List.mem_cons_of_mem _ hu)) hf
    · simp only [hq, Option.some.injEq] at hf ⊢
      rw [hf]

theorem find_unique {α : Type} {p : α → Bool} {l : List α} {z : α} (hz : z ∈ l)
    (hp : ∀ a ∈ l, p a = true ↔ a = z) : l.find? p = some z := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨z, hz, (hp z hz).2 rfl⟩)
  rw [hr, (hp r (List.mem_of_find?_eq_some hr)).1 (List.find?_some hr)]

/-- `a <= b` on integer values. -/
def leB : Val → Val → Bool
  | .int a, .int b => decide (a ≤ b)
  | _, _ => false

/-- The extremal element of a strictly increasing list of integers. -/
theorem extremal {zs : List Int} (hs : zs.Pairwise (· < ·)) (mx : Bool) {z : Int}
    (hz : (if mx then zs.getLast? else zs.head?) = some z) :
    z ∈ zs ∧ ∀ a ∈ zs, ((zs.map Val.int).all fun u =>
      if mx then leB u (.int a) else leB (.int a) u) = true ↔ a = z := by
  have key : ∀ a ∈ zs, (∀ b ∈ zs, (if mx then b ≤ a else a ≤ b)) ↔ a = z := by
    cases mx with
    | false =>
      cases zs with
      | nil => simp at hz
      | cons z0 zs =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.some.injEq] at hz
        subst hz
        have hs := List.pairwise_cons.1 hs
        intro a ha
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases List.mem_cons.1 ha with rfl | ha
          · rfl
          · exact absurd (h z0 List.mem_cons_self) (Int.not_le.2 (hs.1 a ha))
        · subst h
          intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact Int.le_refl _
          · exact Int.le_of_lt (hs.1 b hb)
    | true =>
      simp only [↓reduceIte] at hz
      have hne : zs ≠ [] := by rintro rfl; simp at hz
      have hl := List.getLast?_eq_some_getLast hne
      rw [hl, Option.some.injEq] at hz
      subst hz
      have hsplit := (List.dropLast_concat_getLast hne).symm
      have hlt : ∀ b ∈ zs.dropLast, b < zs.getLast hne := by
        have := hs
        rw [hsplit] at this
        intro b hb
        exact (List.pairwise_append.1 this).2.2 b hb _ (List.mem_singleton_self _)
      intro a ha
      have ha' : a ∈ zs.dropLast ++ [zs.getLast hne] := hsplit ▸ ha
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases List.mem_append.1 ha' with ha' | ha'
        · exact absurd (h _ (List.getLast_mem hne)) (Int.not_le.2 (hlt a ha'))
        · simpa using ha'
      · subst h
        intro b hb
        have hb' : b ∈ zs.dropLast ++ [zs.getLast hne] := hsplit ▸ hb
        rcases List.mem_append.1 hb' with hb' | hb'
        · exact Int.le_of_lt (hlt b hb')
        · simp at hb'; rw [hb']; exact Int.le_refl _
  refine ⟨?_, fun a ha => ?_⟩
  · cases mx
    · exact List.mem_of_head? (by simpa using hz)
    · exact List.mem_of_getLast? (by simpa using hz)
  · rw [← key a ha, List.all_map]
    cases mx <;> simp [leB, Function.comp_def]

/-! ### The simulation -/

variable {C : Cx} {N : Nat} {sc : Scope}

theorem ints_of_vte {el : TyId} (hi : IsInt C.c.prog el) : ∀ {xs : List IVal},
    VTE C.c.prog el xs → ∃ zs : List Int, xs = zs.map SpockIR.Val.int
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨k, rfl⟩ := int_of_isInt hi h.1
    obtain ⟨zs, rfl⟩ := ints_of_vte hi h.2
    exact ⟨k :: zs, rfl⟩

theorem bkL_ints {p : Program} : ∀ zs : List Int,
    bkL p (zs.map SpockIR.Val.int) = zs.map Val.int
  | [] => rfl
  | z :: zs => by simp [bkL, bk, bkL_ints zs]

theorem inc_ints {zs : List Int} (h : Inc (zs.map Val.int)) : zs.Pairwise (· < ·) := by
  rw [Inc, List.pairwise_map] at h
  exact h.imp fun {a b} hab => Int.compare_eq_lt.1 (by simpa [Val.cmp] using hab)

theorem eval_minMaxBody {mx : Bool} {δ : FnEnv} {ρ : ValEnv} {sv : TypedTLA.Expr}
    {zs : List Int} {z : Int} (hs : zs.Pairwise (· < ·))
    (hz : (if mx then zs.getLast? else zs.head?) = some z)
    (h0 : evalM Pipeline.Surface.elabCfg δ ρ sv = .ok (.set (zs.map Val.int)))
    (h1 : ∀ v, evalM Pipeline.Surface.elabCfg δ (ρ.extend mmX v) sv = .ok (.set (zs.map Val.int))) :
    evalM Pipeline.Surface.elabCfg δ ρ (minMaxBody mx sv) = .ok (.int z) := by
  have hinc : Inc (zs.map Val.int) := by
    rw [Inc, List.pairwise_map]; exact hs.imp fun {a b} hab => by simpa [Val.cmp] using Int.compare_eq_lt.2 hab
  obtain ⟨hmem, hp⟩ := extremal hs mx hz
  simp only [minMaxBody, evalM, h0, Pipeline.IR.sortVals_inc hinc]
  refine choose_bool (q := fun v => (zs.map Val.int).all fun u =>
    if mx then leB u v else leB v u) (fun v hv => ?_) ?_
  · simp only [evalM, h1 v, Pipeline.IR.sortVals_inc hinc]
    refine forall_bool fun u hu => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hu
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
    cases mx <;> simp [evalM, ValEnv.extend, mmX, mmY, leB]
  · rw [List.find?_map]
    rw [find_unique hmem (p := (fun v => (zs.map Val.int).all fun u =>
      if mx then leB u v else leB v u) ∘ Val.int) fun a ha => hp a ha]
    rfl

theorem eval_minMaxE {mx : Bool} {δ : FnEnv} {ρ : ValEnv} {ta : TypedTLA.Expr}
    {zs : List Int} {z : Int} (hs : zs.Pairwise (· < ·))
    (hz : (if mx then zs.getLast? else zs.head?) = some z)
    (ea : evalM Pipeline.Surface.elabCfg δ ρ ta = .ok (.set (zs.map Val.int)))
    (hok : minMaxOk ta = true) :
    evalM Pipeline.Surface.elabCfg δ ρ (minMaxE mx ta) = .ok (.int z) := by
  unfold minMaxE
  split
  · next v =>
    simp only [minMaxOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    exact eval_minMaxBody hs hz ea fun u => by simpa [evalM, ValEnv.extend, hok.1] using ea
  · simp only [evalM, ea]
    exact eval_minMaxBody (ρ := ρ.extend mmS _) hs hz (by simp [evalM, ValEnv.extend])
      fun u => by simp [evalM, ValEnv.extend, mmX, mmS]

/-- **`min` and `max` of a set of integers**, as `elab` writes them. -/
theorem sim_minMax {mx : Bool} {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (he : setElem C (tyOf a) = some el) (hi : isIntB C.c.prog el = true)
    (ht : tyEqv C.c.prog tyFuel el ty = true) (hok : minMaxOk ta = true) :
    Sim C N sc (.mk (.builtin (if mx then .max else .min) [a]) ty) (minMaxE mx ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (by cases mx <;> nofun)
    (fun _ => by cases mx <;> nofun) h
  obtain ⟨xs, rfl, ea, va, ia⟩ := ha.set (δ := δ) he hR hx
  obtain ⟨zs, rfl⟩ := ints_of_vte (isInt_of hi) va
  rw [bkL_ints] at ea
  have hs := inc_ints (by simpa [bkL_ints] using inc_bkL va ia)
  -- the IR's answer
  obtain ⟨z, hz, rfl⟩ : ∃ z, (if mx then zs.getLast? else zs.head?) = some z ∧
      w = SpockIR.Val.int z := by
    cases mx
    · cases zs with
      | nil => simp [SpockIR.builtinVals, undef_ok] at h
      | cons z zs => simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons,
          SpockIR.builtinVals, pure_ok] at h; exact ⟨z, rfl, h.symm⟩
    · simp only [↓reduceIte, SpockIR.builtinVals, List.getLast?_map] at h
      cases hl : zs.getLast? with
      | none => simp [hl, undef_ok] at h
      | some z => simp only [hl, Option.map_some, pure_ok] at h; exact ⟨z, rfl, h.symm⟩
  have hw : VT C.c.prog el (.int z) := by
    have hm : z ∈ zs := (extremal hs mx hz).1
    exact (VTE_iff.1 va) _ (List.mem_map_of_mem hm)
  refine ⟨?_, VT.eqv _ ht hw⟩
  simp only [bk]
  exact eval_minMaxE hs hz ea hok

end Pipeline.Lowering
