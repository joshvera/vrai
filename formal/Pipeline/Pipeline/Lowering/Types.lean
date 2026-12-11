import Pipeline.Lowering.SimSets
import Pipeline.FreeVars

/-!
# The declared types of the state (F0020)

spock checks every reachable state against its declared types (RFD0001): an integer of a
range type within its bounds, a `Nat` not negative, recursively through structs, tuples,
constructors, sets, sequences and maps. `elabModel` states the same check as its first
invariant (`Surface.tyOk`, named `typesName`). `InTy` is the IR's reading of it, the
predicate `Surface.Diff.inTy` decides.

`tyOkT` writes the check as a Typed TLA term in `elabModel`'s shape, over a term `v` for the
value; `none` where no part of the type is checked. `tyOkT_sound`: **at a typed value within
its declared types the term is `true`.** Types it does not write out (variants, sequences)
give no term, so a model whose `elabModel` checks them is not accepted by `modelEq`.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg canonSet sortVals)
open SpockIR (Ctx TyId Program)
open Pipeline.Surface (tupV payloadV injectV)

/-! ### The IR's reading -/

mutual
/-- `v`, of type `t`, is within its declared ranges. -/
def InTy (c : Ctx) (t : TyId) : IVal → Prop
  | .int n => match c.prog.tys[t]? with
    | some (.range lo hi) => match c.consts[lo]?, c.consts[hi]? with
      | some (.int l), some (.int h) => l ≤ n ∧ n ≤ h
      | _, _ => True
    | some .nat => 0 ≤ n
    | _ => True
  | .struct _ vs => match c.prog.tys[t]? with
    | some (.defn d) => match kindOf c.prog d with
      | some (.struct fs) => InTyL c (fs.map (·.ty)) vs
      | _ => True
    | _ => True
  | .ctor _ i vs => match c.prog.tys[t]? with
    | some (.defn d) => match kindOf c.prog d with
      | some (.variant cs) => match cs[i]? with
        | some k => InTyL c (k.fields.map (·.ty)) vs
        | none => True
      | _ => True
    | _ => True
  | .tuple vs => match c.prog.tys[t]? with
    | some (.tuple ts) => InTyL c ts vs
    | _ => True
  | .set vs => match c.prog.tys[t]? with
    | some (.set e) => InTyE c e vs
    | _ => True
  | .seq vs => match c.prog.tys[t]? with
    | some (.seq e) => vs.length < 2 ^ 62 ∧ InTyE c e vs
    | _ => True
  | .map es => match c.prog.tys[t]? with
    | some (.map k w) => InTyM c k w es
    | _ => True
  | _ => True
/-- Each value within its type, in order. -/
def InTyL (c : Ctx) : List TyId → List IVal → Prop
  | t :: ts, v :: vs => InTy c t v ∧ InTyL c ts vs
  | _, _ => True
/-- Every value within the type `e`. -/
def InTyE (c : Ctx) (e : TyId) : List IVal → Prop
  | [] => True
  | v :: vs => InTy c e v ∧ InTyE c e vs
/-- Every key within `k` and every value within `w`. -/
def InTyM (c : Ctx) (k w : TyId) : List (IVal × IVal) → Prop
  | [] => True
  | (a, b) :: es => (InTy c k a ∧ InTy c w b) ∧ InTyM c k w es
end

theorem InTyE_iff {c : Ctx} {e : TyId} : ∀ {vs : List IVal}, InTyE c e vs ↔ ∀ v ∈ vs, InTy c e v
  | [] => by simp [InTyE]
  | v :: vs => by simp [InTyE, InTyE_iff]

theorem InTyM_iff {c : Ctx} {k w : TyId} :
    ∀ {es : List (IVal × IVal)}, InTyM c k w es ↔ ∀ q ∈ es, InTy c k q.1 ∧ InTy c w q.2
  | [] => by simp [InTyM]
  | (a, b) :: es => by simp [InTyM, InTyM_iff]

theorem InTyL.get {c : Ctx} : ∀ {ts : List TyId} {vs : List IVal} {i : Nat} {t : TyId} {v : IVal},
    InTyL c ts vs → ts[i]? = some t → vs[i]? = some v → InTy c t v
  | _ :: _, _ :: _, 0, _, _, h, ht, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv; subst ht; subst hv; exact h.1
  | _ :: _, _ :: _, i + 1, _, _, h, ht, hv => by
    simp only [List.getElem?_cons_succ] at ht hv; exact InTyL.get h.2 ht hv
  | [], _, _, _, _, _, ht, _ => by simp at ht
  | _ :: _, [], _, _, _, _, _, hv => by simp at hv

/-! ### `Option`-valued `mapM` -/

theorem mapM_get {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys → ∀ y ∈ ys, ∃ x ∈ xs, g x = some y
  | [], ys, h, y, hy => by simp at h; subst h; simp at hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hz⟩
    · obtain ⟨x', hx', e⟩ := mapM_get hzs y hy
      exact ⟨x', List.mem_cons_of_mem _ hx', e⟩

theorem mapM_length {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨z, -, zs, hzs, rfl⟩ := h
    simp [mapM_length hzs]

theorem mapM_getElem? {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {x : α}, xs.mapM g = some ys → xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ g x = some y
  | [], _, _, _, _, hx => by simp at hx
  | x :: xs, ys, i, x', h, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx; exact ⟨z, rfl, hz⟩
    | succ i => simp only [List.getElem?_cons_succ] at hx ⊢; exact mapM_getElem? hzs hx

/-! ### The term -/

/-- The bound variable of `tyOkT` at fuel `f`, as `Surface.tyOk` names it. -/
def tyOkVar (f : Nat) : Var := s!"type_ok.{f}"

/-- The checks of the fields `(t, i)` of the `n`-tuple `v`, by `g`. -/
def fieldsOkL (g : TyId → TypedTLA.Expr → Option (Option TypedTLA.Expr)) (n : Nat)
    (v : TypedTLA.Expr) : List (TyId × Nat) → Option (List TypedTLA.Expr)
  | [] => some []
  | (t, i) :: rest => do
    let o ← g t (Pipeline.fld i n v)
    let r ← fieldsOkL g n v rest
    pure (o.toList ++ r)

/-- The checks of the fields `ts` of the tuple `v`, by `g`: their conjunction, if any. -/
def fieldsOk (g : TyId → TypedTLA.Expr → Option (Option TypedTLA.Expr)) (ts : List TyId)
    (v : TypedTLA.Expr) : Option (Option TypedTLA.Expr) := do
  let ps ← fieldsOkL g ts.length v ts.zipIdx
  pure (match ps with
    | [] => none
    | ps => some (Pipeline.ands ps))

/-- **The declared types of `t` checked on `v`**, in `Surface.tyOk`'s shape: `some none` where
nothing is checked, `none` where the lift gives up. -/
def tyOkT (C : Cx) : Nat → TyId → TypedTLA.Expr → Option (Option TypedTLA.Expr)
  | 0, _, _ => none
  | f + 1, t, v =>
    let x := tyOkVar f
    if (Pipeline.free v).contains x then none else
    match C.c.prog.tys[t]? with
    | some (.range lo hi) => match C.c.consts[lo]?, C.c.consts[hi]? with
      | some (.int a), some (.int b) =>
        if TypedTLA.inI64b a && TypedTLA.inI64b b then
          some (some (.mem v (.rangeSet (.intLit a) (.intLit b))))
        else none
      | _, _ => none
    | some (.set e) => do
      let i ← tyOkT C f e (.var x)
      pure (i.map (.forallIn x v ·))
    | some (.map k w) => do
      let pk ← tyOkT C f k (.var x)
      let pw ← tyOkT C f w (.mapIdx v (.var x))
      pure (match [pk, pw].filterMap id with
        | [] => none
        | ps => some (.forallIn x (.mapDom v) (Pipeline.ands ps)))
    | some (.tuple ts) => fieldsOk (tyOkT C f) ts v
    | some (.defn d) => match kindOf C.c.prog d with
      | some (.struct fs) => fieldsOk (tyOkT C f) (fs.map (·.ty)) v
      | some (.variant cs) => do
        -- Per constructor, the checks of its payload's fields, as `Surface.tyOk` writes them.
        let pv := s!"type_ok.p{f}"
        let arms ← cs.mapM fun k => do
          let o ← fieldsOk (tyOkT C f) (k.fields.map (·.ty)) (.var pv)
          pure (match o with
            | none => ("_", TypedTLA.Expr.boolLit true)
            | some b => (pv, b))
        if arms.all (·.1 == "_") then pure none
        else pure (some (Pipeline.Surface.matchChain s!"type_ok.m{f}" v arms))
      | _ => some none
    | some (.seq e) => do
      let i ← tyOkT C f e (.var x)
      pure (i.map (.forallIn x
        (Pipeline.Surface.Seq.elems s!"type_ok.s{f}" s!"type_ok.i{f}" v) ·))
    | some .nat => none
    | _ => some none

/-! ### Values of a type -/

section inv
variable {p : Program} {t : TyId} {x : IVal}

theorem VT.int_inv {lo hi : SpockIR.ConstId} (ht : p.tys[t]? = some (.range lo hi))
    (hx : VT p t x) : ∃ n, x = .int n := by
  cases x <;> simp_all [VT, IsInt]

theorem VT.set_inv {e : TyId} (ht : p.tys[t]? = some (.set e)) (hx : VT p t x) :
    ∃ es, x = .set es ∧ VTE p e es := by
  cases x <;> simp_all [VT, IsInt]

theorem VT.seq_inv {e : TyId} (ht : p.tys[t]? = some (.seq e)) (hx : VT p t x) :
    ∃ es, x = .seq es ∧ VTE p e es := by
  cases x <;> simp_all [VT, IsInt]

theorem VT.map_inv {k w : TyId} (ht : p.tys[t]? = some (.map k w)) (hx : VT p t x) :
    ∃ es, x = .map es ∧ VTM p k w es ∧ IIncK es := by
  cases x <;> simp_all [VT, IsInt]
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := hx; exact h

theorem VT.tuple_inv {ts : List TyId} (ht : p.tys[t]? = some (.tuple ts)) (hx : VT p t x) :
    ∃ es, x = .tuple es ∧ VTL p ts es := by
  cases x <;> simp_all [VT, IsInt]

theorem VT.struct_inv {d : SpockIR.TypeId} {fs : List SpockIR.Field}
    (ht : p.tys[t]? = some (.defn d)) (hk : kindOf p d = some (.struct fs)) (hx : VT p t x) :
    (∃ d' vs, x = .struct d' vs ∧ VTL p (fs.map (·.ty)) vs) ∨ (∃ d' i vs, x = .ctor d' i vs) ∨
      ∃ d' i, x = .atom d' i := by
  cases x with
  | struct d' vs =>
    simp only [VT, ht, Option.some.injEq] at hx
    obtain ⟨hd, flds, hk', hv⟩ := hx
    cases hd
    rw [hk] at hk'; cases hk'
    exact Or.inl ⟨_, _, rfl, hv⟩
  | ctor => exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  | atom => exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  | _ => simp_all [VT, IsInt]

end inv

/-! ### Soundness -/

variable {C : Cx} {cfg : Cfg} {δ : FnEnv}

theorem eval_ands {ρ : ValEnv} : ∀ {ps : List TypedTLA.Expr},
    (∀ q ∈ ps, evalM cfg δ ρ q = .ok (.bool true)) → evalM cfg δ ρ (Pipeline.ands ps) = .ok (.bool true)
  | [], _ => by simp [Pipeline.ands, evalM]
  | [q], h => by simpa [Pipeline.ands] using h
  | q :: r :: ps, h => by
    have hq := h q (by simp)
    have hr := eval_ands (ps := r :: ps) fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    simp only [Pipeline.ands] at hr ⊢
    simp [evalM, hq, hr]

theorem forall_true {f : Val → TypedTLA.EvalRes} : ∀ {xs : List Val},
    (∀ u ∈ xs, f u = .ok (.bool true)) → TypedTLA.evalForallList f xs = .ok (.bool true)
  | [], _ => rfl
  | u :: xs, h => by
    simp only [TypedTLA.evalForallList, h u (by simp)]
    exact forall_true fun u' hu => h u' (List.mem_cons_of_mem _ hu)

theorem mem_rangeSet {n a b : Int} (h1 : a ≤ n) (h2 : n ≤ b) :
    Val.int n ∈ TypedTLA.makeRangeSet a b := by
  have hlt : ¬ b < a := by omega
  rw [Pipeline.IR.makeRangeSet_eq]; simp only [hlt, ↓reduceIte]
  simp only [Pipeline.IR.ints, List.mem_map, List.mem_range]
  exact ⟨(n - a).toNat, by omega, by congr 1; omega⟩

theorem eval_extend_fresh {v : TypedTLA.Expr} {x : Var} {ρ : ValEnv} (u : Val)
    (h : (Pipeline.free v).contains x = false) :
    evalM cfg δ (ρ.extend x u) v = evalM cfg δ ρ v :=
  Pipeline.eval_congr v fun y hy => by
    have : y ≠ x := fun e => by subst e; simp [hy] at h
    simp [ValEnv.extend, this]

theorem fieldsOkL_mem {g : TyId → TypedTLA.Expr → Option (Option TypedTLA.Expr)} {n : Nat}
    {v : TypedTLA.Expr} : ∀ {l : List (TyId × Nat)} {ps : List TypedTLA.Expr},
      fieldsOkL g n v l = some ps → ∀ q ∈ ps, ∃ ti ∈ l, g ti.1 (Pipeline.fld ti.2 n v) = some (some q)
  | [], ps, h, q, hq => by cases h; simp at hq
  | (t, i) :: rest, ps, h, q, hq => by
    simp only [fieldsOkL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨o, ho, r, hr, rfl⟩ := h
    rcases List.mem_append.1 hq with hq | hq
    · cases o with
      | none => simp at hq
      | some o => simp only [Option.toList_some, List.mem_singleton] at hq; subst hq
                  exact ⟨(t, i), by simp, ho⟩
    · obtain ⟨ti, hti, e⟩ := fieldsOkL_mem hr q hq
      exact ⟨ti, List.mem_cons_of_mem _ hti, e⟩

/-- The checks of the fields of a tuple, each sound, are sound together. -/
theorem fieldsOk_sound {g : TyId → TypedTLA.Expr → Option (Option TypedTLA.Expr)}
    {ts : List TyId} {v τ : TypedTLA.Expr} {ρ : ValEnv} {xs : List IVal}
    (hg : ∀ t w τ x, g t w = some (some τ) → VT C.c.prog t x → InTy C.c t x →
      evalM cfg δ ρ w = .ok (bk C.c.prog x) → evalM cfg δ ρ τ = .ok (.bool true))
    (h : fieldsOk g ts v = some (some τ)) (hx : VTL C.c.prog ts xs) (hi : InTyL C.c ts xs)
    (hv : evalM cfg δ ρ v = .ok (tupV (bkL C.c.prog xs))) :
    evalM cfg δ ρ τ = .ok (.bool true) := by
  simp only [fieldsOk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨ps, hps, h⟩ := h
  split at h
  · cases h
  · cases h
    apply eval_ands
    intro q hq
    obtain ⟨⟨t, i⟩, hti, hq⟩ := fieldsOkL_mem hps q hq
    have ht : ts[i]? = some t := List.mk_mem_zipIdx_iff_getElem?.mp hti
    have hl := VTL.length hx
    obtain ⟨x, hxi⟩ : ∃ x, xs[i]? = some x := by
      have : i < xs.length := by
        rw [← hl]; exact (List.getElem?_eq_some_iff.1 ht).1
      exact ⟨_, List.getElem?_eq_getElem this⟩
    refine hg t _ q x hq (VTL.get hx ht hxi) (InTyL.get hi ht hxi) ?_
    exact eval_fld i hv (by rw [length_bkL, hl]) (by simp [bkL_eq_map, hxi])

/-- `v[x]` at a key `x` of the map `v`: one of its values. -/
theorem eval_mapIdx_key {k w : TyId} {es : List (IVal × IVal)} {q0 : IVal × IVal}
    {v : TypedTLA.Expr} {x : Var} {ρ : ValEnv} (hve : VTM C.c.prog k w es) (hq0 : q0 ∈ es)
    (hfree : (Pipeline.free v).contains x = false)
    (hv : evalM cfg δ ρ v = .ok (.map (bkP C.c.prog es))) :
    ∃ q ∈ es, evalM cfg δ (ρ.extend x (bk C.c.prog q0.1)) (.mapIdx v (.var x)) =
      .ok (bk C.c.prog q.2) := by
  have hvk := (VTM_iff.1 hve q0 hq0).1
  have hsome := mem_keys_bk hvk hve
  have hin : bk C.c.prog q0.1 ∈ bkL C.c.prog (es.map (·.1)) :=
    mem_bkL.2 ⟨q0.1, List.mem_map.2 ⟨q0, hq0, rfl⟩, rfl⟩
  rw [decide_eq_true hin, Option.isSome_iff_exists] at hsome
  obtain ⟨y, hy⟩ := hsome
  obtain ⟨q, hq, rfl⟩ := lookup_mem hy
  refine ⟨q, hq, ?_⟩
  simp [evalM, eval_extend_fresh _ hfree, hv, ValEnv.extend, lookup_bk hvk hve, hy]

/-- The arm `i` of `Surface.matchChain` is taken at a value injected at `i`. -/
theorem eval_matchChain {tmp : Var} {r : Val} : ∀ (arms : List (Var × TypedTLA.Expr)) (i : Nat)
    {s : TypedTLA.Expr} {ρ : ValEnv} {p : Val} {x : Var} {b : TypedTLA.Expr},
    evalM cfg δ ρ s = .ok (injectV i arms.length p) → arms[i]? = some (x, b) →
    (∀ ρ' : ValEnv, ρ' x = some p → evalM cfg δ ρ' b = .ok r) →
    evalM cfg δ ρ (Pipeline.Surface.matchChain tmp s arms) = .ok r
  | [], _, _, _, _, _, _, _, ha, _ => by simp at ha
  | [(x0, b0)], 0, s, ρ, p, x, b, hs, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simp only [List.length_singleton, injectV] at hs
    simp only [Pipeline.Surface.matchChain, evalM, hs]
    exact hb _ (by simp [ValEnv.extend])
  | [_], _ + 1, _, _, _, _, _, _, ha, _ => by simp at ha
  | (x0, b0) :: a1 :: rest, 0, s, ρ, p, x, b, hs, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simp only [List.length_cons, injectV] at hs
    simp only [Pipeline.Surface.matchChain, evalM, hs]
    exact hb _ (by simp [ValEnv.extend])
  | (x0, b0) :: a1 :: rest, j + 1, s, ρ, p, x, b, hs, ha, hb => by
    simp only [List.getElem?_cons_succ] at ha
    simp only [List.length_cons, injectV] at hs
    simp only [Pipeline.Surface.matchChain, evalM, hs]
    exact eval_matchChain (a1 :: rest) j (by simp [evalM, ValEnv.extend]) ha hb

theorem fieldsOk_nil {g : TyId → TypedTLA.Expr → Option (Option TypedTLA.Expr)}
    {v τ : TypedTLA.Expr} : fieldsOk g [] v ≠ some (some τ) := by
  simp [fieldsOk, fieldsOkL]

theorem VT.ctor_inv {p : Program} {t : TyId} {x : IVal} {d : SpockIR.TypeId}
    {cs : List SpockIR.Ctor} (ht : p.tys[t]? = some (.defn d))
    (hk : kindOf p d = some (.variant cs)) (hx : VT p t x) :
    ∃ i k vs, x = .ctor d i vs ∧ cs[i]? = some k ∧ VTL p (k.fields.map (·.ty)) vs := by
  cases x with
  | ctor d' i vs =>
    simp only [VT, ht, Option.some.injEq] at hx
    obtain ⟨hd, cs', k, hk', hki, hv⟩ := hx
    cases hd
    rw [hk] at hk'; cases hk'
    exact ⟨i, k, vs, rfl, hki, hv⟩
  | struct d' vs =>
    simp only [VT, ht, Option.some.injEq] at hx
    obtain ⟨hd, _, hk', -⟩ := hx
    cases hd; rw [hk] at hk'; cases hk'
  | atom d' i =>
    simp only [VT, ht, Option.some.injEq] at hx
    obtain ⟨hd, _, hk', -⟩ := hx
    cases hd; rw [hk] at hk'; cases hk'
  | _ => simp_all [VT, IsInt]

theorem tyOk_si_ne (f : Nat) : s!"type_ok.i{f}" ≠ s!"type_ok.s{f}" := by
  intro h
  have := congrArg String.toList h
  simp at this
  revert this; decide

theorem evalCompList_all {fP fB : Val → TypedTLA.EvalRes} {g : Val → Val} : ∀ {xs : List Val},
    (∀ u ∈ xs, fP u = .ok (.bool true) ∧ fB u = .ok (g u)) →
    TypedTLA.evalCompList fP fB xs = some (xs.map g)
  | [], _ => rfl
  | u :: xs, h => by
    obtain ⟨h1, h2⟩ := h u (by simp)
    have ih := evalCompList_all (fP := fP) (fB := fB) (g := g) (xs := xs)
      fun u' hu => h u' (List.mem_cons_of_mem _ hu)
    simp only [TypedTLA.evalCompList, h1, h2, ih, List.map_cons]

/-- The elements of a sequence, as `elabModel` writes them: a set of its elements. -/
theorem eval_seqElems {ρ : ValEnv} {v : TypedTLA.Expr} {sv iv : Var} {ys : List Val}
    (hne : iv ≠ sv) (hv : evalM cfg δ ρ v = .ok (.seq ys)) (hl : ys.length < 2 ^ 62) :
    ∃ zs, evalM cfg δ ρ (Pipeline.Surface.Seq.elems sv iv v) = .ok (.set (canonSet zs)) ∧
      ∀ u ∈ zs, u ∈ ys := by
  have c1 := TypedTLA.IntMode.chk_of cfg.ints (n := 1) (by unfold TypedTLA.inI64; omega)
  let g : Val → Val := fun u => match u with
    | .int i => if h : 0 ≤ i - 1 ∧ (i - 1).toNat < ys.length then ys[(i - 1).toNat] else u
    | _ => u
  have hall : ∀ u ∈ TypedTLA.makeRangeSet 1 (ys.length : Int),
      (fun _ => evalM cfg δ ((ρ.extend sv (.seq ys)).extend iv u) (.boolLit true)) u =
        .ok (.bool true) ∧
      (fun u => evalM cfg δ ((ρ.extend sv (.seq ys)).extend iv u)
        (Pipeline.Surface.Seq.idx (.var sv) (.sub (.var iv) (.intLit 1)))) u = .ok (g u) := by
    intro u hu
    rw [Pipeline.IR.makeRangeSet_eq] at hu
    split at hu
    · simp at hu
    · simp only [Pipeline.IR.ints, List.mem_map, List.mem_range] at hu
      obtain ⟨i, hi, rfl⟩ := hu
      have hb : i < ys.length := by omega
      refine ⟨by simp [evalM], ?_⟩
      have hne' : sv ≠ iv := Ne.symm hne
      have ci := TypedTLA.IntMode.chk_of cfg.ints (n := 1 + (i : Int) - 1)
        (by unfold TypedTLA.inI64; omega)
      have hb' : 1 ≤ 1 + (i : Int) ∧ (1 + (i : Int)).toNat - 1 < ys.length := by omega
      simp [evalM, Pipeline.Surface.Seq.idx, ValEnv.extend, hne', g, ci, c1, hb']
  refine ⟨(TypedTLA.makeRangeSet 1 (ys.length : Int)).map g, ?_, ?_⟩
  · simp only [Pipeline.Surface.Seq.elems, Pipeline.Surface.Seq.len, evalM, hv]
    simp only [ValEnv.extend, ↓reduceIte, c1]
    rw [evalCompList_all (fP := fun _ => .ok (.bool true)) fun u hu => ⟨rfl, (hall u hu).2⟩]
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    rw [Pipeline.IR.makeRangeSet_eq] at hw
    split at hw
    · simp at hw
    · simp only [Pipeline.IR.ints, List.mem_map, List.mem_range] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      have hb : 0 ≤ (1 : Int) + i - 1 ∧ ((1 : Int) + i - 1).toNat < ys.length := by omega
      simp only [g, hb, and_self, ↓reduceDIte]
      exact List.getElem_mem _


/-- **Soundness**: at a value of type `t` within its declared types, the check is `true`. -/
theorem tyOkT_sound : ∀ (f : Nat) {t : TyId} {v τ : TypedTLA.Expr} {x : IVal} {ρ : ValEnv},
    tyOkT C f t v = some (some τ) → VT C.c.prog t x → InTy C.c t x →
    evalM cfg δ ρ v = .ok (bk C.c.prog x) → evalM cfg δ ρ τ = .ok (.bool true)
  | 0, _, _, _, _, _, h, _, _, _ => by cases h
  | f + 1, t, v, τ, x, ρ, h, hx, hi, hv => by
    simp only [tyOkT] at h
    by_cases hfree : (Pipeline.free v).contains (tyOkVar f) = true
    · simp only [hfree, ↓reduceIte, reduceCtorEq] at h
    · simp only [hfree, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.not_eq_true] at hfree
      split at h
      · -- a range
        next lo hi ht =>
        split at h
        · next a b ha hb =>
          split at h
          · next hab =>
            cases h
            simp only [Bool.and_eq_true, TypedTLA.inI64b_iff] at hab
            obtain ⟨n, rfl⟩ := VT.int_inv ht hx
            simp only [InTy, ht, ha, hb] at hi
            simp [evalM, hv, TypedTLA.IntMode.chk_of _ hab.1, TypedTLA.IntMode.chk_of _ hab.2, bk,
              mem_rangeSet hi.1 hi.2]
          · cases h
        · cases h
      · -- a set
        next e ht =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨i, hi', h⟩ := h
        cases i with
        | none => cases h
        | some body =>
        cases h
        obtain ⟨es, rfl, hve⟩ := VT.set_inv ht hx
        simp only [InTy, ht] at hi
        simp only [evalM, hv, bk]
        apply forall_true
        intro u hu
        obtain ⟨y, hy, rfl⟩ := mem_bkL.1 (TypedTLA.mem_sortVals.1 hu)
        exact tyOkT_sound f hi' (VTE_iff.1 hve y hy) (InTyE_iff.1 hi y hy)
          (by simp [evalM, ValEnv.extend])
      · -- a map
        next k w ht =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨pk, hpk, pw, hpw, h⟩ := h
        split at h
        · cases h
        · next ps _ =>
          cases h
          obtain ⟨es, rfl, hve, -⟩ := VT.map_inv ht hx
          simp only [InTy, ht] at hi
          simp only [evalM, hv, bk]
          apply forall_true
          intro u hu
          rw [TypedTLA.mem_sortVals, TypedTLA.mem_canonSet, mapDomain_bkP] at hu
          obtain ⟨k0, hk0, rfl⟩ := mem_bkL.1 hu
          obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hk0
          have hvq := (VTM_iff.1 hve q0 hq0)
          have hiq := (InTyM_iff.1 hi q0 hq0)
          apply eval_ands
          intro r hr
          simp only [List.filterMap_cons, List.filterMap_nil, id] at hr
          have hxv : evalM cfg δ (ρ.extend (tyOkVar f) (bk C.c.prog q0.1)) (.var (tyOkVar f)) =
              .ok (bk C.c.prog q0.1) := by simp [evalM, ValEnv.extend]
          cases pk with
          | some a =>
            cases pw with
            | some b =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact tyOkT_sound f hpk hvq.1 hiq.1 hxv
              · obtain ⟨q, hq, e⟩ := eval_mapIdx_key hve hq0 hfree (by simpa [bk] using hv)
                exact tyOkT_sound f hpw (VTM_iff.1 hve q hq).2 (InTyM_iff.1 hi q hq).2 e
            | none =>
              simp only [List.mem_singleton] at hr; subst hr
              exact tyOkT_sound f hpk hvq.1 hiq.1 hxv
          | none =>
            cases pw with
            | some b =>
              simp only [List.mem_singleton] at hr; subst hr
              obtain ⟨q, hq, e⟩ := eval_mapIdx_key hve hq0 hfree (by simpa [bk] using hv)
              exact tyOkT_sound f hpw (VTM_iff.1 hve q hq).2 (InTyM_iff.1 hi q hq).2 e
            | none => simp at hr
      · -- a tuple
        next ts ht =>
        obtain ⟨es, rfl, hve⟩ := VT.tuple_inv ht hx
        simp only [InTy, ht] at hi
        exact fieldsOk_sound (fun t w τ x h hx hi hw => tyOkT_sound f h hx hi hw) h hve hi
          (by simpa [bk] using hv)
      · -- a struct, or a type with no checks
        next d ht =>
        split at h
        · next fs hk =>
          rcases VT.struct_inv ht hk hx with ⟨d', vs, rfl, hve⟩ | ⟨d', i, vs, rfl⟩ | ⟨d', i, rfl⟩
          · simp only [InTy, ht, hk] at hi
            exact fieldsOk_sound (fun t w τ x h hx hi hw => tyOkT_sound f h hx hi hw) h hve hi
              (by simpa [bk] using hv)
          · obtain ⟨rfl, cs, hk', -⟩ := (by simpa [VT, ht] using hx :
              d = d' ∧ ∃ cs, kindOf C.c.prog d' = some (.variant cs) ∧ _)
            rw [hk] at hk'; cases hk'
          · obtain ⟨rfl, ns, hk', -⟩ := (by simpa [VT, ht] using hx :
              d = d' ∧ ∃ ns, kindOf C.c.prog d' = some (.atoms ns) ∧ _)
            rw [hk] at hk'; cases hk'
        · next cs hk =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨arms, harms, h⟩ := h
          split at h
          · cases h
          · simp only [Option.pure_def, Option.some.injEq] at h
            subst h
            obtain ⟨i, k, vs, rfl, hki, hve⟩ := VT.ctor_inv ht hk hx
            simp only [InTy, ht, hk, hki] at hi
            have hlen : arms.length = cs.length := mapM_length harms
            obtain ⟨xb, hxb, hk2⟩ : ∃ xb, arms[i]? = some xb ∧
                ∃ o, fieldsOk (tyOkT C f) (k.fields.map (·.ty)) (.var s!"type_ok.p{f}") = some o ∧
                  xb = (match o with
                    | none => ("_", TypedTLA.Expr.boolLit true)
                    | some b => (s!"type_ok.p{f}", b)) := by
              obtain ⟨xb, hxb, e⟩ := mapM_getElem? harms hki
              simp only [Option.bind_eq_some_iff, Option.pure_def,
                Option.some.injEq] at e
              obtain ⟨o, ho, e⟩ := e
              exact ⟨xb, hxb, o, ho, e.symm⟩
            obtain ⟨o, ho, rfl⟩ := hk2
            have hs : evalM cfg δ ρ v = .ok (injectV i arms.length (payloadV (bkL C.c.prog vs))) := by
              rw [hlen]; simpa [bk, nCtors, hk] using hv
            cases o with
            | none => exact eval_matchChain arms i hs hxb fun _ _ => by simp [evalM]
            | some b =>
              refine eval_matchChain arms i hs hxb fun ρ' hρ' => ?_
              cases vs with
              | nil =>
                have := VTL.length hve
                simp only [List.length_map, List.length_nil, List.length_eq_zero_iff] at this
                rw [this] at ho
                exact absurd ho fieldsOk_nil
              | cons y ys =>
                exact fieldsOk_sound (fun t w τ x h hx hi hw => tyOkT_sound f h hx hi hw) ho hve hi
                  (by simp only [evalM, hρ', bkL, payloadV])
        · cases h
      · -- a sequence
        next e ht =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨i, hi', h⟩ := h
        cases i with
        | none => cases h
        | some body =>
        cases h
        obtain ⟨es, rfl, hve⟩ := VT.seq_inv ht hx
        simp only [InTy, ht] at hi
        obtain ⟨hlen, hi⟩ := hi
        obtain ⟨zs, hz, hzm⟩ := eval_seqElems (tyOk_si_ne f) (by simpa [bk] using hv)
          (by rw [length_bkL]; exact hlen)
        simp only [evalM, hz]
        apply forall_true
        intro u hu
        obtain ⟨y, hy, rfl⟩ := mem_bkL.1 (hzm u (TypedTLA.mem_canonSet.1 (TypedTLA.mem_sortVals.1 hu)))
        exact tyOkT_sound f hi' (VTE_iff.1 hve y hy) (InTyE_iff.1 hi y hy)
          (by simp [evalM, ValEnv.extend])
      · cases h
      · cases h

end Pipeline.Lowering
