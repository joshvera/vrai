import Pipeline.Lowering.Sim

/-!
# The lift of set, map and sequence operations (F0020, L3)

The IR keeps a set as its elements in spock's order and Typed TLA as its elements in its own;
on values of one type the two orders agree under `bk` (`cmp_bk`), so the IR's sorted list of a
set is mapped to Typed TLA's. The lemmas below carry each IR list operation (`normSet`,
`memSorted`, `filter`, `lookup`) over `bk`; the rules then follow the IR evaluator.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg canonSet)
open SpockIR (Ctx Env LocalId evalF evalsF TyId Program)
open Pipeline.IR (Inc IncK evalF_zero bind_ok pure_ok unsup_ok undef_ok)

variable {p : Program}

/-! ### List operations over `bk` -/

theorem mem_bkL {z : Val} {xs : List IVal} : z ∈ bkL p xs ↔ ∃ x ∈ xs, bk p x = z := by
  rw [bkL_eq_map]; exact List.mem_map

/-- Spock's equality test on two values of one type, as equality of the images. -/
theorem cmp_eq_bk {t : TyId} {x y : IVal} (hx : VT p t x) (hy : VT p t y) :
    SpockIR.Val.cmp x y = .eq ↔ bk p x = bk p y := by
  rw [← cmp_bk x y hx hy]; exact Val.cmp_eq_iff _ _

theorem memSorted_bk {e : TyId} {x : IVal} {ys : List IVal} (hx : VT p e x) (hy : VTE p e ys) :
    SpockIR.Val.memSorted x ys = decide (bk p x ∈ bkL p ys) := by
  unfold SpockIR.Val.memSorted
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff, mem_bkL]
  constructor
  · rintro ⟨y, hy', h⟩
    exact ⟨y, hy', ((cmp_eq_bk hx (VTE_iff.1 hy y hy')).1 (by simpa using h)).symm⟩
  · rintro ⟨y, hy', h⟩
    exact ⟨y, hy', by simpa using (cmp_eq_bk hx (VTE_iff.1 hy y hy')).2 h.symm⟩

theorem VTE.sub {e : TyId} {xs ys : List IVal} (h : VTE p e ys) (hs : ∀ x ∈ xs, x ∈ ys) :
    VTE p e xs := VTE_iff.2 fun x hx => VTE_iff.1 h x (hs x hx)

theorem VTE.append {e : TyId} {xs ys : List IVal} (hx : VTE p e xs) (hy : VTE p e ys) :
    VTE p e (xs ++ ys) := VTE_iff.2 fun z hz => by
  rcases List.mem_append.1 hz with h | h
  · exact VTE_iff.1 hx z h
  · exact VTE_iff.1 hy z h

/-- **`normSet` over `bk`**: the IR's set of a list is Typed TLA's `canonSet` of its image. -/
theorem bk_normSet {e : TyId} {ws : List IVal} (h : VTE p e ws) :
    bkL p (SpockIR.Val.normSet ws) = canonSet (bkL p ws) ∧
      VTE p e (SpockIR.Val.normSet ws) ∧ IInc (SpockIR.Val.normSet ws) := by
  have hpc := pc_VTE h
  have hmem : ∀ z, z ∈ SpockIR.Val.normSet ws ↔ z ∈ ws := fun z => SpockIR.Val.mem_normSet hpc
  have hv : VTE p e (SpockIR.Val.normSet ws) := h.sub fun x hx => (hmem x).1 hx
  have hi : IInc (SpockIR.Val.normSet ws) := SpockIR.Val.sorted_normSet hpc
  refine ⟨(Pipeline.IR.canonSet_eq_of (inc_bkL hv hi) fun z => ?_).symm, hv, hi⟩
  simp only [mem_bkL, hmem]

theorem bkL_filter {f : IVal → Bool} {g : Val → Bool} :
    ∀ {xs : List IVal}, (∀ x ∈ xs, f x = g (bk p x)) →
      bkL p (xs.filter f) = (bkL p xs).filter g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, bkL, h x List.mem_cons_self]
    have ih := bkL_filter (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    split <;> simp [bkL, ih]

theorem IInc.filter {xs : List IVal} (f : IVal → Bool) (h : IInc xs) : IInc (xs.filter f) :=
  List.Pairwise.filter f h

/-! ### The rules -/

variable {C : Cx} {N : Nat} {sc : Scope}

/-- The element type of the set type `t`. -/
def setElem (C : Cx) (t : TyId) : Option TyId :=
  match C.c.prog.tys[t]? with
  | some (.set e) => some e
  | _ => none

theorem setElem_vt {t e : TyId} {xs : List IVal} (h : setElem C t = some e)
    (hv : VT C.c.prog t (.set xs)) : VTE C.c.prog e xs ∧ IInc xs := by
  obtain ⟨e', ht, hx, hi⟩ := hv
  simp only [setElem, ht, Option.some.injEq] at h
  exact ⟨h ▸ hx, hi⟩

theorem setElem_mk {t e : TyId} {xs : List IVal} (h : setElem C t = some e)
    (hx : VTE C.c.prog e xs) (hi : IInc xs) : VT C.c.prog t (.set xs) := by
  unfold setElem at h
  split at h
  · next e' ht => simp only [Option.some.injEq] at h; subst h; exact ⟨_, ht, hx, hi⟩
  · cases h

/-- A set operand: a set of the element type `e`. -/
theorem Sim.set {e : SpockIR.Expr} {t : TypedTLA.Expr} {el : TyId} (h : Sim C N sc e t)
    (he : setElem C (tyOf e) = some el) {m fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env}
    {w : IVal} (hR : Rel C N sc ρ env) (hw : evalF m C.c fuel env e = .ok w) :
    ∃ xs, w = .set xs ∧ evalM Pipeline.Surface.elabCfg δ ρ t = .ok (.set (bkL C.c.prog xs)) ∧
      VTE C.c.prog el xs ∧ IInc xs := by
  obtain ⟨e1, v1⟩ := h m fuel δ ρ env w hR hw
  unfold setElem at he
  split at he
  · next el' ht =>
    cases he
    cases w with
    | set xs => obtain ⟨_, h1, hx, hi⟩ := v1; rw [ht] at h1; cases h1; exact ⟨xs, rfl, e1, hx, hi⟩
    | _ => have := shape_VT v1; simp [shapeOf, ht, SpockIR.Val.tagRank] at this
  · cases he

theorem eval_setOf_canon {cfg : Cfg} {δ : FnEnv} {ρ : ValEnv} :
    ∀ {ts : List TypedTLA.Expr} {vs : List Val}, Evals cfg δ ρ ts vs →
      evalM cfg δ ρ (Pipeline.setOf ts) = .ok (.set (canonSet vs))
  | [], [], _ => rfl
  | t :: ts, v :: vs, ⟨h1, h2⟩ => by
    simp only [Pipeline.setOf, evalM, h1, eval_setOf_canon h2]
    congr 2
    exact Pipeline.IR.canonSet_eq_of (Pipeline.IR.inc_canonSet _) fun z => by
      simp [TypedTLA.mem_canonSet]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The types of a list of expressions are all `e`. -/
def allTy (p : Program) (es : List SpockIR.Expr) (e : TyId) : Bool :=
  es.all fun x => tyEqv p tyFuel (tyOf x) e

theorem vte_of_allTy {e : TyId} : ∀ {es : List SpockIR.Expr} {ws : List IVal}, allTy p es e = true →
    VTL p (es.map tyOf) ws → VTE p e ws
  | [], [], _, _ => trivial
  | x :: es, w :: ws, h, hv => by
    have h' : tyEqv p tyFuel (tyOf x) e = true ∧ allTy p es e = true := by simpa [allTy] using h
    exact ⟨VT.eqv _ h'.1 hv.1, vte_of_allTy (es := es) h'.2 hv.2⟩
  | [], _ :: _, _, hv | _ :: _, [], _, hv => hv.elim

theorem sim_setLit {es : List SpockIR.Expr} {ts : List TypedTLA.Expr} {ty el : TyId}
    (hs : SimL C N sc es ts) (he : setElem C ty = some el) (ha : allTy C.c.prog es el = true) :
    Sim C N sc (.mk (.set es) ty) (Pipeline.setOf ts) := by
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
    have hv := vte_of_allTy ha v1
    obtain ⟨hb, hv', hi⟩ := bk_normSet hv
    refine ⟨?_, setElem_mk he hv' hi⟩
    rw [eval_setOf_canon e1]
    simp only [SpockIR.Val.mkSet, bk, hb]

/-- A binary set operator whose operands and result have the set type `ty`. -/
theorem Sim.binarySet {op : SpockIR.BinOp} {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : setElem C ty = some el)
    (hta : tyOf a = ty) (htb : tyOf b = ty) (h1 : op ≠ .and) (h2 : op ≠ .or) (h3 : op ≠ .implies)
    {n fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {w : IVal} (hR : Rel C N sc ρ env)
    (h : evalF n C.c fuel env (.mk (.binary op a b) ty) = .ok w) :
    ∃ xs ys, evalM Pipeline.Surface.elabCfg δ ρ ta = .ok (.set (bkL C.c.prog xs)) ∧
      evalM Pipeline.Surface.elabCfg δ ρ tb = .ok (.set (bkL C.c.prog ys)) ∧
      VTE C.c.prog el xs ∧ IInc xs ∧ VTE C.c.prog el ys ∧ IInc ys ∧
      SpockIR.binaryVals op (.set xs) (.set ys) = .ok w := by
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary h1 h2 h3 h
  obtain ⟨xs, rfl, ex, vx, ix⟩ := ha.set (hta ▸ he) hR hx
  obtain ⟨ys, rfl, ey, vy, iy⟩ := hb.set (δ := δ) (htb ▸ he) hR hy
  exact ⟨xs, ys, ex, ey, vx, ix, vy, iy, h⟩

theorem sim_union {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : setElem C ty = some el)
    (hta : tyOf a = ty) (htb : tyOf b = ty) :
    Sim C N sc (.mk (.binary .union a b) ty) (.setUnion ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨xs, ys, ex, ey, vx, ix, vy, iy, h⟩ :=
    Sim.binarySet (δ := δ) ha hb he hta htb (by decide) (by decide) (by decide) hR h
  obtain ⟨_, _, h1, h2, rfl⟩ := Pipeline.IR.binaryVals_union h
  cases h1; cases h2
  obtain ⟨hb', hv, hi⟩ := bk_normSet (vx.append vy)
  refine ⟨?_, setElem_mk he hv hi⟩
  simp only [evalM, ex, ey, bk, hb', bkL_eq_map, List.map_append]

theorem sim_intersect {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : setElem C ty = some el)
    (hta : tyOf a = ty) (htb : tyOf b = ty) :
    Sim C N sc (.mk (.binary .intersect a b) ty) (.setInter ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨xs, ys, ex, ey, vx, ix, vy, iy, h⟩ :=
    Sim.binarySet (δ := δ) ha hb he hta htb (by decide) (by decide) (by decide) hR h
  obtain ⟨_, _, h1, h2, rfl⟩ := Pipeline.IR.binaryVals_intersect h
  cases h1; cases h2
  have hf : bkL C.c.prog (xs.filter (SpockIR.Val.memSorted · ys)) =
      (bkL C.c.prog xs).filter fun x => decide (x ∈ bkL C.c.prog ys) :=
    bkL_filter fun x hx => memSorted_bk (VTE_iff.1 vx x hx) vy
  have hi : IInc (xs.filter (SpockIR.Val.memSorted · ys)) := ix.filter _
  have hv : VTE C.c.prog el (xs.filter (SpockIR.Val.memSorted · ys)) :=
    vx.sub fun x hx => (List.mem_filter.1 hx).1
  refine ⟨?_, setElem_mk he hv hi⟩
  simp only [evalM, ex, ey, bk]
  rw [← hf, Pipeline.IR.canonSet_inc (inc_bkL hv hi)]

theorem sim_diff {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : setElem C ty = some el)
    (hta : tyOf a = ty) (htb : tyOf b = ty) :
    Sim C N sc (.mk (.binary .diff a b) ty) (.setDiff ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨xs, ys, ex, ey, vx, ix, vy, iy, h⟩ :=
    Sim.binarySet (δ := δ) ha hb he hta htb (by decide) (by decide) (by decide) hR h
  obtain ⟨_, _, h1, h2, rfl⟩ := Pipeline.IR.binaryVals_diff h
  cases h1; cases h2
  have hf : bkL C.c.prog (xs.filter fun v => !SpockIR.Val.memSorted v ys) =
      (bkL C.c.prog xs).filter fun x => decide (x ∉ bkL C.c.prog ys) :=
    bkL_filter fun x hx => by rw [memSorted_bk (VTE_iff.1 vx x hx) vy]; simp
  have hi : IInc (xs.filter fun v => !SpockIR.Val.memSorted v ys) := ix.filter _
  have hv : VTE C.c.prog el (xs.filter fun v => !SpockIR.Val.memSorted v ys) :=
    vx.sub fun x hx => (List.mem_filter.1 hx).1
  refine ⟨?_, setElem_mk he hv hi⟩
  simp only [evalM, ex, ey, bk]
  rw [← hf, Pipeline.IR.canonSet_inc (inc_bkL hv hi)]

/-- `x in s` on a set `s`. -/
theorem sim_memSet {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : setElem C (tyOf b) = some el)
    (hta : tyOf a = el) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .mem a b) ty) (.mem ta tb) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨ex, vx⟩ := ha m fuel δ ρ env x hR hx
  obtain ⟨ys, rfl, ey, vy, iy⟩ := hb.set (δ := δ) he hR hy
  simp only [SpockIR.binaryVals, SpockIR.memOf] at h
  msimp at h
  subst h
  refine ⟨?_, ht⟩
  simp only [evalM, ex, ey, bk, memSorted_bk (hta ▸ vx) vy]

/-- `a <= b` on sets: every element of `a` in `b`, with `b` bound first to `s`. -/
theorem sim_subset {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty el : TyId} {s v : Var}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : setElem C (tyOf a) = some el)
    (htb : tyOf b = tyOf a) (ht : IsBool C ty) (hs : unused sc s = true) (hsv : v ≠ s) :
    Sim C N sc (.mk (.binary .subset a b) ty)
      (.letIn s tb (.forallIn v ta (.mem (.var v) (.var s)))) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨ys, rfl, ey, vy, iy⟩ := hb.set (δ := δ) (htb ▸ he) hR hy
  obtain ⟨xs, rfl, ex, vx, ix⟩ := ha.set (δ := δ) he (hR.extend hs (.set (bkL C.c.prog ys))) hx
  obtain ⟨_, _, h1, h2, rfl⟩ := Pipeline.IR.binaryVals_subset h
  cases h1; cases h2
  refine ⟨?_, ht⟩
  simp only [evalM, ey, ex, bk]
  rw [Pipeline.IR.sortVals_inc (inc_bkL vx ix)]
  have key : ∀ (f : Val → TypedTLA.EvalRes), (∀ u, f u = .ok (.bool (decide (u ∈ bkL C.c.prog ys)))) →
      ∀ (zs : List IVal), (∀ z ∈ zs, VT C.c.prog el z) →
      TypedTLA.evalForallList f (bkL C.c.prog zs) = .ok (.bool (zs.all (SpockIR.Val.memSorted · ys))) := by
    intro f hf zs hz
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      have ih := ih fun u hu => hz u (List.mem_cons_of_mem _ hu)
      simp only [bkL, TypedTLA.evalForallList, hf, List.all_cons,
        memSorted_bk (hz z List.mem_cons_self) vy]
      by_cases hm : bk C.c.prog z ∈ bkL C.c.prog ys
      · simp only [hm, decide_true, Bool.true_and]; exact ih
      · simp [hm]
  exact key _ (fun u => by simp [ValEnv.extend, Ne.symm hsv]) xs (VTE_iff.1 vx)

/-! ### Maps -/

theorem lookup_bk {kt vt : TyId} {x : IVal} (hx : VT p kt x) :
    ∀ {es : List (IVal × IVal)}, VTM p kt vt es →
      TypedTLA.mapLookup (bkP p es) (bk p x) = (SpockIR.Val.lookup x es).map (bk p)
  | [], _ => rfl
  | (k, v) :: es, h => by
    simp only [bkP, TypedTLA.mapLookup, SpockIR.Val.lookup, lookup_bk hx h.2]
    by_cases e : bk p k = bk p x
    · have : (SpockIR.Val.cmp x k == .eq) = true := by
        simpa using (cmp_eq_bk hx h.1.1).2 e.symm
      simp [e, this]
    · have : (SpockIR.Val.cmp x k == .eq) = false := by
        simpa using fun h' => e ((cmp_eq_bk hx h.1.1).1 h').symm
      simp [e, this]

theorem mapDomain_bkP (es : List (IVal × IVal)) :
    TypedTLA.mapDomain (bkP p es) = bkL p (es.map (·.1)) := by
  simp [TypedTLA.mapDomain, bkP_eq_map, bkL_eq_map]

theorem keys_vt {kt vt : TyId} {es : List (IVal × IVal)} (hv : VTM p kt vt es) (hi : IIncK es) :
    VTE p kt (es.map (·.1)) ∧ IInc (es.map (·.1)) :=
  ⟨VTE_iff.2 fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact (VTM_iff.1 hv q hq).1,
   List.pairwise_map.2 hi⟩

theorem mem_keys_bk {kt vt : TyId} {x : IVal} (hx : VT p kt x) {es : List (IVal × IVal)}
    (hv : VTM p kt vt es) :
    (SpockIR.Val.lookup x es).isSome = decide (bk p x ∈ bkL p (es.map (·.1))) := by
  rw [← mapDomain_bkP, ← Option.isSome_map (f := bk p), ← lookup_bk hx hv]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, TypedTLA.mem_mapDomain_iff, Option.isSome_iff_exists]

theorem lookup_mem {k v : IVal} : ∀ {es : List (IVal × IVal)}, SpockIR.Val.lookup k es = some v →
    ∃ q ∈ es, q.2 = v
  | [], h => by simp [SpockIR.Val.lookup] at h
  | q :: es, h => by
    simp only [SpockIR.Val.lookup] at h
    split at h
    · cases h; exact ⟨q, List.mem_cons_self, rfl⟩
    · obtain ⟨r, hr, e⟩ := lookup_mem h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

/-- The key and value types of the map type `t`. -/
def mapTys (C : Cx) (t : TyId) : Option (TyId × TyId) :=
  match C.c.prog.tys[t]? with
  | some (.map k v) => some (k, v)
  | _ => none

theorem mapTys_vt {t kt vt : TyId} {es : List (IVal × IVal)} (h : mapTys C t = some (kt, vt))
    (hv : VT C.c.prog t (.map es)) : VTM C.c.prog kt vt es ∧ IIncK es := by
  obtain ⟨k, v, ht, hx, hi⟩ := hv
  simp only [mapTys, ht, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hx, hi⟩

/-- The key and value types of the map type `t`, as a map type. -/
theorem mapTys_mk {t kt vt : TyId} {es : List (IVal × IVal)} (h : mapTys C t = some (kt, vt))
    (hv : VTM C.c.prog kt vt es) (hi : IIncK es) : VT C.c.prog t (.map es) := by
  unfold mapTys at h
  split at h
  · next k v ht => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                   exact ⟨_, _, ht, hv, hi⟩
  · cases h

/-- A map operand. -/
theorem Sim.map {e : SpockIR.Expr} {t : TypedTLA.Expr} {kt vt : TyId} (h : Sim C N sc e t)
    (he : mapTys C (tyOf e) = some (kt, vt)) {m fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env}
    {w : IVal} (hR : Rel C N sc ρ env) (hw : evalF m C.c fuel env e = .ok w) :
    ∃ es, w = .map es ∧ evalM Pipeline.Surface.elabCfg δ ρ t = .ok (.map (bkP C.c.prog es)) ∧
      VTM C.c.prog kt vt es ∧ IIncK es := by
  obtain ⟨e1, v1⟩ := h m fuel δ ρ env w hR hw
  cases w with
  | map es => exact ⟨es, rfl, e1, mapTys_vt he v1⟩
  | _ =>
    have := shape_VT v1
    unfold mapTys at he
    split at he
    · next k v ht => simp [shapeOf, ht, SpockIR.Val.tagRank] at this
    · cases he

theorem eval_mapDom {cfg : Cfg} {δ : FnEnv} {ρ : ValEnv} {t : TypedTLA.Expr} {kt vt : TyId}
    {es : List (IVal × IVal)} (h : evalM cfg δ ρ t = .ok (.map (bkP p es)))
    (hv : VTM p kt vt es) (hi : IIncK es) :
    evalM cfg δ ρ (.mapDom t) = .ok (.set (bkL p (es.map (·.1)))) := by
  obtain ⟨kv, ki⟩ := keys_vt hv hi
  simp only [evalM, h, mapDomain_bkP, Pipeline.IR.canonSet_inc (inc_bkL kv ki)]

/-- `x in m` on a map `m`: `x` among `m`'s keys. -/
theorem sim_memMap {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty kt vt : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : mapTys C (tyOf b) = some (kt, vt))
    (hta : tyOf a = kt) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .mem a b) ty) (.mem ta (.mapDom tb)) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  obtain ⟨ex, vx⟩ := ha m fuel δ ρ env x hR hx
  obtain ⟨es, rfl, ey, vy, iy⟩ := hb.map (δ := δ) he hR hy
  simp only [SpockIR.binaryVals, SpockIR.memOf] at h
  msimp at h
  subst h
  refine ⟨?_, ht⟩
  rw [evalM, ex, eval_mapDom ey vy iy]
  simp only [bk, mem_keys_bk (hta ▸ vx) vy]

/-- `m[k]` on a map. -/
theorem sim_indexMap {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty kt : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : mapTys C (tyOf a) = some (kt, ty))
    (htb : tyEqv C.c.prog tyFuel (tyOf b) kt = true) :
    Sim C N sc (.mk (.index a b) ty) (.mapIdx ta tb) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, bv, kv, hbv, hkv, h⟩ := Pipeline.IR.inv_index h
  obtain ⟨es, rfl, ea, va, ia⟩ := ha.map (δ := δ) he hR hbv
  obtain ⟨ek, vk⟩ := hb m fuel δ ρ env kv hR hkv
  rcases h with ⟨es', h1, hl⟩ | ⟨xs, i, h1, -, -⟩
  · cases h1
    have := lookup_bk (VT.eqv _ htb vk) va
    rw [hl] at this
    refine ⟨by simp [evalM, ea, ek, this], ?_⟩
    obtain ⟨q, hq, hqv⟩ := lookup_mem hl
    exact hqv ▸ (VTM_iff.1 va q hq).2
  · cases h1

/-- `keys(m)`. -/
theorem sim_keys {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty kt vt : TyId}
    (ha : Sim C N sc a ta) (he : mapTys C (tyOf a) = some (kt, vt)) (ht : setElem C ty = some kt) :
    Sim C N sc (.mk (.builtin .keys [a]) ty) (.mapDom ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (b := .keys) (fun h => nomatch h) (fun _ h => nomatch h) h
  obtain ⟨es, rfl, ea, va, ia⟩ := ha.map (δ := δ) he hR hx
  obtain ⟨_, h1, rfl⟩ := Pipeline.IR.builtinVals_keys h
  cases h1
  obtain ⟨kv, ki⟩ := keys_vt va ia
  exact ⟨eval_mapDom ea va ia, setElem_mk ht kv ki⟩

/-- `has_key(m, k)` as `k in keys(m)`. -/
theorem sim_hasKey {a b : SpockIR.Expr} {ta tb : TypedTLA.Expr} {ty kt vt : TyId}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (he : mapTys C (tyOf a) = some (kt, vt))
    (htb : tyOf b = kt) (ht : IsBool C ty) :
    Sim C N sc (.mk (.builtin .hasKey [a, b]) ty) (.mem tb (.mapDom ta)) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, y, hx, hy, h⟩ := Pipeline.IR.inv_builtin2 (b := .hasKey) (fun h => nomatch h) (fun _ h => nomatch h) h
  obtain ⟨es, rfl, ea, va, ia⟩ := ha.map (δ := δ) he hR hx
  obtain ⟨ey, vy⟩ := hb m fuel δ ρ env y hR hy
  simp only [SpockIR.builtinVals, pure_ok] at h
  subst h
  refine ⟨?_, ht⟩
  rw [evalM, ey, eval_mapDom ea va ia]
  simp only [bk, mem_keys_bk (htb ▸ vy) va]

end Pipeline.Lowering
