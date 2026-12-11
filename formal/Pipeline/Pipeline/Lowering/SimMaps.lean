import Pipeline.Lowering.SimS
import Pipeline.Lowering.AEq

/-!
# A choice of a map (F0020)

`any x in maps(D, R) { s }` chooses a map from `D` to `R`. spock's IR computes the set of all
of them (`SpockIR.builtinVals .maps`) and takes each. When `D` is closed, `elabModel` writes one
choice from `R` per key instead, then builds the map from the empty one (`pickAll`,
`mapChain`). `simS_maps` proves the two have the same successors: a row of choices is a map,
and every map is a row.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var ValEnv evalM evalActionM Action)
open SpockIR (Env LocalId TyId Step stepD semAt Prog)
open Pipeline.IR (NoErr noErr_lift noErr_oneOf Inc IncK Canon CanonL sortVals_inc)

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

theorem vtm_zip {p : SpockIR.Program} {kt vt : TyId} : ∀ {ks row : List IVal}, VTE p kt ks →
    (∀ c ∈ row, VT p vt c) → VTM p kt vt (ks.zip row)
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | k :: ks, c :: row, hk, hc =>
    ⟨⟨(VTE_iff.1 hk) k List.mem_cons_self, hc c List.mem_cons_self⟩,
      vtm_zip (VTE_iff.2 fun x hx => (VTE_iff.1 hk) x (List.mem_cons_of_mem _ hx))
        fun d hd => hc d (List.mem_cons_of_mem _ hd)⟩

theorem canonL_bkE {p : SpockIR.Program} {e : TyId} : ∀ {xs : List IVal}, VTE p e xs → CanonL (bkL p xs)
  | [], _ => trivial
  | x :: xs, h => ⟨canon_bk x ((VTE_iff.1 h) x List.mem_cons_self),
      canonL_bkE (VTE_iff.2 fun y hy => (VTE_iff.1 h) y (List.mem_cons_of_mem _ hy))⟩

/-- The domain `maps(D, R)`, as its two operands and its type. -/
def mapsDom : SpockIR.Domain → Option (SpockIR.Expr × SpockIR.Expr × TyId)
  | .set (.mk (.builtin .maps [dk, dr]) mty) => some (dk, dr, mty)
  | _ => none

theorem mapsDom_some {d : SpockIR.Domain} {dk dr : SpockIR.Expr} {mty : TyId}
    (h : mapsDom d = some (dk, dr, mty)) : d = .set (.mk (.builtin .maps [dk, dr]) mty) := by
  unfold mapsDom at h
  split at h
  · cases h; rfl
  · cases h

/-- The variables of the choices of a map's values, for local `l` at depth `k`. -/
def pickVars (k : Nat) (l : LocalId) (n : Nat) : List Var :=
  (List.range n).map fun i => nm k s!"q{l}.{i}"

/-! ### `elabModel`'s terms -/

/-- `{}[k₁ := p₁]…[kₙ := pₙ]`: the map from the keys `kes` to the variables `ps`. -/
def mapChain (kes : List TypedTLA.Expr) (ps : List Var) : TypedTLA.Expr :=
  (kes.zip ps).foldl (fun m (k, p) => .mapUpdate m k (.var p)) .mapEmpty

/-- One choice from `tr` into each of `ps`, in order, around `a`. -/
def pickAll (tr : TypedTLA.Expr) (ps : List Var) (a : Action) : Action :=
  ps.foldr (fun p acc => .oneOf p tr acc) a

/-- The chain of updates evaluates to the map of the keys' values to the variables'. -/
theorem eval_mapChain {ρ : ValEnv} : ∀ (kes : List TypedTLA.Expr) (ps : List Var)
    (kvs cs : List Val) (acc : TypedTLA.Expr) (es : List (Val × Val)),
    Evals cfgE .empty ρ kes kvs → kes.length = ps.length → cs.length = ps.length →
    (∀ (j : Nat) (p : Var) (c : Val), ps[j]? = some p → cs[j]? = some c → ρ p = some c) →
    evalM cfgE .empty ρ acc = .ok (.map es) → IncK (es ++ kvs.zip cs) →
    evalM cfgE .empty ρ ((kes.zip ps).foldl (fun m (k, p) => .mapUpdate m k (.var p)) acc) =
      .ok (.map (es ++ kvs.zip cs))
  | [], ps, kvs, cs, acc, es, hk, _, _, _, ha, _ => by
    cases kvs with
    | nil => simpa using ha
    | cons => exact hk.elim
  | ke :: kes, [], _, _, _, _, _, hl, _, _, _, _ => by simp at hl
  | ke :: kes, p :: ps, [], _, _, _, hk, _, _, _, _, _ => hk.elim
  | ke :: kes, p :: ps, kv :: kvs, [], _, _, _, _, hl, _, _, _ => by simp at hl
  | ke :: kes, p :: ps, kv :: kvs, c :: cs, acc, es, hk, hl, hcl, hρ, ha, hi => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hcl
    have hp : ρ p = some c := hρ 0 p c rfl rfl
    simp only [List.zip_cons_cons] at hi
    have hsplit := List.pairwise_append.1 hi
    have hlt : ∀ q ∈ es, Val.cmp q.1 kv = .lt := fun q hq =>
      hsplit.2.2 q hq (kv, c) List.mem_cons_self
    have hacc : evalM cfgE .empty ρ (.mapUpdate acc ke (.var p)) = .ok (.map (es ++ [(kv, c)])) := by
      simp only [TypedTLA.evalM, ha, hk.1, hp]
      rw [Pipeline.IR.updateMapEntries_last c hsplit.1 hlt]
    have := eval_mapChain kes ps kvs cs _ _ hk.2 hl hcl
      (fun j q d hq hd => hρ (j + 1) q d hq hd) hacc (by simpa using hi)
    simpa using this

variable {C : Cx} {N : Nat} {sc : Scope} {U : List Var} {κ : Kont} {ty fty : TyId}

/-- **The choices**: `pickAll` from a set `vs` agrees with the rows of choices, when the action
after the choices agrees at each row. `Q` is what the environment keeps through the choices. -/
theorem agree_pickAll {tr : TypedTLA.Expr} {vs : List IVal} {inner : Action} {Q : ValEnv → Prop}
    {P : List Var} (htr : ∀ ρ, Q ρ → evalM cfgE .empty ρ tr = .ok (.set (bkL C.c.prog vs)))
    (hvi : Inc (bkL C.c.prog vs)) (hQ : ∀ ρ p v, p ∈ P → Q ρ → Q (ρ.extend p v)) :
    ∀ (ps : List Var) (ρ : ValEnv) (O : List IVal → IVal → Prop), (∀ p ∈ ps, p ∈ P) → Q ρ →
      (∀ row : List IVal, row.length = ps.length → (∀ c ∈ row, c ∈ vs) →
        Q (extendAll ρ ps (bkL C.c.prog row)) →
        AgreeV C (O row) (evalActionM cfgE (extendAll ρ ps (bkL C.c.prog row)) inner) fty) →
      AgreeV C (fun u => ∃ row : List IVal, row.length = ps.length ∧ (∀ c ∈ row, c ∈ vs) ∧
        O row u) (evalActionM cfgE ρ (pickAll tr ps inner)) fty
  | [], ρ, O, _, hq, h => by
    refine (h [] rfl (by simp) (by simpa [extendAll, bkL] using hq)).congr fun u => ?_
    constructor
    · intro hu; exact ⟨[], rfl, by simp, hu⟩
    · rintro ⟨row, hl, -, hu⟩
      cases row with
      | nil => exact hu
      | cons => simp at hl
  | p :: ps, ρ, O, hP, hq, h => by
    have hp : evalActionM cfgE ρ (pickAll tr (p :: ps) inner) =
        TypedTLA.evalAction.evalOneOfList
          (fun v => evalActionM cfgE (ρ.extend p v) (pickAll tr ps inner)) (bkL C.c.prog vs) := by
      simp [pickAll, TypedTLA.evalActionM, htr ρ hq, sortVals_inc hvi]
    rw [hp]
    refine (agreeV_oneOf (O := fun v u => ∃ row : List IVal, row.length = ps.length ∧
      (∀ c ∈ row, c ∈ vs) ∧ O (v :: row) u) fun v hv => ?_).congr fun u => ?_
    · exact agree_pickAll htr hvi hQ ps (ρ.extend p (bk C.c.prog v)) (fun r => O (v :: r))
        (fun q hq' => hP q (List.mem_cons_of_mem _ hq')) (hQ ρ p _ (hP p List.mem_cons_self) hq)
        fun row hl hrow hqr => by
          have := h (v :: row) (by simp [hl]) (by
            intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact hv
            · exact hrow c hc) (by simpa [extendAll, bkL] using hqr)
          simpa [extendAll, bkL] using this
    · constructor
      · rintro ⟨v, hv, row, hl, hrow, hu⟩
        refine ⟨v :: row, by simp [hl], fun c hc => ?_, hu⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hv
        · exact hrow c hc
      · rintro ⟨row, hl, hrow, hu⟩
        cases row with
        | nil => simp at hl
        | cons v row =>
          exact ⟨v, hrow v List.mem_cons_self, row, by simpa using hl,
            fun c hc => hrow c (List.mem_cons_of_mem _ hc), hu⟩

/-- **A choice of a map from a closed set of keys**, as `elabModel` writes it: the keys `kes`
are the literals of `D`'s value (`tk` is closed), one choice from `R` per key into `ps`, then
the map bound to the local's variable `x`. -/
theorem simS_maps {l : LocalId} {dk dr : SpockIR.Expr} {mty mt kt vt : TyId} {s : Step} {x : Var}
    {tk tr : TypedTLA.Expr} {kvs : List Val} {kes : List TypedTLA.Expr} {ps : List Var}
    {a : Action} (hl : l < N) (hf : freshFor sc l x = true) (hx : x ∉ U)
    (hk : Sim C N sc dk tk) (hr : Sim C N sc dr tr) (hkt : setElem C (tyOf dk) = some kt)
    (hvt : setElem C (tyOf dr) = some vt) (hm : C.c.prog.tys[mt]? = some (.map kt vt))
    (hkc : closedB tk = true) (hkv : evalM cfgE .empty (fun _ => none) tk = .ok (.set kvs))
    (hq : Pipeline.Lowering.qvL kvs = some kes) (hpl : ps.length = kes.length) (hpn : ps.Nodup)
    (hpu : ∀ p ∈ ps, unused sc p = true ∧ p ∉ U ∧ p ≠ x)
    (ha : SimS C N ((l, x, mt) :: sc) U κ ty fty s a) :
    SimS C N sc U κ ty fty (.oneOf l (.set (.mk (.builtin .maps [dk, dr]) mty)) s)
      (pickAll tr ps (.letAct x (mapChain kes ps) a)) := by
  intro Φ KE K n fuel ρ env hG hst hR hΦ hK hne hke
  have hp : stepD (semAt n C.c fuel) env (.oneOf l (.set (.mk (.builtin .maps [dk, dr]) mty)) s) =
      Prog.lift (SpockIR.domainF n C.c fuel env (.set (.mk (.builtin .maps [dk, dr]) mty)))
        fun xs => Prog.oneOf xs fun w => stepD (semAt n C.c fuel) (env.put l w) s := by
    simp only [stepD, semAt]
  rw [hp] at hne hke ⊢
  obtain ⟨xs, hxs, hne⟩ := noErr_lift hne
  rw [hxs, lift_ok] at hke ⊢
  -- the IR's domain
  obtain ⟨m, hm'⟩ := Pipeline.IR.domainF_set_ok hxs
  rw [evalF_ty] at hm'
  obtain ⟨m', x0, y0, hx0, hy0, hb⟩ := Pipeline.IR.inv_builtin2 (b := .maps)
    (fun h => nomatch h) (fun _ h => nomatch h) hm'
  obtain ⟨ks, vs, rfl, rfl, hw⟩ := builtinVals_maps hb
  obtain ⟨ks', hks, ek, vk, ik⟩ := hk.set (δ := ⟨.empty, hG⟩) hkt hR hx0
  cases hks
  obtain ⟨vs', hvs, -, vv, iv⟩ := hr.set (δ := ⟨.empty, hG⟩) hvt hR hy0
  cases hvs
  have hxs' : xs = SpockIR.Val.normSet
      ((SpockIR.product (ks.map fun _ => vs)).map fun row => .map (ks.zip row)) := by
    simpa [SpockIR.Val.mkSet] using hw
  -- every map of a row has the map type
  have hvtm : ∀ row : List IVal, (∀ c ∈ row, c ∈ vs) →
      VT C.c.prog mt (.map (ks.zip row)) := fun row hrow =>
    ⟨kt, vt, hm, vtm_zip vk fun c hc => (VTE_iff.1 vv) c (hrow c hc), iincK_zip row ik⟩
  have hmem : ∀ w, w ∈ xs ↔ ∃ row : List IVal, row.length = ks.length ∧ (∀ c ∈ row, c ∈ vs) ∧
      w = .map (ks.zip row) := by
    intro w
    have hvte : VTE C.c.prog mt
        ((SpockIR.product (ks.map fun _ => vs)).map fun row => .map (ks.zip row)) :=
      VTE_iff.2 fun z hz => by
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hz
        exact hvtm row (mem_product_rep.1 hrow).2
    rw [hxs', SpockIR.Val.mem_normSet (pc_VTE hvte), List.mem_map]
    constructor
    · rintro ⟨row, hrow, rfl⟩; exact ⟨row, (mem_product_rep.1 hrow).1, (mem_product_rep.1 hrow).2, rfl⟩
    · rintro ⟨row, h1, h2, rfl⟩; exact ⟨row, mem_product_rep.2 ⟨h1, h2⟩, rfl⟩
  -- the keys
  have hkvs : kvs = bkL C.c.prog ks := by
    have := eval_closed (c := cfgE) (δ := .empty) (ρ := ρ) hkc
    rw [ek, hkv] at this
    cases this; rfl
  subst hkvs
  have hke' : ∀ ρ' : ValEnv, Evals cfgE .empty ρ' kes (bkL C.c.prog ks) := fun _ =>
    eval_qvL _ (canonL_bkE vk) hq
  have hkl : kes.length = ks.length := by
    have := Pipeline.Lowering.Evals.length (hke' ρ); simpa [bkL_eq_map] using this
  -- the choices
  let Q : ValEnv → Prop := fun ρ' => Rel C N sc ρ' env ∧ Φ ρ'
  have hQ : ∀ ρ' p v, p ∈ ps → Q ρ' → Q (ρ'.extend p v) := fun ρ' p v hp hq =>
    ⟨hq.1.extend (hpu p hp).1 v, hst ρ' p v (hpu p hp).2.1 hq.2⟩
  have htr : ∀ ρ', Q ρ' → evalM cfgE .empty ρ' tr = .ok (.set (bkL C.c.prog vs)) := fun ρ' hq => by
    obtain ⟨_, h, e, -⟩ := hr.set (δ := ⟨.empty, hG⟩) hvt hq.1 hy0
    cases h; exact e
  refine (agree_pickAll htr (inc_bkL vv iv) hQ ps ρ
    (fun row u => ∃ w, Yields (stepD (semAt n C.c fuel) (env.put l (.map (ks.zip row))) s) w ∧
      K w u) (fun p hp => hp) ⟨hR, hΦ⟩ fun row hrl hrow hq => ?_).congr fun u => ?_
  · -- after the choices: the map, then the arm
    have hρ : ∀ (j : Nat) (p : Var) (c : Val), ps[j]? = some p → (bkL C.c.prog row)[j]? = some c →
        extendAll ρ ps (bkL C.c.prog row) p = some c := fun j p c hp hc => by
      rw [extendAll_get hpn (by simp [bkL_eq_map, hrl]) hp, hc]
    have hM : evalM cfgE .empty (extendAll ρ ps (bkL C.c.prog row)) (mapChain kes ps) =
        .ok (bk C.c.prog (.map (ks.zip row))) := by
      have hz : bkP C.c.prog (ks.zip row) = (bkL C.c.prog ks).zip (bkL C.c.prog row) := by
        rw [bkP_eq_map, bkL_eq_map, bkL_eq_map, List.zip_map]; rfl
      have := eval_mapChain kes ps (bkL C.c.prog ks) (bkL C.c.prog row) .mapEmpty []
        (hke' _) (by omega) (by simp [bkL_eq_map, hrl]) hρ rfl
        (by
          have := incK_bkP (vtm_zip (vt := vt) vk fun c hc => (VTE_iff.1 vv) c (hrow c hc))
            (iincK_zip row ik)
          rw [hz] at this; simpa using this)
      rw [List.nil_append, ← hz] at this
      simpa [mapChain, bk] using this
    simp only [TypedTLA.evalActionM, hM]
    have hmr : .map (ks.zip row) ∈ xs := (hmem _).2 ⟨row, by omega, hrow, rfl⟩
    exact ha Φ KE K n fuel _ _ hG hst (hq.1.put hl hf (hvtm row hrow)) (hst _ x _ hx hq.2) hK
      (noErr_oneOf hne hmr) fun w hw => hke w (SpockIR.run_oneOf.2 ⟨_, hmr, hw⟩)
  · -- the rows are the maps
    constructor
    · rintro ⟨row, hrl, hrow, w, hw, hk⟩
      exact ⟨w, SpockIR.run_oneOf.2 ⟨_, (hmem _).2 ⟨row, by omega, hrow, rfl⟩, hw⟩, hk⟩
    · rintro ⟨w, hw, hk⟩
      obtain ⟨v, hv, hw⟩ := SpockIR.run_oneOf.1 hw
      obtain ⟨row, hrl, hrow, rfl⟩ := (hmem v).1 hv
      exact ⟨row, by omega, hrow, w, hw, hk⟩

end Pipeline.Lowering
