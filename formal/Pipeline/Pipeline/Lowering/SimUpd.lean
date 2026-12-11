import Pipeline.Lowering.SimSets
import Pipeline.FreeVars

/-!
# The lift of updates (F0020, L3)

An IR `update base [(path, value), …]` writes each value at its path, in order. `elab` writes a
struct update as one tuple of the fields (an untouched field read from the base, bound once
when the base is not a variable) and a map update as `mapUpdate`. The lift `liftU` follows it:

* updates whose paths all start with a field are gathered by field, each field's own updates
  lifted on that field (`updsO_struct`: they touch no other field);
* an update at a map key is `mapUpdate cur k v`, the inner path lifted on `mapIdx cur k`, and
  the updates after it lifted on the result;
* a whole-value update (empty path) is its value, the later updates lifted on it.

Updates at a sequence index and at a tuple component are not lifted.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv EvalRes evalM Cfg updateMapEntries)
open SpockIR (Ctx Env LocalId evalF evalsF TyId Program M PathStep PathV updatePath)
open SpockIR (unsup)
open Pipeline.IR (evalF_zero bind_ok pure_ok unsup_ok undef_ok throw_ok)

/-! ### The IR's update loop -/

/-- A path step's value. -/
def stepV (ev : SpockIR.Expr → M IVal) : PathStep → M PathV
  | .field i => pure (.field i)
  | .component i => pure (.component i)
  | .index k => do return .index (← ev k)

/-- The updates written in order on `cur`: `none` for a value that is not there (a map key not
yet in the map), which only a whole-value update may start from. -/
def updsO (ev : SpockIR.Expr → M IVal) : List (List PathStep × SpockIR.Expr) → Option IVal →
    M IVal
  | [], some x => pure x
  | [], none => unsup "an update of a missing value"
  | ([], v) :: rest, _ => do updsO ev rest (some (← ev v))
  | (s :: p, v) :: rest, some cur => do
    let pv ← (s :: p).mapM (stepV ev)
    let nv ← ev v
    updsO ev rest (some (← updatePath pv cur nv))
  | (_ :: _, _) :: _, none => unsup "an update inside a missing value"

theorem forIn_upds (ev : SpockIR.Expr → M IVal) :
    ∀ (ups : List (List PathStep × SpockIR.Expr)) (cur : IVal),
      (forIn ups cur fun x s => do
          let pv ← x.1.mapM (stepV ev)
          let nv ← ev x.2
          let y ← updatePath pv s nv
          pure (ForInStep.yield y)) = updsO ev ups (some cur)
  | [], cur => by simp [updsO]
  | ([], v) :: ups, cur => by
    simp only [List.forIn_cons, List.mapM_nil, bind_assoc, updsO]
    cases ev v with
    | error e => rfl
    | ok nv => simpa [updatePath, bind, Except.bind, pure, Except.pure] using forIn_upds ev ups nv
  | (s :: p, v) :: ups, cur => by
    simp only [List.forIn_cons, bind_assoc, updsO]
    cases (s :: p).mapM (stepV ev) with
    | error e => rfl
    | ok pv =>
      simp only [bind, Except.bind]
      cases ev v with
      | error e => rfl
      | ok nv =>
        simp only
        cases updatePath pv cur nv with
        | error e => rfl
        | ok y => simpa [bind, Except.bind, pure, Except.pure] using forIn_upds ev ups y

/-- An update expression: its base, then its updates in order. -/
theorem inv_update {n : Nat} {c : Ctx} {fuel : Nat} {env : Env} {w : IVal} {b : SpockIR.Expr}
    {ups : List (List PathStep × SpockIR.Expr)}
    (h : evalF n c fuel env (Pipeline.IR.mk (.update b ups)) = .ok w) :
    ∃ m bv, evalF m c fuel env b = .ok bv ∧ updsO (evalF m c fuel env) ups (some bv) = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨bv, hb, h⟩ := h
    refine ⟨n, bv, hb, ?_⟩
    rw [← forIn_upds]
    exact h

/-! ### Map entries -/

theorem lookup_put_self {k x : IVal} : ∀ {es : List (IVal × IVal)},
    SpockIR.Val.lookup k (SpockIR.Val.put k x es) = some x
  | [] => by simp [SpockIR.Val.put, SpockIR.Val.lookup, SpockIR.Val.cmp_refl]
  | (k', v') :: es => by
    simp only [SpockIR.Val.put]
    cases h : SpockIR.Val.cmp k k' with
    | lt => simp [SpockIR.Val.lookup, SpockIR.Val.cmp_refl]
    | eq => simp [SpockIR.Val.lookup, SpockIR.Val.cmp_refl]
    | gt => simp [SpockIR.Val.lookup, h, lookup_put_self]

theorem put_put_self {k x y : IVal} : ∀ {es : List (IVal × IVal)},
    SpockIR.Val.put k y (SpockIR.Val.put k x es) = SpockIR.Val.put k y es
  | [] => by simp [SpockIR.Val.put, SpockIR.Val.cmp_refl]
  | (k', v') :: es => by
    simp only [SpockIR.Val.put]
    cases h : SpockIR.Val.cmp k k' with
    | lt => simp [SpockIR.Val.put, SpockIR.Val.cmp_refl]
    | eq => simp [SpockIR.Val.put, SpockIR.Val.cmp_refl]
    | gt => simp [SpockIR.Val.put, h, put_put_self]

variable {p : Program}

theorem vtm_put {kt vt : TyId} {k v : IVal} (hk : VT p kt k) (hv : VT p vt v) :
    ∀ {es : List (IVal × IVal)}, VTM p kt vt es → VTM p kt vt (SpockIR.Val.put k v es)
  | [], _ => ⟨⟨hk, hv⟩, trivial⟩
  | (k', v') :: es, h => by
    simp only [SpockIR.Val.put]
    split
    · exact ⟨⟨hk, hv⟩, h⟩
    · exact ⟨⟨hk, hv⟩, h.2⟩
    · exact ⟨h.1, vtm_put hk hv h.2⟩

theorem incK_put {kt vt : TyId} {k v : IVal} (hk : VT p kt k) {es : List (IVal × IVal)}
    (hv : VTM p kt vt es) (hi : IIncK es) : IIncK (SpockIR.Val.put k v es) :=
  SpockIR.Val.sorted_put hi fun a ha b hb => by
    have hkey : ∀ q ∈ (k, v) :: es, VT p kt q.1 := fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hk
      · exact ((VTM_iff.1 hv) q hq).1
    exact compat_VT _ _ (hkey a ha) (hkey b hb)

/-- Spock's `put` of typed entries is Typed TLA's map update of their images. -/
theorem put_bk {kt vt : TyId} {k v : IVal} (hk : VT p kt k) :
    ∀ {es : List (IVal × IVal)}, VTM p kt vt es → IIncK es →
      bkP p (SpockIR.Val.put k v es) = updateMapEntries (bkP p es) (bk p k) (bk p v) := by
  have key : ∀ {es : List (IVal × IVal)}, VTM p kt vt es → IIncK es →
      bkP p (SpockIR.Val.put k v es) =
        TypedTLA.insertSortedEntry (bk p k, bk p v)
          ((bkP p es).filter fun q => decide (q.1 ≠ bk p k)) := by
    intro es
    induction es with
    | nil => intro _ _; rfl
    | cons q es ih =>
      obtain ⟨k', v'⟩ := q
      intro hv hi
      have hi' := List.pairwise_cons.1 hi
      have hk' : VT p kt k' := hv.1.1
      have hes : ∀ r ∈ es, VT p kt r.1 := fun r hr => ((VTM_iff.1 hv.2) r hr).1
      -- every later key is above `k'`
      have above : ∀ {a : IVal}, VT p kt a → (SpockIR.Val.cmp a k' = .lt ∨ a = k') →
          (bkP p es).filter (fun q => decide (q.1 ≠ bk p a)) = bkP p es := fun {a} ha hlt =>
        List.filter_eq_self.2 fun r hr => by
          rw [bkP_eq_map] at hr
          obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
          have h1 : SpockIR.Val.cmp k' r'.1 = .lt := hi'.1 r' hr'
          have : r'.1 ≠ a := fun e => by
            have h1' : SpockIR.Val.cmp k' a = .lt := e ▸ h1
            rcases hlt with hlt | hlt
            · exact SpockIR.Val.cmp_lt_irrefl (SpockIR.Val.lt_trans a k' a (compat_VT _ _ ha hk')
                (compat_VT _ _ hk' ha) (compat_VT _ _ ha ha) hlt h1')
            · rw [hlt] at h1'; exact SpockIR.Val.cmp_lt_irrefl h1'
          have hne : bk p r'.1 ≠ bk p a := fun e =>
            this ((SpockIR.Val.eq_of_cmp_eq _ _ (compat_VT _ _ (hes _ hr') ha))
              ((cmp_eq_bk (hes _ hr') ha).2 e))
          simpa using hne
      simp only [bkP, SpockIR.Val.put]
      cases hkk : SpockIR.Val.cmp k k' with
      | lt =>
        have hne : bk p k' ≠ bk p k := fun e => by
          have := (cmp_eq_bk hk hk').2 e.symm; rw [hkk] at this; cases this
        have hlt : TypedTLA.Val.lt (bk p k) (bk p k') := by
          show TypedTLA.Val.cmp _ _ = .lt
          rw [cmp_bk _ _ hk hk', hkk]
        simp only [List.filter_cons, hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          above hk (Or.inl hkk), bkP, TypedTLA.insertSortedEntry, hlt]
      | eq =>
        have e : bk p k = bk p k' := (cmp_eq_bk hk hk').1 hkk
        have e' : k = k' := SpockIR.Val.eq_of_cmp_eq _ _ (compat_VT _ _ hk hk') hkk
        subst e'
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, above hk (Or.inr rfl), bkP]
        rw [Pipeline.IR.insertSortedEntry_of_lt fun r hr => by
          rw [bkP_eq_map] at hr
          obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
          show TypedTLA.Val.cmp _ _ = .lt
          rw [cmp_bk _ _ hk (hes _ hr')]; exact hi'.1 r' hr']
      | gt =>
        have hne : bk p k' ≠ bk p k := fun e => by
          have := (cmp_eq_bk hk hk').2 e.symm; rw [hkk] at this; cases this
        have hnl : ¬ TypedTLA.Val.lt (bk p k) (bk p k') := fun h => by
          have h : TypedTLA.Val.cmp _ _ = .lt := h
          rw [cmp_bk _ _ hk hk', hkk] at h; cases h
        simp only [List.filter_cons, hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          TypedTLA.insertSortedEntry, hnl, bkP, ih hv.2 hi'.2]
  intro es hv hi
  rw [key hv hi]
  simp only [updateMapEntries, TypedTLA.sortEntries,
    Pipeline.IR.sortEntries_incK ((incK_bkP hv hi).filter _)]


/-! ### The update loop, case by case -/

section loop
variable {ev : SpockIR.Expr → M IVal}

/-- One update on a value that is there. -/
theorem updsO_some_cons {pa : List PathStep} {v : SpockIR.Expr}
    {rest : List (List PathStep × SpockIR.Expr)} {x w : IVal}
    (h : updsO ev ((pa, v) :: rest) (some x) = .ok w) :
    ∃ z, (do let pv ← pa.mapM (stepV ev); let nv ← ev v; updatePath pv x nv) = .ok z ∧
      updsO ev rest (some z) = .ok w := by
  cases pa with
  | nil =>
    simp only [updsO] at h
    obtain ⟨nv, hv, h⟩ := bind_ok.1 h
    exact ⟨nv, by simp [hv, updatePath, bind, Except.bind, pure, Except.pure], h⟩
  | cons s pa =>
    simp only [updsO] at h
    obtain ⟨pv, hp, h⟩ := bind_ok.1 h
    obtain ⟨nv, hv, h⟩ := bind_ok.1 h
    obtain ⟨z, hz, h⟩ := bind_ok.1 h
    exact ⟨z, by simp [hp, hv, hz, bind, Except.bind], h⟩

/-- One update on a value that is not there: a whole-value update. -/
theorem updsO_none_cons {pa : List PathStep} {v : SpockIR.Expr}
    {rest : List (List PathStep × SpockIR.Expr)} {w : IVal}
    (h : updsO ev ((pa, v) :: rest) none = .ok w) :
    pa = [] ∧ ∃ nv, ev v = .ok nv ∧ updsO ev rest (some nv) = .ok w := by
  cases pa with
  | nil =>
    simp only [updsO] at h
    obtain ⟨nv, hv, h⟩ := bind_ok.1 h
    exact ⟨rfl, nv, hv, h⟩
  | cons s pa => simp only [updsO] at h; exact (unsup_ok.1 h).elim

/-- The updates of field `j`, with the field step dropped. -/
def subField (j : Nat) : List (List PathStep × SpockIR.Expr) → List (List PathStep × SpockIR.Expr)
  | [] => []
  | (.field i :: pa, v) :: rest => if i = j then (pa, v) :: subField j rest else subField j rest
  | _ :: rest => subField j rest

/-- Every update is inside a field. -/
def AllField (ups : List (List PathStep × SpockIR.Expr)) : Prop :=
  ∀ u ∈ ups, ∃ i pa, u.1 = .field i :: pa

/-- **Field updates touch their own field only.** -/
theorem updsO_struct {d : SpockIR.TypeId} : ∀ {ups : List (List PathStep × SpockIR.Expr)}
    {fs : List IVal} {w : IVal}, AllField ups → updsO ev ups (some (.struct d fs)) = .ok w →
    ∃ ws, w = .struct d ws ∧ ws.length = fs.length ∧
      ∀ j < fs.length, ∃ x y, fs[j]? = some x ∧ ws[j]? = some y ∧
        updsO ev (subField j ups) (some x) = .ok y
  | [], fs, w, _, h => by
    simp only [updsO, pure_ok] at h
    subst h
    refine ⟨fs, rfl, rfl, fun j hj => ⟨fs[j], fs[j], by simp [hj], by simp [hj], ?_⟩⟩
    simp [subField, updsO, pure, Except.pure]
  | (pa, v) :: rest, fs, w, ha, h => by
    obtain ⟨i, pa', hpa⟩ := ha _ List.mem_cons_self
    simp only at hpa
    subst hpa
    obtain ⟨z, hz, h⟩ := updsO_some_cons h
    obtain ⟨pv, hp, hz⟩ := bind_ok.1 hz
    obtain ⟨nv, hv, hz⟩ := bind_ok.1 hz
    simp only [List.mapM_cons, stepV, bind_ok, pure_ok] at hp
    obtain ⟨_, rfl, pp, hpp, rfl⟩ := hp
    simp only [updatePath, bind_ok, pure_ok] at hz
    obtain ⟨fs', hset, rfl⟩ := hz
    unfold SpockIR.setAt at hset
    split at hset
    · exact (unsup_ok.1 hset).elim
    · next x hx =>
      obtain ⟨y, hy, hset⟩ := bind_ok.1 hset
      cases pure_ok.1 hset
      obtain ⟨ws, rfl, hl, hws⟩ := updsO_struct (fun u hu => ha u (List.mem_cons_of_mem _ hu)) h
      refine ⟨ws, rfl, by simpa using hl, fun j hj => ?_⟩
      obtain ⟨x', y', hx', hy', hj'⟩ := hws j (by simpa using hj)
      by_cases e : i = j
      · subst e
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hx'
        cases hx'
        refine ⟨x, y', hx, hy', ?_⟩
        simp only [subField, ↓reduceIte]
        cases pa' with
        | nil =>
          simp only [List.mapM_nil, pure_ok] at hpp
          subst hpp
          simp only [updatePath, pure_ok] at hy
          subst hy
          simp [updsO, hv, hj', bind, Except.bind]
        | cons s q =>
          simp only [updsO, hpp, hv, hy, bind, Except.bind]
          exact hj'
      · rw [List.getElem?_set_ne e] at hx'
        refine ⟨x', y', hx', hy', ?_⟩
        simpa [subField, e] using hj'

/-- **An update at a map key**: the key's value updated, the rest on the result. -/
theorem updsO_index {k v : SpockIR.Expr} {pa : List PathStep}
    {rest : List (List PathStep × SpockIR.Expr)} {es : List (IVal × IVal)} {w : IVal}
    (h : updsO ev ((.index k :: pa, v) :: rest) (some (.map es)) = .ok w) :
    ∃ kv z, ev k = .ok kv ∧ updsO ev [(pa, v)] (SpockIR.Val.lookup kv es) = .ok z ∧
      updsO ev rest (some (.map (SpockIR.Val.put kv z es))) = .ok w := by
  obtain ⟨z, hz, h2⟩ := updsO_some_cons h
  obtain ⟨pv, hp, hz⟩ := bind_ok.1 hz
  obtain ⟨nv, hv, hz⟩ := bind_ok.1 hz
  simp only [List.mapM_cons, stepV, bind_ok, pure_ok] at hp
  obtain ⟨_, ⟨kv, hk, rfl⟩, pp, hpp, rfl⟩ := hp
  cases pa with
  | nil =>
    simp only [List.mapM_nil, pure_ok] at hpp
    subst hpp
    simp only [updatePath, pure_ok] at hz
    subst hz
    exact ⟨kv, nv, hk, by simp [updsO, hv, bind, Except.bind, pure, Except.pure], h2⟩
  | cons s q =>
    simp only [List.mapM_cons, bind_ok, pure_ok] at hpp
    obtain ⟨sv, hs, qv, hq, rfl⟩ := hpp
    simp only [updatePath] at hz
    cases hl : SpockIR.Val.lookup kv es with
    | none => rw [hl] at hz; exact (undef_ok.1 hz).elim
    | some old =>
      rw [hl] at hz
      obtain ⟨y, hy, hz⟩ := bind_ok.1 hz
      cases pure_ok.1 hz
      refine ⟨kv, y, hk, ?_, h2⟩
      rw [hl, updsO]
      simp only [List.mapM_cons, hs, hq, hv, hy, bind, Except.bind, pure, Except.pure, updsO]

/-- The update loop runs its first update, then the rest on the result. -/
theorem updsO_cons_split (a : List PathStep × SpockIR.Expr)
    (l : List (List PathStep × SpockIR.Expr)) (o : Option IVal) :
    updsO ev (a :: l) o = (updsO ev [a] o >>= fun z => updsO ev l (some z)) := by
  obtain ⟨pa, v⟩ := a
  cases pa with
  | nil =>
    cases o <;> (simp only [updsO]; cases ev v <;> rfl)
  | cons s q =>
    cases o with
    | none => rfl
    | some cur =>
      simp only [updsO, bind_assoc, pure_bind]

/-- **Updates at one map key in a row**: each updates the key's value in turn. -/
theorem updsO_index_more {k : SpockIR.Expr} {kv : IVal} (hk : ev k = .ok kv)
    {rest : List (List PathStep × SpockIR.Expr)} {w : IVal} :
    ∀ (G : List (List PathStep × SpockIR.Expr)) {es : List (IVal × IVal)} {z1 : IVal},
      updsO ev (G.map (fun u => (.index k :: u.1, u.2)) ++ rest)
          (some (.map (SpockIR.Val.put kv z1 es))) = .ok w →
      ∃ z, updsO ev G (some z1) = .ok z ∧
        updsO ev rest (some (.map (SpockIR.Val.put kv z es))) = .ok w
  | [], es, z1, h => ⟨z1, rfl, h⟩
  | (pa, v) :: G, es, z1, h => by
    obtain ⟨kv', z2, hk', hz2, hr⟩ := updsO_index h
    rw [hk] at hk'
    cases hk'
    rw [lookup_put_self, put_put_self] at *
    obtain ⟨z, hz, hr'⟩ := updsO_index_more hk G hr
    refine ⟨z, ?_, hr'⟩
    rw [updsO_cons_split, hz2]
    exact hz

/-- **A group of updates at one map key**: the key's value updated by all of them in order,
the rest on the result. -/
theorem updsO_index_group {k v : SpockIR.Expr} {pa : List PathStep}
    {G rest : List (List PathStep × SpockIR.Expr)} {es : List (IVal × IVal)} {w : IVal}
    (h : updsO ev ((.index k :: pa, v) ::
      (G.map (fun u => (.index k :: u.1, u.2)) ++ rest)) (some (.map es)) = .ok w) :
    ∃ kv z, ev k = .ok kv ∧ updsO ev ((pa, v) :: G) (SpockIR.Val.lookup kv es) = .ok z ∧
      updsO ev rest (some (.map (SpockIR.Val.put kv z es))) = .ok w := by
  obtain ⟨kv, z1, hk, hz1, hr⟩ := updsO_index h
  obtain ⟨z, hz, hr'⟩ := updsO_index_more hk G hr
  refine ⟨kv, z, hk, ?_, hr'⟩
  rw [updsO_cons_split, hz1]
  exact hz

end loop

/-! ### The lift -/

/-- A path step, with the lift of its key. -/
inductive PStep where
  | field (i : Nat)
  | index (k : SpockIR.Expr) (tk : TypedTLA.Expr)

/-- An update, with the lifts of its keys and value. -/
structure Up where
  path : List PStep
  v : SpockIR.Expr
  tv : TypedTLA.Expr

def PStep.ir : PStep → PathStep
  | .field i => .field i
  | .index k _ => .index k

def Up.ir (u : Up) : List PathStep × SpockIR.Expr := (u.path.map PStep.ir, u.v)

/-- The lifts of an update's keys and value are sound. -/
def Up.Ok (C : Cx) (N : Nat) (sc : Scope) (u : Up) : Prop :=
  (∀ s ∈ u.path, match s with | .field _ => True | .index k tk => Sim C N sc k tk) ∧
    Sim C N sc u.v u.tv

/-- The updates of field `j`, with the field step dropped (`subField`). -/
def subFieldU (j : Nat) : List Up → List Up
  | [] => []
  | u :: rest => match u.path with
    | .field i :: pa => if i = j then { u with path := pa } :: subFieldU j rest else subFieldU j rest
    | _ => subFieldU j rest

theorem subFieldU_ir (j : Nat) : ∀ ups : List Up,
    (subFieldU j ups).map Up.ir = subField j (ups.map Up.ir)
  | [] => rfl
  | ⟨path, v, tv⟩ :: rest => by
    cases path with
    | nil => simp [subFieldU, subField, Up.ir, subFieldU_ir j rest]
    | cons s pa =>
      cases s with
      | field i =>
        by_cases e : i = j <;> simp [subFieldU, subField, Up.ir, PStep.ir, e, subFieldU_ir j rest]
      | index k tk => simp [subFieldU, subField, Up.ir, PStep.ir, subFieldU_ir j rest]

theorem subFieldU_ok {C : Cx} {N : Nat} {sc : Scope} (j : Nat) : ∀ {ups : List Up},
    (∀ u ∈ ups, u.Ok C N sc) → ∀ u ∈ subFieldU j ups, u.Ok C N sc
  | [], _ => by simp [subFieldU]
  | ⟨path, v, tv⟩ :: rest, h => by
    have ih := subFieldU_ok j (ups := rest) fun u hu => h u (List.mem_cons_of_mem _ hu)
    intro u hu
    cases path with
    | nil => exact ih u (by simpa [subFieldU] using hu)
    | cons s pa =>
      cases s with
      | index k tk => exact ih u (by simpa [subFieldU] using hu)
      | field i =>
        by_cases e : i = j
        · simp only [subFieldU, e, ↓reduceIte, List.mem_cons] at hu
          rcases hu with rfl | hu
          · have h0 := h _ List.mem_cons_self
            exact ⟨fun s hs => h0.1 s (List.mem_cons_of_mem _ hs), h0.2⟩
          · exact ih u hu
        · exact ih u (by simpa [subFieldU, e] using hu)

/-- The struct type `t`: its definition and field types. -/
def structOf (C : Cx) (t : TyId) : Option (SpockIR.TypeId × List TyId) :=
  match C.c.prog.tys[t]? with
  | some (.defn d) => match kindOf C.c.prog d with
    | some (.struct flds) => some (d, flds.map (·.ty))
    | _ => none
  | _ => none

theorem structOf_vt {C : Cx} {t : TyId} {d : SpockIR.TypeId} {ts : List TyId} {u : IVal}
    (h : structOf C t = some (d, ts)) (hv : VT C.c.prog t u) :
    ∃ fs, u = .struct d fs ∧ VTL C.c.prog ts fs := by
  unfold structOf at h
  split at h
  · next d' ht =>
    split at h
    · next flds hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases u with
      | struct d'' fs =>
        obtain ⟨h1, flds', hk', hx⟩ := hv
        rw [ht] at h1
        cases h1
        rw [hk] at hk'
        cases hk'
        exact ⟨fs, rfl, hx⟩
      | _ =>
        have := shape_VT hv
        simp [shapeOf, ht, hk, SpockIR.Val.tagRank] at this
    · cases h
  · cases h

theorem structOf_mk {C : Cx} {t : TyId} {d : SpockIR.TypeId} {ts : List TyId} {ws : List IVal}
    (h : structOf C t = some (d, ts)) (hw : VTL C.c.prog ts ws) : VT C.c.prog t (.struct d ws) := by
  unfold structOf at h
  split at h
  · next d' ht =>
    split at h
    · next flds hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ht, flds, hk, hw⟩
    · cases h
  · cases h

/-- Whether every update starts with a field. -/
def allFieldB (ups : List Up) : Bool :=
  ups.all fun u => match u.path with | .field _ :: _ => true | _ => false

theorem allField_of {ups : List Up} (h : allFieldB ups = true) : AllField (ups.map Up.ir) := by
  intro u hu
  obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
  have := List.all_eq_true.1 h u' hu'
  obtain ⟨path, v, tv⟩ := u'
  cases path with
  | nil => simp at this
  | cons s pa => cases s with
    | field i => exact ⟨i, pa.map PStep.ir, rfl⟩
    | index _ _ => simp at this

/-- Two keys that are the same simple expression: a local, a literal, a constant, or a field
or component of such. -/
def sameKey : SpockIR.Expr → SpockIR.Expr → Bool
  | .mk (.local_ a) t, .mk (.local_ b) t' => a == b && t == t'
  | .mk (.int a) t, .mk (.int b) t' => a == b && t == t'
  | .mk (.bool a) t, .mk (.bool b) t' => a == b && t == t'
  | .mk (.const a) t, .mk (.const b) t' => a == b && t == t'
  | .mk (.atom ta a) t, .mk (.atom tb b) t' => ta == tb && a == b && t == t'
  | .mk (.field a i) t, .mk (.field b j) t' => i == j && t == t' && sameKey a b
  | .mk (.component a i) t, .mk (.component b j) t' => i == j && t == t' && sameKey a b
  | _, _ => false

theorem sameKey_eq : ∀ {a b : SpockIR.Expr}, sameKey a b = true → a = b
  | .mk k t, .mk k' t', h => by
    cases k <;> cases k' <;> simp only [sameKey, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h <;>
      first | simp_all; done | (obtain ⟨⟨rfl, rfl⟩, h⟩ := h; rw [sameKey_eq h])

/-- The updates after the first at the same key `k`, with the key step dropped, and the rest. -/
def keyGroup (k : SpockIR.Expr) : List Up → List Up × List Up
  | [] => ([], [])
  | u :: rest => match u.path with
    | .index k' _ :: pa =>
      if sameKey k k' then
        let gr := keyGroup k rest
        ({ u with path := pa } :: gr.1, gr.2)
      else ([], u :: rest)
    | _ => ([], u :: rest)

theorem keyGroup_ir (k : SpockIR.Expr) : ∀ ups : List Up,
    ups.map Up.ir = ((keyGroup k ups).1.map Up.ir).map (fun u => (.index k :: u.1, u.2)) ++
      (keyGroup k ups).2.map Up.ir
  | [] => rfl
  | ⟨path, v, tv⟩ :: rest => by
    cases path with
    | nil => simp [keyGroup]
    | cons s pa =>
      cases s with
      | field i => simp [keyGroup]
      | index k' tk' =>
        by_cases e : sameKey k k' = true
        · obtain rfl := sameKey_eq e
          have := keyGroup_ir k rest
          simp [keyGroup, e, Up.ir, PStep.ir, this]
        · simp [keyGroup, e]

theorem keyGroup_ok {C : Cx} {N : Nat} {sc : Scope} (k : SpockIR.Expr) : ∀ {ups : List Up},
    (∀ u ∈ ups, u.Ok C N sc) →
      (∀ u ∈ (keyGroup k ups).1, u.Ok C N sc) ∧ (∀ u ∈ (keyGroup k ups).2, u.Ok C N sc)
  | [], _ => by simp [keyGroup]
  | ⟨path, v, tv⟩ :: rest, h => by
    have ih := keyGroup_ok k (ups := rest) fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h0 := h _ List.mem_cons_self
    cases path with
    | nil => simpa [keyGroup] using h
    | cons s pa =>
      cases s with
      | field i => simpa [keyGroup] using h
      | index k' tk' =>
        by_cases e : sameKey k k' = true
        · simp only [keyGroup, e, ↓reduceIte, List.mem_cons, forall_eq_or_imp]
          exact ⟨⟨⟨fun s hs => h0.1 s (List.mem_cons_of_mem _ hs), h0.2⟩, ih.1⟩, ih.2⟩
        · simpa [keyGroup, e] using h

/-- What the untouched fields of a struct update are read from: the base if it is a variable,
else the variable `x` it is bound to. -/
def boundOf (x : Var) : TypedTLA.Expr → TypedTLA.Expr
  | .var y => .var y
  | _ => .var x

/-- **The lift of updates** on `cur` of type `t`, `x` the variable a struct base is bound to. -/
def liftU (C : Cx) (x : Var) : Nat → TypedTLA.Expr → TyId → List Up → Option TypedTLA.Expr
  | 0, _, _, _ => none
  | _ + 1, cur, _, [] => some cur
  | d + 1, cur, t, u :: rest =>
    match u.path with
    | [] => if tyEqv C.c.prog tyFuel (tyOf u.v) t then liftU C x d u.tv t rest else none
    | .index k tk :: pa => do
      let (kt, vt) ← mapTys C t
      if !tyEqv C.c.prog tyFuel (tyOf k) kt then none
      let gr := keyGroup k rest
      let inner ← liftU C x d (.mapIdx cur tk) vt ({ u with path := pa } :: gr.1)
      liftU C x d (.mapUpdate cur tk inner) t gr.2
    | .field _ :: _ => do
      if !allFieldB (u :: rest) then none
      let (_, ts) ← structOf C t
      let n := ts.length
      let fields ← (List.range n).mapM fun j =>
        if (subFieldU j (u :: rest)).isEmpty then some (Pipeline.fld j n (boundOf x cur))
        else liftU C x d (Pipeline.fld j n cur) (ts.getD j 0) (subFieldU j (u :: rest))
      match cur with
      | .var _ => some (Pipeline.tup fields)
      | _ => if (Pipeline.free cur).contains x then none
             else some (.letIn x cur (Pipeline.tup fields))

theorem mapM_option_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β},
    l.mapM f = some ys → ys.length = l.length ∧ ∀ i (h : i < l.length) (h' : i < ys.length),
      f l[i] = some ys[i]
  | [], ys, h => by simp at h; subst h; simp
  | a :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨hl, hg⟩ := mapM_option_get hbs
    refine ⟨by simp [hl], fun i hi hi' => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using hg i (by simpa using hi) (by simpa using hi')

theorem evals_of_get {cfg : Cfg} {δ : FnEnv} {ρ : ValEnv} : ∀ {ts : List TypedTLA.Expr}
    {vs : List Val}, ts.length = vs.length →
    (∀ i (h : i < ts.length) (h' : i < vs.length), evalM cfg δ ρ ts[i] = .ok vs[i]) →
    Evals cfg δ ρ ts vs
  | [], [], _, _ => trivial
  | t :: ts, v :: vs, hl, h =>
    ⟨h 0 (by simp) (by simp),
      evals_of_get (by simpa using hl) fun i hi hi' =>
        h (i + 1) (by simpa using hi) (by simpa using hi')⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem VTL.of_get {p : Program} : ∀ {ts : List TyId} {ws : List IVal}, ts.length = ws.length →
    (∀ i (h : i < ts.length) (h' : i < ws.length), VT p ts[i] ws[i]) → VTL p ts ws
  | [], [], _, _ => trivial
  | t :: ts, w :: ws, hl, h =>
    ⟨h 0 (by simp) (by simp),
      VTL.of_get (by simpa using hl) fun i hi hi' =>
        h (i + 1) (by simpa using hi) (by simpa using hi')⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

variable {C : Cx} {N : Nat} {sc : Scope}

/-- **The lift of updates is sound.** A value that is not there (`none`) is never read. -/
theorem liftU_sound {x : Var} (hx : unused sc x = true) : ∀ (d : Nat) {cur : TypedTLA.Expr}
    {t : TyId} {ups : List Up} {r : TypedTLA.Expr}, liftU C x d cur t ups = some r →
    (∀ u ∈ ups, u.Ok C N sc) →
    ∀ {n fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {uo : Option IVal} {w : IVal},
      Rel C N sc ρ env →
      (∀ u, uo = some u → evalM Pipeline.Surface.elabCfg δ ρ cur = .ok (bk C.c.prog u) ∧
        VT C.c.prog t u) →
      updsO (evalF n C.c fuel env) (ups.map Up.ir) uo = .ok w →
      evalM Pipeline.Surface.elabCfg δ ρ r = .ok (bk C.c.prog w) ∧ VT C.c.prog t w
  | 0, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp [liftU] at h
  | d + 1, cur, t, [], r, h, _, n, fuel, δ, ρ, env, uo, w, hR, hc, hw => by
    simp only [liftU, Option.some.injEq] at h
    subst h
    cases uo with
    | none => simp [updsO] at hw; exact (unsup_ok.1 hw).elim
    | some u => simp only [List.map_nil, updsO, pure_ok] at hw; subst hw; exact hc u rfl
  | d + 1, cur, t, ⟨path, v, tv⟩ :: rest, r, h, hok, n, fuel, δ, ρ, env, uo, w, hR, hc, hw => by
    have hrest : ∀ u ∈ rest, u.Ok C N sc := fun u hu => hok u (List.mem_cons_of_mem _ hu)
    have hu0 := hok _ List.mem_cons_self
    cases path with
    | nil =>
      simp only [liftU] at h
      split at h
      · next hty =>
        have hw' : updsO (evalF n C.c fuel env) (([], v) :: rest.map Up.ir) uo = .ok w := hw
        cases uo <;> (simp only [updsO] at hw'; obtain ⟨nv, hv, hw'⟩ := bind_ok.1 hw') <;>
        · obtain ⟨e1, v1⟩ := hu0.2 n fuel δ ρ env nv hR hv
          exact liftU_sound hx d h hrest hR (fun u hu => by cases hu; exact ⟨e1, VT.eqv _ hty v1⟩) hw'
      · cases h
    | cons s pa =>
      cases uo with
      | none =>
        obtain ⟨hp, -⟩ := updsO_none_cons (pa := (s :: pa).map PStep.ir) hw
        simp at hp
      | some u0 =>
      obtain ⟨ec, vc⟩ := hc u0 rfl
      cases s with
      | index k tk =>
        simp only [liftU, Option.bind_eq_bind] at h
        cases hm : mapTys C t with
        | none => simp [hm] at h
        | some kv' =>
        obtain ⟨kt, vt⟩ := kv'
        simp only [hm, Option.bind_some] at h
        split at h
        · cases h
        · next hkt =>
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hkt
          cases hi : liftU C x d (.mapIdx cur tk) vt
              ({ path := pa, v := v, tv := tv } :: (keyGroup k rest).1) with
          | none => simp [hi] at h
          | some inner =>
          simp only [hi, Option.bind_some] at h
          obtain ⟨es, rfl⟩ : ∃ es, u0 = .map es := by
            cases u0 with
            | map es => exact ⟨es, rfl⟩
            | _ =>
              have := shape_VT vc
              unfold mapTys at hm
              split at hm
              · next k' v' ht => simp [shapeOf, ht, SpockIR.Val.tagRank] at this
              · cases hm
          obtain ⟨vm, im⟩ := mapTys_vt hm vc
          have hw' : updsO (evalF n C.c fuel env)
              ((.index k :: pa.map PStep.ir, v) ::
                (((keyGroup k rest).1.map Up.ir).map (fun u => (.index k :: u.1, u.2)) ++
                  (keyGroup k rest).2.map Up.ir)) (some (.map es)) = .ok w := by
            rw [← keyGroup_ir]; exact hw
          obtain ⟨kv, z, hk, hz, hrw⟩ := updsO_index_group hw'
          have hks := hu0.1 (.index k tk) List.mem_cons_self
          obtain ⟨ek, vk⟩ := hks n fuel δ ρ env kv hR hk
          replace vk := VT.eqv _ hkt vk
          have hg := keyGroup_ok k hrest
          have hin : ∀ u ∈ ({ path := pa, v := v, tv := tv } : Up) :: (keyGroup k rest).1,
              u.Ok C N sc := by
            intro u hu
            rcases List.mem_cons.1 hu with rfl | hu
            · exact ⟨fun s hs => hu0.1 s (List.mem_cons_of_mem _ hs), hu0.2⟩
            · exact hg.1 u hu
          obtain ⟨ei, vi⟩ := liftU_sound hx d hi hin hR (δ := δ) (uo := SpockIR.Val.lookup kv es)
            (fun old hold => by
              refine ⟨?_, ?_⟩
              · have := lookup_bk vk vm
                rw [hold] at this
                simp [evalM, ec, ek, bk, this]
              · obtain ⟨q, hq, hqv⟩ := lookup_mem hold
                exact hqv ▸ (VTM_iff.1 vm q hq).2)
            (by simpa [Up.ir] using hz)
          refine liftU_sound hx d h hg.2 hR (fun u hu => ?_) hrw
          cases hu
          refine ⟨?_, mapTys_mk hm (vtm_put vk vi vm) (incK_put vk vm im)⟩
          simp [evalM, ec, ek, ei, bk, put_bk vk vm im]
      | field i =>
        simp only [liftU, Option.bind_eq_bind] at h
        split at h
        · cases h
        · next hall =>
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hall
          cases hso : structOf C t with
          | none => simp [hso] at h
          | some dts =>
          obtain ⟨dd, ts⟩ := dts
          simp only [hso, Option.bind_some] at h
          obtain ⟨fields, hf, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨fs, rfl, vfs⟩ := structOf_vt hso vc
          obtain ⟨ws, rfl, hwl, hws⟩ := updsO_struct (allField_of hall) hw
          obtain ⟨hfl, hfg⟩ := mapM_option_get hf
          simp only [List.length_range] at hfl
          have hfsl : fs.length = ts.length := (VTL.length vfs).symm
          -- the base, bound or not
          have key : ∀ ρ' : ValEnv, Rel C N sc ρ' env →
              evalM Pipeline.Surface.elabCfg δ ρ' cur = .ok (bk C.c.prog (.struct dd fs)) →
              evalM Pipeline.Surface.elabCfg δ ρ' (boundOf x cur) =
                .ok (bk C.c.prog (.struct dd fs)) →
              evalM Pipeline.Surface.elabCfg δ ρ' (Pipeline.tup fields) =
                .ok (bk C.c.prog (.struct dd ws)) ∧ VTL C.c.prog ts ws := by
            intro ρ' hR' ec' hb
            have hall' : ∀ j (hj : j < ts.length), ∃ y, ws[j]? = some y ∧
                evalM Pipeline.Surface.elabCfg δ ρ' (fields[j]'(by omega)) = .ok (bk C.c.prog y) ∧
                VT C.c.prog ts[j] y := by
              intro j hj
              obtain ⟨xj, yj, hxj, hyj, hj'⟩ := hws j (by omega)
              have hvx : VT C.c.prog ts[j] xj := VTL.get vfs (by simp [hj]) hxj
              refine ⟨yj, hyj, ?_⟩
              have hfj := hfg j (by simpa using hj) (by omega)
              simp only [List.getElem_range] at hfj
              split at hfj
              · next he =>
                simp only [Option.some.injEq] at hfj
                rw [← hfj]
                rw [← subFieldU_ir, List.isEmpty_iff.1 he] at hj'
                simp only [List.map_nil, updsO, pure_ok] at hj'
                subst hj'
                refine ⟨?_, hvx⟩
                exact eval_fld j hb (by simp [bkL_eq_map, hfsl]) (by
                  simp [bkL_eq_map, hxj])
              · rw [← subFieldU_ir] at hj'
                have ts_get : ts.getD j 0 = ts[j] := by simp [hj]
                rw [ts_get] at hfj
                exact liftU_sound hx d hfj (subFieldU_ok j hok) hR' (fun u hu => by
                  cases hu
                  exact ⟨eval_fld j ec' (by simp [bkL_eq_map, hfsl]) (by simp [bkL_eq_map, hxj]),
                    hvx⟩) hj'
            have hlen : fields.length = ws.length := by omega
            refine ⟨?_, VTL.of_get (by omega) fun j hj hj' => ?_⟩
            · simp only [bk]
              apply eval_tup
              apply evals_of_get (by rw [length_bkL]; omega)
              intro j hj hj'
              obtain ⟨y, hy, ey, -⟩ := hall' j (by omega)
              simp only [bkL_eq_map, List.getElem_map]
              rw [List.getElem?_eq_some_iff] at hy
              obtain ⟨_, rfl⟩ := hy
              exact ey
            · obtain ⟨y, hy, -, vy⟩ := hall' j hj
              rw [List.getElem?_eq_some_iff] at hy
              obtain ⟨_, rfl⟩ := hy
              exact vy
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            obtain ⟨e, vt'⟩ := key ρ hR ec ec
            exact ⟨e, structOf_mk hso vt'⟩
          · next hnv =>
            split at h
            · cases h
            · next hfree =>
              simp only [Option.some.injEq] at h
              subst h
              have hfree' : ∀ y ∈ Pipeline.free cur, ρ y =
                  (ρ.extend x (bk C.c.prog (.struct dd fs))) y := fun y hy => by
                have : y ≠ x := fun e => hfree (by subst e; simpa using hy)
                simp [ValEnv.extend, this]
              have ec' := (Pipeline.eval_congr _ hfree').symm.trans ec
              have hb : boundOf x cur = .var x := by
                cases cur <;> first | rfl | exact absurd rfl (hnv _)
              obtain ⟨e, vt'⟩ := key _ (hR.extend hx _) ec' (by simp [hb, evalM, ValEnv.extend])
              exact ⟨by simp only [evalM, ec, e], structOf_mk hso vt'⟩

/-- **An update expression.** -/
theorem sim_update {b : SpockIR.Expr} {tb r : TypedTLA.Expr} {ups : List Up} {x : Var} {d : Nat}
    {ty : TyId} (hb : Sim C N sc b tb) (hx : unused sc x = true)
    (hl : liftU C x d tb (tyOf b) ups = some r) (hok : ∀ u ∈ ups, u.Ok C N sc)
    (hty : tyOf b = ty) :
    Sim C N sc (.mk (.update b (ups.map Up.ir)) ty) r := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, bv, h1, h2⟩ := inv_update h
  obtain ⟨e1, v1⟩ := hb m fuel δ ρ env bv hR h1
  have := liftU_sound hx d hl hok hR (fun u hu => by cases hu; exact ⟨e1, v1⟩) h2
  exact hty ▸ this

end Pipeline.Lowering
