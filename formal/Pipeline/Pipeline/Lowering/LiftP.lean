import Pipeline.Lowering.SimSeq
import Pipeline.Lowering.SimBind
import Pipeline.Lowering.SimUnion
import Pipeline.Lowering.SimRec
import Pipeline.Lowering.SimCall
import Pipeline.Lowering.SimUpd
import Pipeline.Lowering.SimMinMax
import Pipeline.Lowering.SimCard
import Pipeline.Lowering.SimRange
import Pipeline.Lowering.Pattern
import Pipeline.Lowering.SimMapLit

/-!
# The proved lift of expressions (F0020, L3)

`liftP` reads an IR expression as a Typed TLA expression, checking every side condition of the
rule it applies (types, freshness, literals) as it goes; `liftP_sound` proves that what it
returns is sound (`Sim`). An expression it does not cover gives `none`.

Variables are named by inline depth `k` and local (`k.l3`), parameter (`k.p0`) or temporary
(`k.s`, `k.v`, `k.b`), and checked fresh where a rule needs it; `compare` renames bound variables,
so the names do not have to be `elab`'s. Recursive functions are not inlined.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg)
open SpockIR (Ctx Env LocalId evalF evalsF TyId Program BinOp Builtin PathStep)

/-! ### Names and checks -/

def paramVars (k n : Nat) : List Var := (List.range n).map fun i => nm k s!"p{i}"

/-- The name `elab` binds a recursive function by: its own, without the path before it. -/
def recName (fn : SpockIR.Function) : Var := (fn.name.splitOn "::").getLast?.getD fn.name

variable {C : Cx} {N : Nat} {sc : Scope}

def isBoolB (C : Cx) (ty : TyId) : Bool :=
  match C.c.prog.tys[ty]? with
  | some .bool => true
  | _ => false

theorem isBool_of {ty : TyId} (h : isBoolB C ty = true) : IsBool C ty := by
  unfold isBoolB at h; split at h
  · assumption
  · cases h

/-! ### Binary operators -/

/-- The lift of a binary operator applied to lifted operands. -/
def liftBin (C : Cx) (k : Nat) (sc : Scope) (ty : TyId) (op : BinOp) (a b : SpockIR.Expr)
    (ta tb : TypedTLA.Expr) : Option TypedTLA.Expr :=
  let bool := isBoolB C ty
  let int := isIntB C.c.prog ty
  match op with
  | .and => if bool then some (.and ta tb) else none
  | .or => if bool then some (.or ta tb) else none
  | .implies => if bool then some (.imp ta tb) else none
  | .eq => if bool && sameOrInts C (tyOf a) (tyOf b) then some (.eq ta tb) else none
  | .ne => if bool && sameOrInts C (tyOf a) (tyOf b) then some (.not (.eq ta tb)) else none
  | .lt => if bool then some (.lt ta tb) else none
  | .le => if bool then some (.le ta tb) else none
  | .gt => if bool then some (.lt tb ta) else none
  | .ge => if bool then some (.le tb ta) else none
  | .add => if int then some (.add ta tb) else none
  | .sub => if int then some (.sub ta tb) else none
  | .mul => if int then some (.mul ta tb) else none
  | .div => if int then some (.div ta tb) else none
  | .rem => if int then some (.mod ta tb) else none
  | .union => if (setElem C ty).isSome && tyOf a == ty && tyOf b == ty then some (.setUnion ta tb)
      else none
  | .intersect => if (setElem C ty).isSome && tyOf a == ty && tyOf b == ty then
      some (.setInter ta tb) else none
  | .diff => if (setElem C ty).isSome && tyOf a == ty && tyOf b == ty then some (.setDiff ta tb)
      else none
  | .mem => match setElem C (tyOf b) with
    | some el => if bool && tyOf a == el then some (.mem ta tb) else none
    | none => match mapTys C (tyOf b) with
      | some (kt, _) => if bool && tyOf a == kt then some (.mem ta (.mapDom tb)) else none
      | none => none
  | .subset =>
    let s := nm k "s"
    let v := nm k "v"
    if (setElem C (tyOf a)).isSome && tyOf b == tyOf a && bool && unused sc s then
      some (.letIn s tb (.forallIn v ta (.mem (.var v) (.var s))))
    else none
  | .concat => if (seqElem C ty).isSome && tyOf a == ty && tyOf b == ty then
      some (.seqAppend ta tb) else none

theorem nm_ne {k : Nat} : nm k "v" ≠ nm k "s" := by
  simp [nm]; decide

theorem liftBin_sound {ty : TyId} {op : BinOp} {a b : SpockIR.Expr} {ta tb t : TypedTLA.Expr}
    {k : Nat} (ha : Sim C N sc a ta) (hb : Sim C N sc b tb)
    (h : liftBin C k sc ty op a b ta tb = some t) : Sim C N sc (.mk (.binary op a b) ty) t := by
  unfold liftBin at h
  cases op <;> simp only at h
  · split at h
    · next hb' =>
      cases h
      exact sim_and ha hb (isBool_of hb')
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_or ha hb (isBool_of hb')
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_implies ha hb (isBool_of hb')
    · cases h
  · split at h
    · next hb' =>
      cases h
      simp only [Bool.and_eq_true] at hb'; exact sim_eq ha hb (isBool_of hb'.1) hb'.2
    · cases h
  · split at h
    · next hb' =>
      cases h
      simp only [Bool.and_eq_true] at hb'; exact sim_ne ha hb (isBool_of hb'.1) hb'.2
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_lt ha hb (isBool_of hb')
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_le ha hb (isBool_of hb')
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_gt ha hb (isBool_of hb')
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_ge ha hb (isBool_of hb')
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_add ha hb hb'
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_sub ha hb hb'
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_mul ha hb hb'
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_div ha hb hb'
    · cases h
  · split at h
    · next hb' =>
      cases h
      exact sim_rem ha hb hb'
    · cases h
  · split at h
    · next hb' =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hb'
      obtain ⟨⟨⟨el, he⟩, h1⟩, h2⟩ := hb'
      exact sim_union ha hb he h1 h2
    · cases h
  · split at h
    · next hb' =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hb'
      obtain ⟨⟨⟨el, he⟩, h1⟩, h2⟩ := hb'
      exact sim_intersect ha hb he h1 h2
    · cases h
  · split at h
    · next hb' =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hb'
      obtain ⟨⟨⟨el, he⟩, h1⟩, h2⟩ := hb'
      exact sim_diff ha hb he h1 h2
    · cases h
  · split at h
    · next el he =>
      split at h
      · next hb' =>
        cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hb'
        exact sim_memSet ha hb he hb'.2 (isBool_of hb'.1)
      · cases h
    · split at h
      · next kt vt hm =>
        split at h
        · next hb' =>
          cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hb'
          exact sim_memMap ha hb hm hb'.2 (isBool_of hb'.1)
        · cases h
      · cases h
  · split at h
    · next hb' =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hb'
      obtain ⟨⟨⟨⟨el, he⟩, h1⟩, h2⟩, h3⟩ := hb'
      exact sim_subset ha hb he h1 (isBool_of h2) h3 nm_ne
    · cases h
  · split at h
    · next hb' =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hb'
      obtain ⟨⟨⟨el, he⟩, h1⟩, h2⟩ := hb'
      exact sim_concat ha hb he h1 h2
    · cases h

/-! ### Lists of operands -/

theorem sims_of_mapM {rec : SpockIR.Expr → Option TypedTLA.Expr}
    (hrec : ∀ e t, rec e = some t → Sim C N sc e t) : ∀ {es : List SpockIR.Expr}
    {ts : List TypedTLA.Expr}, es.mapM rec = some ts → Sims C N sc es ts
  | [], ts, h => by simp at h; subst h; trivial
  | e :: es, ts, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, ts', hts, rfl⟩ := h
    exact ⟨hrec e t ht, sims_of_mapM hrec hts⟩

theorem simL_of_sims : ∀ {es : List SpockIR.Expr} {ts : List TypedTLA.Expr},
    Sims C N sc es ts → SimL C N sc es ts
  | [], [], _ => simL_nil
  | _ :: _, _ :: _, h => simL_cons h.1 (simL_of_sims h.2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-! ### Built-ins -/

/-- `len` of a set of `Bool`s or atoms, counted over the type's values as `elab` does. -/
def liftLenSet (C : Cx) (ty : TyId) (a : SpockIR.Expr) (ta : TypedTLA.Expr) :
    Option TypedTLA.Expr :=
  match setElem C (tyOf a) with
  | some el => match closedVals C.c.prog el with
    | some vs => if decide (vs.length < 2 ^ 62) && isIntB C.c.prog ty
        then some (onceE ta (Pipeline.Surface.cardOf (vs.map litE))) else none
    | none => none
  | none => match mapTys C (tyOf a) with
    | some (kt, _) => match closedVals C.c.prog kt with
      | some vs => if decide (vs.length < 2 ^ 62) && isIntB C.c.prog ty
          then some (onceE (.mapDom ta) (Pipeline.Surface.cardOf (vs.map litE))) else none
      | none => none
    | none => none

theorem liftLenSet_sound {ty : TyId} {a : SpockIR.Expr} {ta t : TypedTLA.Expr}
    (ha : Sim C N sc a ta) (h : liftLenSet C ty a ta = some t) :
    Sim C N sc (.mk (.builtin .len [a]) ty) t := by
  unfold liftLenSet at h
  split at h
  · next el he =>
    split at h
    · next vs hv =>
      split at h
      · next hc =>
        cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact sim_lenCard ha he hv hc.1 (isInt_of hc.2)
      · cases h
    · cases h
  · split at h
    · next kt vt he =>
      split at h
      · next vs hv =>
        split at h
        · next hc =>
          cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact sim_lenCardMap ha he hv hc.1 (isInt_of hc.2)
        · cases h
      · cases h
    · cases h

/-- `s.is_empty()` (`len(s) == 0` in the IR) on a set or a map, as `elab` writes it. -/
def liftEmpty (C : Cx) (ty : TyId) (s : SpockIR.Expr) (ts : TypedTLA.Expr) :
    Option TypedTLA.Expr :=
  if isBoolB C ty then
    match setElem C (tyOf s) with
    | some _ => some (.eq ts .setEmpty)
    | none => match mapTys C (tyOf s) with
      | some _ => some (.eq ts .mapEmpty)
      | none => none
  else none

theorem liftEmpty_sound {ty ti tz : TyId} {s : SpockIR.Expr} {ts t : TypedTLA.Expr}
    (hs : Sim C N sc s ts) (h : liftEmpty C ty s ts = some t) :
    Sim C N sc (.mk (.binary .eq (.mk (.builtin .len [s]) ti) (.mk (.int 0) tz)) ty) t := by
  unfold liftEmpty at h
  split at h
  · next hb =>
    split at h
    · next el he => cases h; exact sim_emptySet hs he (isBool_of hb)
    · split at h
      · next kv hm => cases h; exact sim_emptyMap hs hm (isBool_of hb)
      · cases h
  · cases h

/-- `lo..<hi` as `lo..=hi-1` where `hi - 1` cannot overflow (`SimRange`). -/
def liftRangeExcl (C : Cx) (ty : TyId) (a b : SpockIR.Expr) (ta tb : TypedTLA.Expr) :
    Option TypedTLA.Expr :=
  match setElem C ty with
  | some el =>
    if isIntB C.c.prog el && isIntB C.c.prog (tyOf a) then
      match tb with
      | .intLit n =>
        if TypedTLA.inI64b (n - 1) then some (.rangeSet ta (.intLit (n - 1))) else none
      | _ => match b, ta with
        | .mk (.builtin .len [_]) _, .intLit l0 =>
          if decide (0 ≤ l0 ∧ l0 ≤ 2 ^ 62) then some (.rangeSet ta (.sub tb (.intLit 1)))
          else none
        | _, _ => none
    else none
  | none => none

theorem liftRangeExcl_sound {ty : TyId} {a b : SpockIR.Expr} {ta tb t : TypedTLA.Expr}
    (ha : Sim C N sc a ta) (hb : Sim C N sc b tb) (h : liftRangeExcl C ty a b ta tb = some t) :
    Sim C N sc (.mk (.builtin .rangeSetExcl [a, b]) ty) t := by
  unfold liftRangeExcl at h
  split at h
  · next el he =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      split at h
      · next n =>
        split at h
        · next hn =>
          cases h
          exact sim_rangeSetExcl ha (dec_lit hb (TypedTLA.inI64b_iff.1 hn)) he
            (isInt_of hc.1) (isInt_of hc.2)
        · cases h
      · split at h
        · next s ti l0 =>
          split at h
          · next hl =>
            cases h
            simp only [decide_eq_true_eq] at hl
            exact sim_rangeSetExcl ha (dec_len ha hb rfl hl.1 hl.2) he
              (isInt_of hc.1) (isInt_of hc.2)
          · cases h
        · cases h
    · cases h
  · cases h

/-- `min`/`max` of a set of integers. -/
def liftMinMax (C : Cx) (ty : TyId) (mx : Bool) (a : SpockIR.Expr) (ta : TypedTLA.Expr) :
    Option TypedTLA.Expr :=
  match setElem C (tyOf a) with
  | some el => if isIntB C.c.prog el && tyEqv C.c.prog tyFuel el ty && minMaxOk ta
      then some (minMaxE mx ta) else none
  | none => none

theorem liftMinMax_sound {ty : TyId} {mx : Bool} {a : SpockIR.Expr} {ta t : TypedTLA.Expr}
    (ha : Sim C N sc a ta) (h : liftMinMax C ty mx a ta = some t) :
    Sim C N sc (.mk (.builtin (if mx then .max else .min) [a]) ty) t := by
  unfold liftMinMax at h
  split at h
  · next el he =>
    split at h
    · next hc =>
      cases h; simp only [Bool.and_eq_true] at hc
      exact sim_minMax ha he hc.1.1 hc.1.2 hc.2
    · cases h
  · cases h

/-- The lift of a built-in applied to lifted arguments. -/
def liftBuiltin (C : Cx) (ty : TyId) (b : Builtin) (args : List SpockIR.Expr)
    (targs : List TypedTLA.Expr) : Option TypedTLA.Expr :=
  match b, args, targs with
  | .keys, [a], [ta] => match mapTys C (tyOf a) with
    | some (kt, _) => if setElem C ty == some kt then some (.mapDom ta) else none
    | none => none
  | .hasKey, [a, b], [ta, tb] => match mapTys C (tyOf a) with
    | some (kt, _) => if tyOf b == kt && isBoolB C ty then some (.mem tb (.mapDom ta)) else none
    | none => none
  | .len, [a], [ta] =>
    if (seqElem C (tyOf a)).isSome && isIntB C.c.prog ty then some (.seqLen ta)
    else liftLenSet C ty a ta
  | .push, [a, b], [ta, tb] => match seqElem C ty with
    | some el => if tyOf a == ty && tyEqv C.c.prog tyFuel (tyOf b) el then some (.seqAppend ta (.seqSingle tb)) else none
    | none => none
  | .head, [a], [ta] => if seqElem C (tyOf a) == some ty then some (.head ta) else none
  | .tail, [a], [ta] =>
    if (seqElem C ty).isSome && tyOf a == ty then some (.tail ta) else none
  | .slice, [a, b, d], [ta, tb, td] =>
    if (seqElem C ty).isSome && tyOf a == ty && isIntB C.c.prog (tyOf b) &&
        isIntB C.c.prog (tyOf d) then some (.seqSlice ta tb td) else none
  | .rangeSet, [a, b], [ta, tb] => match setElem C ty with
    | some el => if isIntB C.c.prog el && isIntB C.c.prog (tyOf a) && isIntB C.c.prog (tyOf b)
        then some (.rangeSet ta tb) else none
    | none => none
  | .rangeSetExcl, [a, b], [ta, tb] => liftRangeExcl C ty a b ta tb
  | .min, [a], [ta] => liftMinMax C ty false a ta
  | .max, [a], [ta] => liftMinMax C ty true a ta
  | _, _, _ => none

theorem liftBuiltin_sound {ty : TyId} {b : Builtin} {args : List SpockIR.Expr}
    {targs : List TypedTLA.Expr} {t : TypedTLA.Expr} (hs : Sims C N sc args targs)
    (h : liftBuiltin C ty b args targs = some t) : Sim C N sc (.mk (.builtin b args) ty) t := by
  unfold liftBuiltin at h
  split at h <;> try cases h
  · next a ta =>
    split at h
    · next kt vt hm =>
      split at h
      · next he => cases h; exact sim_keys hs.1 hm (by simpa using he)
      · cases h
    · cases h
  · next a b' ta tb =>
    split at h
    · next kt vt hm =>
      split at h
      · next hb' =>
        cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hb'
        exact sim_hasKey hs.1 hs.2.1 hm hb'.1 (isBool_of hb'.2)
      · cases h
    · cases h
  · next a ta =>
    split at h
    · next hb' =>
      cases h; simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hb'
      obtain ⟨⟨el, he⟩, hi⟩ := hb'
      exact sim_lenSeq hs.1 he (isInt_of hi)
    · exact liftLenSet_sound hs.1 h
  · next a b' ta tb =>
    split at h
    · next el he =>
      split at h
      · next hb' =>
        cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hb'
        exact sim_push hs.1 hs.2.1 he hb'.1 hb'.2
      · cases h
    · cases h
  · next a ta =>
    split at h
    · next he => cases h; exact sim_head hs.1 (by simpa using he)
    · cases h
  · next a ta =>
    split at h
    · next hb' =>
      cases h; simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hb'
      obtain ⟨⟨el, he⟩, h1⟩ := hb'
      exact sim_tail hs.1 he h1
    · cases h
  · next a b' d ta tb td =>
    split at h
    · next hb' =>
      cases h; simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hb'
      obtain ⟨⟨⟨⟨el, he⟩, h1⟩, h2⟩, h3⟩ := hb'
      exact sim_slice hs.1 hs.2.1 hs.2.2.1 he h1 (isInt_of h2) (isInt_of h3)
    · cases h
  · next a b' ta tb =>
    split at h
    · next el he =>
      split at h
      · next hb' =>
        cases h; simp only [Bool.and_eq_true] at hb'
        obtain ⟨⟨h1, h2⟩, h3⟩ := hb'
        exact sim_rangeSet hs.1 hs.2.1 he (isInt_of h1) (isInt_of h2) (isInt_of h3)
      · cases h
    · cases h
  · next a b ta tb => exact liftRangeExcl_sound hs.1 hs.2.1 h
  · next a ta => exact liftMinMax_sound (mx := false) hs.1 h
  · next a ta => exact liftMinMax_sound (mx := true) hs.1 h

/-! ### Binder domains -/

/-- The lift of a binder's domain and its element type, `rec` lifting a set expression. -/
def liftDom (C : Cx) (rec : SpockIR.Expr → Option TypedTLA.Expr) :
    SpockIR.Domain → Option (TyId × TypedTLA.Expr)
  | .set e => do
    let te ← rec e
    let el ← setElem C (tyOf e)
    pure (el, te)
  | .type t => match SpockIR.typeVals C.c typeBudget t with
    | .ok vs => if vtBE C.c.prog t vs && chainB vs then
        (qv (.set (bkL C.c.prog vs))).map fun e => (t, e)
      else none
    | .error _ => none
  | .seq _ => none

theorem liftDom_sound {rec : SpockIR.Expr → Option TypedTLA.Expr}
    (hrec : ∀ e t, rec e = some t → Sim C N sc e t) {d : SpockIR.Domain} {el : TyId}
    {td : TypedTLA.Expr} (h : liftDom C rec d = some (el, td)) : SimD C N sc d el td := by
  cases d with
  | set e =>
    simp only [liftDom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨te, hte, el', he, rfl, rfl⟩ := h
    exact simD_set (hrec e te hte) he
  | type t =>
    simp only [liftDom] at h
    split at h
    · next vs hv =>
      split at h
      · next hb =>
        simp only [Bool.and_eq_true] at hb
        obtain ⟨e, he, hq⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        exact simD_type hv hb.1 hb.2 he
      · cases h
    · cases h
  | seq e => simp [liftDom] at h

/-! ### Updates -/

/-- An IR update list with its keys and values lifted by `rec`; tuple components are refused. -/
def mkUps (rec : SpockIR.Expr → Option TypedTLA.Expr) :
    List (List PathStep × SpockIR.Expr) → Option (List Up)
  | [] => some []
  | (path, v) :: rest => do
    let ps ← path.mapM fun
      | .field i => some (PStep.field i)
      | .index k => (rec k).map (PStep.index k)
      | .component _ => none
    let tv ← rec v
    let us ← mkUps rec rest
    pure ({ path := ps, v := v, tv := tv } :: us)

theorem mkUps_sound {rec : SpockIR.Expr → Option TypedTLA.Expr}
    (hrec : ∀ e t, rec e = some t → Sim C N sc e t) : ∀ {ups : List (List PathStep × SpockIR.Expr)}
    {us : List Up}, mkUps rec ups = some us → us.map Up.ir = ups ∧ ∀ u ∈ us, u.Ok C N sc
  | [], us, h => by simp [mkUps] at h; subst h; simp
  | (path, v) :: rest, us, h => by
    simp only [mkUps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ps, hps, tv, htv, us', hus, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mkUps_sound hrec hus
    have key : ∀ {path : List PathStep} {ps : List PStep}, path.mapM (fun
        | .field i => some (PStep.field i)
        | .index k => (rec k).map (PStep.index k)
        | .component _ => none) = some ps →
        ps.map PStep.ir = path ∧ ∀ s ∈ ps, match s with
          | .field _ => True
          | .index k tk => Sim C N sc k tk := by
      intro path
      induction path with
      | nil => intro ps h; simp at h; subst h; simp
      | cons st path ih =>
        intro ps h
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at h
        obtain ⟨s', hs', ps', hps', rfl⟩ := h
        obtain ⟨ih1, ih2⟩ := ih hps'
        cases st with
        | field i =>
          simp only [Option.some.injEq] at hs'; subst hs'
          exact ⟨by simp [PStep.ir, ih1], by simpa using ih2⟩
        | index k =>
          obtain ⟨tk, htk, rfl⟩ := Option.map_eq_some_iff.1 hs'
          exact ⟨by simp [PStep.ir, ih1], by simpa using ⟨hrec k tk htk, ih2⟩⟩
        | component i => simp at hs'
    obtain ⟨k1, k2⟩ := key hps
    refine ⟨by simp [Up.ir, k1, h1], ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨k2, hrec v tv htv⟩
    · exact h2 u hu

/-- The arm of constructor `ci.1` (number `ci.2`) of a match expression, `rec` lifting its body:
the name of its payload and its body with its fields bound (`sim_matchE`). -/
def liftArmE (C : Cx) (N k : Nat) (sc : Scope) (ty : TyId) (pv : Var)
    (arms : List (SpockIR.Pattern × SpockIR.Expr))
    (rec : Scope → SpockIR.Expr → Option TypedTLA.Expr) (ci : SpockIR.Ctor × Nat) :
    Option (Var × TypedTLA.Expr) :=
  match armFor ci.2 ci.1.fields.length arms with
  | some (some bs, body) => do
    let ftys := ci.1.fields.map (·.ty)
    let tb ← rec (bindScope k ftys sc bs) body
    if bindsOk N k pv [] ftys sc bs && tyEqv C.c.prog tyFuel (tyOf body) ty then
      some (if bs.isEmpty then "_" else pv, letFieldsE ci.1.fields.length pv (fieldVars k bs) tb)
    else none
  | _ => none

theorem liftArmE_sound {N k : Nat} {sc : Scope} {ty : TyId} {pv : Var}
    {arms : List (SpockIR.Pattern × SpockIR.Expr)}
    {rec : Scope → SpockIR.Expr → Option TypedTLA.Expr}
    (hrec : ∀ sc' e t, rec sc' e = some t → Sim C N sc' e t) {c : SpockIR.Ctor} {i : Nat}
    {br : Var × TypedTLA.Expr} (h : liftArmE C N k sc ty pv arms rec (c, i) = some br) :
    ∃ bs body tb, armFor i c.fields.length arms = some (some bs, body) ∧
      bindsOk N k pv [] (c.fields.map (·.ty)) sc bs = true ∧
      Sim C N (bindScope k (c.fields.map (·.ty)) sc bs) body tb ∧
      tyEqv C.c.prog tyFuel (tyOf body) ty = true ∧
      br = (if bs.isEmpty then "_" else pv, letFieldsE c.fields.length pv (fieldVars k bs) tb) := by
  unfold liftArmE at h
  split at h
  · next bs body ha =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tb, htb, h⟩ := h
    split at h
    · next hc =>
      cases h; simp only [Bool.and_eq_true] at hc
      exact ⟨bs, body, tb, ha, hc.1, hrec _ _ _ htb, hc.2, rfl⟩
    · cases h
  · cases h

/-! ### The lift -/

/-- **The proved lift** of `e`, on a frame of `N` locals with scope `sc`, at inline depth `k`;
`f` bounds the recursion. -/
def liftP (C : Cx) : Nat → Nat → Nat → Scope → SpockIR.Expr → Option TypedTLA.Expr
  | 0, _, _, _, _ => none
  | f + 1, k, N, sc, .mk kind ty =>
    let r := liftP C f k N sc
    match kind with
    | .bool b => if isBoolB C ty then some (.boolLit b) else none
    | .int n => if isIntB C.c.prog ty then some (.intLit n) else none
    | .atom d i => if vtB C.c.prog ty (.atom d i) then some (.atomLit i) else none
    | .const c => match C.c.consts[c]? with
      | some v => if vtB C.c.prog ty v then qv (bk C.c.prog v) else none
      | none => none
    | .local_ l => match sc.lookup l with
      | some (x, t) => if tyEqv C.c.prog tyFuel t ty then some (.var x) else none
      | none => none
    | .field a i => do
      let ta ← r a
      let ts ← fieldTys C (tyOf a)
      let u ← ts[i]?
      if tyEqv C.c.prog tyFuel u ty then some (Pipeline.fld i ts.length ta) else none
    | .component a i => do
      let ta ← r a
      let ts ← fieldTys C (tyOf a)
      let u ← ts[i]?
      if tyEqv C.c.prog tyFuel u ty then some (Pipeline.fld i ts.length ta) else none
    | .index a b => do
      let ta ← r a
      let tb ← r b
      match seqElem C (tyOf a) with
      | some el => if tyEqv C.c.prog tyFuel el ty && isIntB C.c.prog (tyOf b) then some (.seqIdx ta tb) else none
      | none => match mapTys C (tyOf a) with
        | some (kt, vt) => if tyEqv C.c.prog tyFuel vt ty && tyEqv C.c.prog tyFuel (tyOf b) kt then some (.mapIdx ta tb) else none
        | none => none
    | .unary .not a => do
      let ta ← r a
      if isBoolB C ty then some (.not ta) else none
    | .unary .neg a => do
      let ta ← r a
      if isIntB C.c.prog ty then some (.sub (.intLit 0) ta) else none
    | .binary op a b =>
      let gen : Option TypedTLA.Expr := do
        let ta ← r a
        let tb ← r b
        liftBin C k sc ty op a b ta tb
      match lenZero op a b with
      | some s => ((r s).bind (liftEmpty C ty s)).orElse fun _ => gen
      | none => gen
    | .builtin b args => do
      let targs ← args.mapM r
      liftBuiltin C ty b args targs
    | .call fid args => do
      let fn ← C.c.prog.fns[fid]?
      let targs ← args.mapM r
      if fn.recursive then
        let okTys := tyEqvL C.c.prog tyFuel (args.map tyOf) (paramTys fn) &&
          tyEqv C.c.prog tyFuel (tyOf fn.body) ty
        match C.recs.lookup fid with
        | some g => if okTys then some (.call g (Pipeline.tup targs)) else none
        | none =>
          if !C.stack.contains fid then
            -- As `elab`: the outermost call is inlined, with the function on the stack.
            let xs := paramVars (k + 1) args.length
            let body ← liftP { C with stack := fid :: C.stack } f (k + 1) fn.locals.length
              (paramScope 0 xs (args.map tyOf)) fn.body
            if tyEqv C.c.prog tyFuel (tyOf fn.body) ty && decide xs.Nodup && xs.all (unused sc) then
              some (letsE (xs.zip targs) body)
            else none
          else
          let g := recName fn
          let x := nm (k + 1) "args"
          let xs := paramVars (k + 1) fn.params
          let B ← liftP (withRec C fid g) f (k + 1) fn.locals.length
            (paramScope 0 xs (paramTys fn)) fn.body
          if okTys && decide xs.Nodup && !xs.contains x && C.recs.all (·.2 != g) then
            some (.letRec g x (letsE (unpackE x xs) B) (.call g (Pipeline.tup targs)))
          else none
      else
      let xs := paramVars (k + 1) args.length
      let body ← liftP C f (k + 1) fn.locals.length (paramScope 0 xs (args.map tyOf)) fn.body
      if !fn.recursive && tyEqv C.c.prog tyFuel (tyOf fn.body) ty && decide xs.Nodup && xs.all (unused sc) then
        some (letsE (xs.zip targs) body)
      else none
    | .match_ scrut arms => do
      let ts ← r scrut
      let (_, cs) ← variantOf C (tyOf scrut)
      let brs ← cs.zipIdx.mapM
        (liftArmE C N k sc ty (nm k "p") arms (fun sc' e => liftP C f k N sc' e))
      if unused sc (nm k "m") && unused sc (nm k "p") && unused sc "_" then
        some (Pipeline.Surface.matchChain (nm k "m") ts brs)
      else none
    | .ite a b d => do
      let ta ← r a
      let tb ← r b
      let td ← r d
      if tyEqv C.c.prog tyFuel (tyOf b) ty && tyEqv C.c.prog tyFuel (tyOf d) ty then some (.ite ta tb td) else none
    | .let_ l a b => do
      let x := localVar k l
      let ta ← r a
      let tb ← liftP C f k N ((l, x, tyOf a) :: sc) b
      if decide (l < N) && freshFor sc l x && tyEqv C.c.prog tyFuel (tyOf b) ty then some (.letIn x ta tb) else none
    | .struct d es => do
      let ts ← es.mapM r
      if structTy C ty d (es.map tyOf) then some (Pipeline.tup ts) else none
    | .tuple es => do
      let ts ← es.mapM r
      if tupleTy C ty (es.map tyOf) then some (Pipeline.tup ts) else none
    | .ctor d i es => do
      let ts ← es.mapM r
      if ctorTy C ty d i (es.map tyOf) then
        some (Pipeline.Surface.inject i (nCtors C.c.prog d) (Pipeline.Surface.payloadOf ts))
      else none
    | .set es => do
      let ts ← es.mapM r
      let el ← setElem C ty
      if allTy C.c.prog es el then some (Pipeline.setOf ts) else none
    | .seq es => do
      let ts ← es.mapM r
      let el ← seqElem C ty
      if allTy C.c.prog es el then some (Pipeline.Surface.Seq.lit ts) else none
    | .map es => do
      let tks ← (es.map Prod.fst).mapM r
      let tvs ← (es.map Prod.snd).mapM r
      let (kt, vt) ← mapTys C ty
      if es.all (fun q => tyEqv C.c.prog tyFuel (tyOf q.1) kt && tyEqv C.c.prog tyFuel (tyOf q.2) vt)
      then some (mapLitE .mapEmpty tks tvs) else none
    | .update b ups => do
      let tb ← r b
      let us ← mkUps r ups
      if tyEqv C.c.prog tyFuel (tyOf b) ty && unused sc (nm k "b") then liftU C (nm k "b") f tb (tyOf b) us else none
    | .quant ex ((l, d) :: b :: rest) body =>
      r (.mk (.quant ex [(l, d)] (.mk (.quant ex (b :: rest) body) ty)) ty)
    | .quant ex [(l, d)] body => do
      let (el, td) ← liftDom C r d
      let x := localVar k l
      let tb ← liftP C f k N ((l, x, el) :: sc) body
      if decide (l < N) && freshFor sc l x && isBoolB C ty then
        some (if ex then .existsIn x td tb else .forallIn x td tb)
      else none
    | .setOf [(l₁, .type t), (l₂, d)] filt v => match SpockIR.typeVals C.c typeBudget t with
      | .ok vs => do
        let cs ← qvL (bkL C.c.prog vs)
        let x₁ := localVar k l₁
        let (el, td) ← liftDom C (liftP C f k N ((l₁, x₁, t) :: sc)) d
        let x₂ := localVar k l₂
        let tp ← filt.elim (some (.boolLit true)) (liftP C f k N ((l₂, x₂, el) :: (l₁, x₁, t) :: sc))
        let tv ← liftP C f k N ((l₂, x₂, el) :: (l₁, x₁, t) :: sc) v
        let vt ← setElem C ty
        if vtBE C.c.prog t vs && decide (l₁ < N) && freshFor sc l₁ x₁ && decide (l₂ < N) &&
            freshFor ((l₁, x₁, t) :: sc) l₂ x₂ && tyEqv C.c.prog tyFuel (tyOf v) vt then
          some (unionE x₁ cs (.comp x₂ td tp tv))
        else none
      | .error _ => none
    | .setOf [(l, d)] filt v => do
      let (el, td) ← liftDom C r d
      let x := localVar k l
      let tp ← filt.elim (some (.boolLit true)) (liftP C f k N ((l, x, el) :: sc))
      let tv ← liftP C f k N ((l, x, el) :: sc) v
      let vt ← setElem C ty
      if decide (l < N) && freshFor sc l x && tyEqv C.c.prog tyFuel (tyOf v) vt then
        some (.comp x td tp tv)
      else none
    | .mapOf l d v => do
      let (el, td) ← liftDom C r d
      let x := localVar k l
      let tv ← liftP C f k N ((l, x, el) :: sc) v
      let (kt, vt) ← mapTys C ty
      if decide (l < N) && freshFor sc l x && kt == el && tyEqv C.c.prog tyFuel (tyOf v) vt then
        some (.mapOf x td tv)
      else none
    | .choose l d p => do
      let (el, td) ← liftDom C r d
      let x := localVar k l
      let tp ← liftP C f k N ((l, x, el) :: sc) p
      if decide (l < N) && freshFor sc l x && tyEqv C.c.prog tyFuel el ty then some (.choose x td tp) else none
    | _ => none

/-- Peel the `do` blocks of `liftP` into hypotheses. -/
macro "peel" h:ident : tactic =>
  `(tactic| simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at $h:ident)

/-- **The proved lift is sound.** -/
theorem liftP_sound : ∀ {C : Cx} (f k N : Nat) (sc : Scope) (e : SpockIR.Expr) (t : TypedTLA.Expr),
    liftP C f k N sc e = some t → Sim C N sc e t
  | _, 0, _, _, _, _, _, h => by simp [liftP] at h
  | C, f + 1, k, N, sc, .mk kind ty, t, h => by
    have ihC : ∀ {C' : Cx} {k N sc e t}, liftP C' f k N sc e = some t → Sim C' N sc e t :=
      fun {C' k N sc e t} h => liftP_sound f k N sc e t h
    have ih : ∀ {k N sc e t}, liftP C f k N sc e = some t → Sim C N sc e t :=
      fun {k N sc e t} h => liftP_sound f k N sc e t h
    have r : ∀ e t, liftP C f k N sc e = some t → Sim C N sc e t := fun e t h => ih h
    cases kind with
    | bool b =>
      simp only [liftP] at h
      split at h
      · next hb => cases h; exact sim_bool (isBool_of hb)
      · cases h
    | int n =>
      simp only [liftP] at h
      split at h
      · next hb => cases h; exact sim_int hb
      · cases h
    | atom d i =>
      simp only [liftP] at h
      split at h
      · next hb => cases h; exact sim_atom hb
      · cases h
    | const c =>
      simp only [liftP] at h
      split at h
      · next v hv =>
        split at h
        · next hb => exact sim_const hv hb h
        · cases h
      · cases h
    | local_ l =>
      simp only [liftP] at h
      split at h
      · next x t' hl =>
        split at h
        · next he => cases h; exact (sim_local hl).retype he
        · cases h
      · cases h
    | field a i =>
      simp only [liftP] at h
      peel h
      obtain ⟨ta, ha, ts, hts, u, hu, h⟩ := h
      split at h
      · next hi => cases h; exact (sim_field (r a ta ha) hts hu).retype hi
      · cases h
    | component a i =>
      simp only [liftP] at h
      peel h
      obtain ⟨ta, ha, ts, hts, u, hu, h⟩ := h
      split at h
      · next hi => cases h; exact (sim_component (r a ta ha) hts hu).retype hi
      · cases h
    | index a b =>
      simp only [liftP] at h
      peel h
      obtain ⟨ta, ha, tb, hb, h⟩ := h
      split at h
      · next el he =>
        split at h
        · next hc =>
          cases h; simp only [Bool.and_eq_true] at hc
          obtain ⟨h1, hi⟩ := hc
          exact (sim_indexSeq (r a ta ha) (r b tb hb) he (isInt_of hi)).retype h1
        · cases h
      · split at h
        · next kt vt hm =>
          split at h
          · next hc =>
            cases h; simp only [Bool.and_eq_true] at hc
            obtain ⟨h1, hk⟩ := hc
            exact (sim_indexMap (r a ta ha) (r b tb hb) hm hk).retype h1
          · cases h
        · cases h
    | unary op a =>
      simp only [liftP] at h
      cases op with
      | not =>
        peel h
        obtain ⟨ta, ha, h⟩ := h
        split at h
        · next hb => cases h; exact sim_not (r a ta ha) (isBool_of hb)
        · cases h
      | neg =>
        peel h
        obtain ⟨ta, ha, h⟩ := h
        split at h
        · next hb => cases h; exact sim_neg (r a ta ha) hb
        · cases h
    | binary op a b =>
      have gen : ∀ {t}, (do
          let ta ← liftP C f k N sc a
          let tb ← liftP C f k N sc b
          liftBin C k sc ty op a b ta tb) = some t → Sim C N sc (.mk (.binary op a b) ty) t := by
        intro t h
        peel h
        obtain ⟨ta, ha, tb, hb, h⟩ := h
        exact liftBin_sound (r a ta ha) (r b tb hb) h
      simp only [liftP] at h
      split at h
      · next s hz =>
        obtain ⟨ti, tz, rfl, rfl, rfl⟩ := lenZero_eq hz
        cases he : (liftP C f k N sc s).bind (liftEmpty C ty s) with
        | some t' =>
          rw [he] at h
          cases h
          obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.1 he
          exact liftEmpty_sound (r s ts hs) he
        | none =>
          rw [he] at h
          exact gen h
      · exact gen h
    | builtin b args =>
      simp only [liftP] at h
      peel h
      obtain ⟨targs, hargs, h⟩ := h
      exact liftBuiltin_sound (sims_of_mapM r hargs) h
    | call fid args =>
      simp only [liftP] at h
      peel h
      obtain ⟨fn, hfn, targs, hargs, h⟩ := h
      have hs := simL_of_sims (sims_of_mapM r hargs)
      cases hrec : fn.recursive
      · simp only [hrec, Bool.false_eq_true, ↓reduceIte] at h
        peel h
        obtain ⟨body, hbody, h⟩ := h
        split at h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            List.all_eq_true] at hc
          obtain ⟨⟨⟨-, hty⟩, hnd⟩, hu⟩ := hc
          exact (sim_call hfn (sims_of_mapM r hargs) (by simp [paramVars]) hnd hu (ih hbody)
            rfl).retype hty
        · cases h
      · simp only [hrec, ↓reduceIte] at h
        split at h
        · next g hg =>
          split at h
          · next hc =>
            cases h
            simp only [Bool.and_eq_true] at hc
            exact sim_recCall hfn hrec (mem_of_lookup₂ hg) hs hc.1 hc.2
          · cases h
        · next hg =>
          split at h
          · next hst =>
            peel h
            obtain ⟨body, hbody, h⟩ := h
            split at h
            · next hc =>
              cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
              obtain ⟨⟨hty, hnd⟩, hu⟩ := hc
              have hb := ihC hbody
              exact (sim_call (C := C) hfn (sims_of_mapM r hargs) (by simp [paramVars]) hnd hu
                hb.unstack rfl).retype hty
            · cases h
          peel h
          obtain ⟨B, hB, h⟩ := h
          split at h
          · next hc =>
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
              List.all_eq_true, bne_iff_ne, ne_eq] at hc
            obtain ⟨⟨⟨⟨hpt, hty⟩, hnd⟩, hx⟩, hfr⟩ := hc
            exact sim_letRec hfn hrec hs hpt (ihC hB) hnd (by simp [paramVars])
              (by simpa using hx) (fun h y hy e => hfr (h, y) hy e) hty
          · cases h
    | match_ scrut arms =>
      simp only [liftP] at h
      peel h
      obtain ⟨ts, hs, ⟨d, cs⟩, hv, brs, hbrs, h⟩ := h
      split at h
      · next hc =>
        cases h; simp only [Bool.and_eq_true] at hc
        obtain ⟨hl, hg⟩ := mapM_option_get hbrs
        simp only [List.length_zipIdx] at hl
        refine sim_matchE (k := k) (r scrut ts hs) hv hc.1.1 hc.1.2 hc.2 (fun i c hci => ?_) hl
        have hi : i < cs.length := (List.getElem?_eq_some_iff.1 hci).1
        have hz : (cs.zipIdx)[i]'(by simpa using hi) = (c, i) := by
          simp [List.getElem_zipIdx, (List.getElem?_eq_some_iff.1 hci).2]
        have := hg i (by simpa using hi) (by omega)
        rw [hz] at this
        obtain ⟨bs, body, tb, ha, hok, hsim, hty, hbr⟩ :=
          liftArmE_sound (fun sc' e t h => ih h) this
        refine ⟨bs, body, tb, ha, hok, hsim, hty, ?_⟩
        rw [← hbr, List.getElem?_eq_getElem (show i < brs.length by omega)]
      · cases h
    | ite a b d =>
      simp only [liftP] at h
      peel h
      obtain ⟨ta, ha, tb, hb, td, hd, h⟩ := h
      split at h
      · next hc =>
        cases h; simp only [Bool.and_eq_true] at hc
        exact sim_ite (r a ta ha) (r b tb hb) (r d td hd) hc.1 hc.2
      · cases h
    | let_ l a b =>
      simp only [liftP] at h
      peel h
      obtain ⟨ta, ha, tb, hb, h⟩ := h
      split at h
      · next hc =>
        cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hl, hf⟩, hty⟩ := hc
        exact (sim_let (r a ta ha) hl hf (ih hb) rfl).retype hty
      · cases h
    | struct d es =>
      simp only [liftP] at h
      peel h
      obtain ⟨ts, hts, h⟩ := h
      split at h
      · next hc => cases h; exact sim_struct (simL_of_sims (sims_of_mapM r hts)) hc
      · cases h
    | tuple es =>
      simp only [liftP] at h
      peel h
      obtain ⟨ts, hts, h⟩ := h
      split at h
      · next hc => cases h; exact sim_tuple (simL_of_sims (sims_of_mapM r hts)) hc
      · cases h
    | ctor d i es =>
      simp only [liftP] at h
      peel h
      obtain ⟨ts, hts, h⟩ := h
      split at h
      · next hc => cases h; exact sim_ctor (simL_of_sims (sims_of_mapM r hts)) hc
      · cases h
    | set es =>
      simp only [liftP] at h
      peel h
      obtain ⟨ts, hts, el, he, h⟩ := h
      split at h
      · next hc => cases h; exact sim_setLit (simL_of_sims (sims_of_mapM r hts)) he hc
      · cases h
    | seq es =>
      simp only [liftP] at h
      peel h
      obtain ⟨ts, hts, el, he, h⟩ := h
      split at h
      · next hc => cases h; exact sim_seqLit (simL_of_sims (sims_of_mapM r hts)) he hc
      · cases h
    | map es =>
      simp only [liftP] at h
      peel h
      obtain ⟨tks, hks, tvs, hvs, ⟨kt, vt⟩, he, h⟩ := h
      split at h
      · next hc =>
        cases h
        simp only [List.all_eq_true, Bool.and_eq_true] at hc
        exact sim_mapLit (sims_of_mapM r hks) (sims_of_mapM r hvs) he hc
      · cases h
    | update b ups =>
      simp only [liftP] at h
      peel h
      obtain ⟨tb, hb, us, hus, h⟩ := h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨h1, h2⟩ := mkUps_sound r hus
        rw [← h1]
        exact (sim_update (r b tb hb) hc.2 h h2 rfl).retype hc.1
      · cases h
    | quant ex bs body =>
      simp only [liftP] at h
      match bs, h with
      | [(l, d)], h =>
        peel h
        obtain ⟨⟨el, td⟩, hd, tb, hb, h⟩ := h
        split at h
        · next hc =>
          cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨hl, hf⟩, hbool⟩ := hc
          exact sim_quant (liftDom_sound r hd) hl hf (ih hb) (isBool_of hbool)
        · cases h
      | [], h => cases h
      | (l, d) :: b :: rest, h =>
        intro n fuel δ ρ env w hR hw
        untype hw
        have := ih h (n + 2) fuel δ ρ env w hR (by rw [evalF_ty]; exact Pipeline.IR.quant_split hw)
        simpa [tyOf] using this
    | setOf bs filt v =>
      match bs, h with
      | [(l, d)], h =>
        simp only [liftP] at h
        peel h
        obtain ⟨⟨el, td⟩, hd, tp, hp, tv, hv, vt, hvt, h⟩ := h
        have hp : SimFilt C N ((l, localVar k l, el) :: sc) filt tp := by
          cases filt with
          | some p => exact ih hp
          | none => exact (Option.some.inj hp).symm
        split at h
        · next hc =>
          cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨hl, hf⟩, he⟩ := hc
          exact sim_setOf (liftDom_sound r hd) hl hf hp (ih hv) hvt he
        · cases h
      | [(l₁, d₁), (l₂, d)], h =>
        cases d₁ with
        | type t =>
          simp only [liftP] at h
          split at h
          · next vs htv =>
            peel h
            obtain ⟨cs, hq, ⟨el, td⟩, hd, tp, hp, tv, hv, vt, he, h⟩ := h
            have hp : SimFilt C N ((l₂, localVar k l₂, el) :: (l₁, localVar k l₁, t) :: sc)
                filt tp := by
              cases filt with
              | some p => exact ih hp
              | none => exact (Option.some.inj hp).symm
            split at h
            · next hc =>
              cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨⟨⟨hb, hl₁⟩, hf₁⟩, hl⟩, hf⟩, hvt⟩ := hc
              exact sim_setOf2 htv hb hq hl₁ hf₁ (liftDom_sound (fun e t h => ih h) hd) hl hf hp
                (ih hv) he hvt
            · cases h
          · cases h
        | set _ => simp [liftP] at h
        | seq _ => simp [liftP] at h
      | [], h => simp [liftP] at h
      | _ :: _ :: _ :: _, h => simp [liftP] at h
    | mapOf l d v =>
      simp only [liftP] at h
      peel h
      obtain ⟨⟨el, td⟩, hd, tv, hv, ⟨kt, vt⟩, hm, h⟩ := h
      split at h
      · next hc =>
        cases h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨hl, hf⟩, rfl⟩, he⟩ := hc
        exact sim_mapOf (liftDom_sound r hd) hl hf (ih hv) hm he
      · cases h
    | choose l d p =>
      simp only [liftP] at h
      peel h
      obtain ⟨⟨el, td⟩, hd, tp, hp, h⟩ := h
      split at h
      · next hc =>
        cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hl, hf⟩, he⟩ := hc
        exact (sim_choose (liftDom_sound r hd) hl hf (ih hp)).retype he
      · cases h
    | _ => simp [liftP] at h

end Pipeline.Lowering
