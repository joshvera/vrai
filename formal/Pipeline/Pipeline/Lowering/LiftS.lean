import Pipeline.Lowering.SimS
import Pipeline.Lowering.SimMatch
import Pipeline.Lowering.SimMaps

/-!
# The lift of IR steps (F0020, L4)

`liftSW` reads an IR step as a Typed TLA action in `elabModel`'s layout (`SimS.lean` states
what that means), with expressions read by a given lift `lp`; `liftSW_sound` proves it does
whenever `lp` is sound. `liftP` instantiates `lp` with itself (`liftS`), and reads `enabled`
with the restricted form (`en`): no `match`, no choice of a map, and calls of actions only
in tail position, the forms whose order of outcomes `SimEn` follows.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM evalActionM evalActionsM Action Cfg)
open SpockIR (Ctx Env LocalId evalF evalsF domainF TyId Program M Step stepD anyD semAt Prog
  collect outs outsF actionD)
open Pipeline.IR (NoErr noErr_lift noErr_oneOf noErr_or bind_ok pure_ok sortVals_inc)
open Composed (Act)

/-! ### The executable lift -/

/-- The rest of a caller after a call bound to `l` only yields it. -/
def tailOf (l : LocalId) : Step → Bool
  | .yield (.mk (.local_ l') _) => l' == l
  | _ => false

/-- **The lift of a step** on the frame `ls`, its scope `sc`, under the continuation `κ` whose
environment property reads the names `U`, the yields of type `ty`. `k` is the inlining depth,
which names the variables; `none` where a rule does not apply or a check fails. -/
def liftSW (C : Cx) (lp : Nat → Nat → Scope → SpockIR.Expr → Option TypedTLA.Expr)
    (en : Bool) : Nat → Nat → List SpockIR.Local → Scope → List Var → Kont → TyId → Step →
    Option Action
  | 0, _, _, _, _, _, _, _ => none
  | f + 1, k, ls, sc, U, κ, ty, st =>
    let r := lp k ls.length sc
    match st with
    | .yield e => do
      let t ← r e
      if tyEqv C.c.prog tyFuel (tyOf e) ty then some (κ.ap t) else none
    | .stop => some (.any [])
    | .let_ l v s => do
      let x := localVar k l
      let tv ← r v
      let a ← liftSW C lp en f k ls ((l, x, tyOf v) :: sc) U κ ty s
      if decide (l < ls.length) && freshFor sc l x && !U.contains x then some (.letAct x tv a)
      else none
    | .oneOf l d s => match mapsDom d with
      | some (dk, dr, mty) => if en then none else do
        -- A map from a closed set of keys: one choice per key, as `elabModel` writes it.
        let tk ← r dk
        let tr ← r dr
        let kt ← setElem C (tyOf dk)
        let vt ← setElem C (tyOf dr)
        let mt ← setElem C mty
        let (kt', vt') ← mapTys C mt
        let .ok (.set kvs) := TypedTLA.evalM cfgE .empty (fun _ => none) tk | none
        let kes ← qvL kvs
        let x := localVar k l
        let ps := pickVars k l kes.length
        let a ← liftSW C lp en f k ls ((l, x, mt) :: sc) U κ ty s
        if decide (l < ls.length) && freshFor sc l x && !U.contains x && closedB tk &&
            kt == kt' && vt == vt' && decide ps.Nodup &&
            ps.all (fun p => unused sc p && !U.contains p && p != x) then
          some (pickAll tr ps (.letAct x (mapChain kes ps) a))
        else none
      | none => do
        let (el, td) ← liftDom C r d
        let x := localVar k l
        let a ← liftSW C lp en f k ls ((l, x, el) :: sc) U κ ty s
        if decide (l < ls.length) && freshFor sc l x && !U.contains x then some (.oneOf x td a)
        else none
    | .any bs => do
      let as ← bs.mapM (liftSW C lp en f k ls sc U κ ty)
      some (.any as)
    | .ite cnd t .stop => do
      let tc ← r cnd
      let aT ← liftSW C lp en f k ls sc U κ ty t
      some (.req tc aT)
    | .ite cnd t e => do
      let tc ← r cnd
      let aT ← liftSW C lp en f k ls sc U κ ty t
      let ae ← liftSW C lp en f k ls sc U κ ty e
      some (.any [.req tc aT, .req (.not tc) ae])
    | .bind l a args s => if en && !(tailOf l s) then none else do
      let act ← C.c.prog.actions[a]?
      let lc ← ls[l]?
      let targs ← args.mapM r
      let y := localVar k l
      let ar ← liftSW C lp en f k ls ((l, y, lc.ty) :: sc) U κ ty s
      let xs := paramVars (k + 1) args.length
      let U' := U ++ sc.map (·.2.1)
      let body ← liftSW C lp en f (k + 1) act.locals (paramScope 0 xs (args.map tyOf)) U'
        (.bind y ar) lc.ty act.body
      if decide (l < ls.length) && freshFor sc l y && !U.contains y && decide xs.Nodup &&
          xs.all (unused sc) && xs.all (fun x => !U'.contains x) then
        some (letsA (xs.zip targs) body)
      else none
    | .match_ scrut arms => if en then none else do
      let ts ← r scrut
      let (_, cs) ← variantOf C (tyOf scrut)
      let (sv, pv, tmp) := (nm k "s", nm k "p", nm k "m")
      match reqLetOf arms with
      | some (i, _) =>
        let c ← cs[i]?
        let (some bs, body) ← armFor i c.fields.length arms | none
        let b ← liftSW C lp en f k ls (bindScope k (c.fields.map (·.ty)) sc bs) U κ ty body
        if decide (1 < cs.length) && bindsOk ls.length k pv U (c.fields.map (·.ty)) sc bs &&
            unused sc sv && !U.contains sv && unused sc pv && !U.contains pv then
          some (.letAct sv ts (matchBranch tmp sv pv cs.length i c.fields.length (fieldVars k bs) b))
        else none
      | none =>
      let brs ← cs.zipIdx.mapM fun (c, i) => do
        let ftys := c.fields.map (·.ty)
        let (some bs, body) ← armFor i c.fields.length arms | none
        let b ← liftSW C lp en f k ls (bindScope k ftys sc bs) U κ ty body
        if bindsOk ls.length k pv U ftys sc bs then
          some (matchBranch tmp sv pv cs.length i c.fields.length (fieldVars k bs) b)
        else none
      if unused sc sv && !U.contains sv && unused sc pv && !U.contains pv then
        some (.letAct sv ts (.any brs))
      else none
    | _ => none

theorem simSs_of_mapM {N : Nat} {sc : Scope} {U : List Var} {κ : Kont} {ty fty : TyId}
    {g : Step → Option Action} (hg : ∀ b a, g b = some a → SimS C N sc U κ ty fty b a) :
    ∀ {bs : List Step} {as : List Action}, bs.mapM g = some as → SimSs C N sc U κ ty fty bs as
  | [], as, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; trivial
  | b :: bs, as, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    exact ⟨hg b a ha, simSs_of_mapM hg has⟩

/-- **The lift of steps is sound.** -/
theorem liftSW_sound {lp : Nat → Nat → Scope → SpockIR.Expr → Option TypedTLA.Expr} {en : Bool}
    (hlp : ∀ {k N sc e t}, lp k N sc e = some t → Sim C N sc e t) :
    ∀ (f k : Nat) (ls : List SpockIR.Local) (sc : Scope) (U : List Var)
    (κ : Kont) (ty fty : TyId) (st : Step) (a : Action),
    liftSW C lp en f k ls sc U κ ty st = some a → SimS C ls.length sc U κ ty fty st a
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [liftSW] at h
  | f + 1, k, ls, sc, U, κ, ty, fty, st, a, h => by
    have ih : ∀ {k ls sc U κ ty st a}, liftSW C lp en f k ls sc U κ ty st = some a →
        SimS C ls.length sc U κ ty fty st a :=
      fun h => liftSW_sound hlp f _ _ _ _ _ _ fty _ _ h
    have hr : ∀ {e t}, lp k ls.length sc e = some t → Sim C ls.length sc e t := hlp
    cases st with
    | yield e =>
      simp only [liftSW] at h; peel h
      obtain ⟨t, ht, h⟩ := h
      split at h
      · next he => cases h; exact simS_yield (hr ht) he
      · cases h
    | stop => simp only [liftSW, Option.some.injEq] at h; subst h; exact simS_stop
    | let_ l v s =>
      simp only [liftSW] at h; peel h
      obtain ⟨tv, htv, a', ha', h⟩ := h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        exact simS_let hc.1.1 hc.1.2 (not_mem_of_contains hc.2) (hr htv) (ih ha')
      · cases h
    | oneOf l d s =>
      cases hmd : mapsDom d with
      | some q =>
        obtain ⟨dk, dr, mty⟩ := q
        have hd := mapsDom_some hmd
        simp only [liftSW, hmd] at h
        split at h
        · cases h
        peel h
        obtain ⟨tk, htk, tr, htr, kt, hkt, vt, hvt, mt, -, ⟨kt', vt'⟩, hm, h⟩ := h
        split at h
        · next kvs hkv =>
          peel h
          obtain ⟨kes, hq, a', ha', h⟩ := h
          split at h
          · next hc =>
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
              List.all_eq_true, bne_iff_ne, ne_eq] at hc
            obtain ⟨⟨⟨⟨⟨⟨⟨hl, hf⟩, hx⟩, hkc⟩, rfl⟩, rfl⟩, hn⟩, hps⟩ := hc
            subst hd
            have hm' : C.c.prog.tys[mt]? = some (.map kt vt) := by
              unfold mapTys at hm; split at hm
              · next k' v' ht => cases hm; exact ht
              · cases hm
            exact simS_maps hl hf (not_mem_of_contains hx) (hr htk) (hr htr) hkt hvt hm' hkc hkv
              hq (by simp [pickVars]) hn
              (fun p hp => ⟨(hps p hp).1.1, not_mem_of_contains (hps p hp).1.2, (hps p hp).2⟩)
              (ih ha')
          · cases h
        · cases h
      | none =>
        simp only [liftSW, hmd] at h; peel h
        obtain ⟨⟨el, td⟩, hd, a', ha', h⟩ := h
        split at h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
          exact simS_oneOf hc.1.1 hc.1.2 (not_mem_of_contains hc.2)
            (liftDom_sound (fun _ _ h => hr h) hd) (ih ha')
        · cases h
    | any bs =>
      simp only [liftSW] at h; peel h
      obtain ⟨as, has, h⟩ := h; cases h
      exact simS_any (simSs_of_mapM (fun _ _ h => ih h) has)
    | ite cnd t e =>
      cases e with
      | stop =>
        simp only [liftSW] at h; peel h
        obtain ⟨tc, htc, aT, haT, h⟩ := h; cases h
        exact simS_req (hr htc) (ih haT)
      | _ =>
        simp only [liftSW] at h; peel h
        obtain ⟨tc, htc, aT, haT, ae, hae, h⟩ := h; cases h
        exact simS_ite (hr htc) (ih haT) (ih hae)
    | bind l b args s =>
      simp only [liftSW] at h
      split at h
      · cases h
      peel h
      obtain ⟨act, hact, lc, hlc, targs, htargs, ar, har, body, hbody, h⟩ := h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true]
          at hc
        obtain ⟨⟨⟨⟨⟨hl, hf⟩, hy⟩, hn⟩, hu⟩, hxU⟩ := hc
        exact simS_bind hact (sims_of_mapM (fun _ _ h => hr h) htargs) hl hf
          (not_mem_of_contains hy) (by simp [paramVars]) hn hu
          (fun x hx => not_mem_of_contains (by simpa using hxU x hx)) (ih har) (ih hbody)
      · cases h
    | match_ scrut arms =>
      simp only [liftSW] at h
      split at h
      · cases h
      peel h
      obtain ⟨ts, hts, ⟨d, cs⟩, hv, h⟩ := h
      obtain ⟨ht, hk⟩ := variantOf_some hv
      split at h
      · next i body0 hrl =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨c, hci, ⟨ob, body⟩, harm, h⟩ := h
        cases ob with
        | none => simp at h
        | some bs =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨b, hb, h⟩ := h
        split at h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
          obtain ⟨⟨⟨⟨⟨-, hok⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hc
          have hb0 : body = body0 := by
            unfold reqLetOf at hrl; split at hrl
            · simp only [Option.some.injEq, Prod.mk.injEq] at hrl; obtain ⟨rfl, rfl⟩ := hrl
              simp [armFor, ctorPat, List.findSome?_cons] at harm
              obtain ⟨-, rfl⟩ := harm; rfl
            · cases hrl
          subst hb0
          exact simS_reqLet (hr hts) ht hk h1 (not_mem_of_contains h2) h3
            (not_mem_of_contains h4) hrl hci harm hok (ih hb)
        · cases h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨brs, hbrs, h⟩ := h
        split at h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
          refine simS_match (k := k) (tmp := nm k "m") (hr hts) ht hk h1 (not_mem_of_contains h2) h3
            (not_mem_of_contains h4) (fun i c hci => ?_) (by simpa using mapM_length hbrs)
          obtain ⟨y, hy, hg⟩ := mapM_getElem? (i := i) (x := (c, i)) hbrs
            (by simp [List.getElem?_zipIdx, hci])
          simp only [Option.bind_eq_some_iff] at hg
          obtain ⟨⟨ob, body⟩, harm, hg⟩ := hg
          cases ob with
          | none => simp at hg
          | some bs =>
            simp only [Option.bind_eq_some_iff] at hg
            obtain ⟨b, hb, hg⟩ := hg
            split at hg
            · next hok =>
              cases hg
              exact ⟨bs, body, b, harm, hok, ih hb, hy⟩
            · cases hg
        · cases h
    | random _ _ _ => simp [liftSW] at h

end Pipeline.Lowering
