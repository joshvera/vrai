import Pipeline.Lowering.SimCall

/-!
# The lift of recursive functions (F0020, L3)

`elabModel` reads a call of a recursive function `g` from outside it as
`letRec g x (let p₀ = x.0 in … body) (g (a₀, …))`: the body takes one tuple and names its
components as the parameters, and a call inside the body is `g (…)`. Typed TLA unfolds a
`letRec` `elabCfg.fuel = recDepth` deep; spock counts calls of recursive functions against
`maxDepth`, which is no larger.

A `Sim` holds under any function environment good at the IR's fuel (`Good`): one that reads
each enclosing recursive function soundly for IR calls with no more fuel left. A call inside
the body reads `δ g` (`sim_recCall`). A call from outside binds `g` to the unfolding, which is
sound by induction on its depth: one unfolding runs the body under an environment that reads
`g` by the unfolding one shallower, at one call fewer (`sound_unfold`).
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg EvalRes unfold)
open Pipeline.Surface (tupV)
open SpockIR (Ctx Env LocalId evalF evalsF TyId Program)
open Pipeline.IR (evalF_zero bind_ok pure_ok unsup_ok undef_ok)

variable {C : Cx} {N : Nat} {sc : Scope}

theorem mem_of_lookup₂ {f : SpockIR.FnId} {g : Var} :
    ∀ {l : List (SpockIR.FnId × Var)}, l.lookup f = some g → (f, g) ∈ l
  | [], h => by simp at h
  | (f', g') :: l, h => by
    by_cases e : f = f'
    · subst e; simp only [List.lookup_cons_self, Option.some.injEq] at h; subst h; simp
    · have he : (f == f') = false := by simpa using e
      have : l.lookup f = some g := by simpa [List.lookup, he] using h
      exact List.mem_cons_of_mem _ (mem_of_lookup₂ this)

/-- The parameters named from the tuple `x`, as `elab` unpacks them. -/
def unpackE (x : Var) (ys : List Var) : List (Var × TypedTLA.Expr) :=
  ys.zipIdx.map fun (y, i) => (y, Pipeline.fld i ys.length (.var x))

theorem eval_unpack_from {cfg : Cfg} {δ : FnEnv} {x : Var} {vs : List Val} {n : Nat}
    {B : TypedTLA.Expr} (hn : vs.length = n) :
    ∀ (ys : List Var) (k : Nat) (ρ : ValEnv), x ∉ ys → ρ x = some (tupV vs) →
      k + ys.length = n →
      evalM cfg δ ρ (letsE ((ys.zipIdx k).map fun (y, i) => (y, Pipeline.fld i n (.var x))) B) =
        evalM cfg δ (extendAll ρ ys (vs.drop k)) B
  | [], k, ρ, _, _, hk => by
    simp only [List.zipIdx_nil, List.map_nil, letsE, extendAll]
  | y :: ys, k, ρ, hx, hρ, hk => by
    simp only [List.mem_cons, not_or] at hx
    have hk' : k < vs.length := by simp at hk; omega
    have hget : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hf : evalM cfg δ ρ (Pipeline.fld k n (.var x)) = .ok vs[k] :=
      eval_fld k (by simp [evalM, hρ]) hn hget
    have hρ' : (ρ.extend y vs[k]) x = some (tupV vs) := by
      simp [ValEnv.extend, hx.1, hρ]
    rw [List.zipIdx_cons, List.map_cons, letsE]
    show (match evalM cfg δ ρ (Pipeline.fld k n (.var x)) with
      | .ok v₁ => evalM cfg δ (ρ.extend y v₁) _
      | .err => .err) = _
    rw [hf]
    simp only
    rw [eval_unpack_from hn ys (k + 1) _ hx.2 hρ' (by simp at hk; omega),
      List.drop_eq_getElem_cons hk']
    rfl

/-- The unpacked parameters, as `extendAll`. -/
theorem eval_unpack {cfg : Cfg} {δ : FnEnv} {x : Var} {ys : List Var} {vs : List Val}
    {B : TypedTLA.Expr} {ρ : ValEnv} (hx : x ∉ ys) (hρ : ρ x = some (tupV vs))
    (hl : ys.length = vs.length) :
    evalM cfg δ ρ (letsE (unpackE x ys) B) = evalM cfg δ (extendAll ρ ys vs) B := by
  have := eval_unpack_from (cfg := cfg) (δ := δ) (B := B) hl.symm ys 0 ρ hx hρ (by omega)
  simpa [unpackE, hl] using this

/-- The arguments of a call, evaluated: their images and types. -/
theorem args_eval {args : List SpockIR.Expr} {targs : List TypedTLA.Expr} (hs : SimL C N sc args targs)
    {n fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} {vals : List IVal}
    (hR : Rel C N sc ρ env) (hv : evalsF n C.c fuel env args = .ok vals) :
    evalM Pipeline.Surface.elabCfg δ ρ (Pipeline.tup targs) = .ok (tupV (bkL C.c.prog vals)) ∧
      VTL C.c.prog (args.map tyOf) vals := by
  obtain ⟨m, hv'⟩ := inv_evalsF hv
  obtain ⟨e1, v1⟩ := hs m fuel δ ρ env vals hR hv'
  exact ⟨eval_tup e1, v1⟩

/-- **A call of an enclosing recursive function** reads the function environment. -/
theorem sim_recCall {f : SpockIR.FnId} {fn : SpockIR.Function} {args : List SpockIR.Expr}
    {targs : List TypedTLA.Expr} {g : Var} {ty : TyId}
    (hf : C.c.prog.fns[f]? = some fn) (hr : fn.recursive = true) (hg : (f, g) ∈ C.recs)
    (hs : SimL C N sc args targs) (hpt : tyEqvL C.c.prog tyFuel (args.map tyOf) (paramTys fn) = true)
    (hty : tyEqv C.c.prog tyFuel (tyOf fn.body) ty = true) :
    Sim C N sc (.mk (.call f args) ty) (.call g (Pipeline.tup targs)) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, m', vals, hv, hlen, hle, hpos, hbody⟩ := Pipeline.IR.inv_callF hf h
  simp only [hr, ↓reduceIte] at hbody
  obtain ⟨e1, v1⟩ := args_eval hs hR hv
  obtain ⟨fn', G, hf', hd, hG⟩ := δ.2.2 f g hg
  rw [hf] at hf'; cases hf'
  obtain ⟨e2, v2⟩ := hG fuel m' vals w (Nat.le_refl _) (hpos hr) hlen hle (VTL.eqv hpt v1) hbody
  refine ⟨?_, VT.eqv _ hty v2⟩
  show (match evalM Pipeline.Surface.elabCfg δ ρ (Pipeline.tup targs) with
    | .ok v => match (δ : FnEnv) g with
      | some h => h v
      | none => .err
    | .err => .err) = _
  rw [e1, hd]
  exact e2

/-- The recursive function `fn`, read under `C'`, which adds it as `g` to the enclosing ones. -/
abbrev withRec (C : Cx) (f : SpockIR.FnId) (g : Var) : Cx := { C with recs := (f, g) :: C.recs }

/-- One unfolding of `g`: its body under `δ` with `g` read by `G`. -/
def recStep (δ : FnEnv) (ρ : ValEnv) (g x : Var) (B : TypedTLA.Expr) :
    (Val → EvalRes) → Val → EvalRes :=
  fun G v => evalM Pipeline.Surface.elabCfg (δ.extend g G) (ρ.extend x v) B

/-- **The unfolding is sound** at every depth, for IR calls with at most that much fuel and at
most the fuel `δ` is good at. -/
theorem sound_unfold {f : SpockIR.FnId} {fn : SpockIR.Function} {g x : Var} {xs : List Var}
    {B : TypedTLA.Expr} (hf : C.c.prog.fns[f]? = some fn)
    (hB : Sim (withRec C f g) fn.locals.length (paramScope 0 xs (paramTys fn)) fn.body B)
    (hxs : xs.Nodup) (hxl : xs.length = fn.params) (hx : x ∉ xs)
    (hfresh : ∀ h y, (h, y) ∈ C.recs → y ≠ g)
    {F : Nat} (δ : GEnv C F) (ρ : ValEnv) :
    ∀ D, SoundAt C fn (unfold (recStep δ ρ g x (letsE (unpackE x xs) B)) D) (min D F)
  | 0 => fun fuel' _ _ _ hle hpos => by simp at hle; omega
  | D + 1 => fun fuel' n vals w hle hpos hlen hpl hvt hbody => by
    have hF : fuel' ≤ F := Nat.le_trans hle (Nat.min_le_right _ _)
    have hD : fuel' - 1 ≤ D := by have := Nat.min_le_left (D + 1) F; omega
    -- `δ` with `g` read one unfolding shallower, good for `withRec` at one call fewer.
    let δ' : GEnv (withRec C f g) (fuel' - 1) :=
      ⟨(δ : FnEnv).extend g (unfold (recStep δ ρ g x (letsE (unpackE x xs) B)) D),
        Nat.le_trans (by omega) δ.2.1, fun h y hy => by
          rcases List.mem_cons.1 hy with e | hy
          · cases e
            exact ⟨fn, _, hf, by simp [FnEnv.extend],
              (sound_unfold hf hB hxs hxl hx hfresh δ ρ D).anti (by omega)⟩
          · obtain ⟨fn', G, h1, h2, h3⟩ := δ.2.2 h y hy
            exact ⟨fn', G, h1, by simp [FnEnv.extend, hfresh h y hy, h2], h3.anti (by omega)⟩⟩
    have hR := rel_params (C := withRec C f g) (ρ := ρ.extend x (tupV (bkL C.c.prog vals)))
      hxs (by omega) (by omega) (show VTL (withRec C f g).c.prog _ vals from hvt)
      (n := fn.locals.length)
    obtain ⟨e2, v2⟩ := hB n (fuel' - 1) δ' _ _ w hR hbody
    refine ⟨?_, v2⟩
    show recStep δ ρ g x (letsE (unpackE x xs) B)
      (unfold (recStep δ ρ g x (letsE (unpackE x xs) B)) D) (tupV (bkL C.c.prog vals)) = _
    simp only [recStep]
    rw [eval_unpack (vs := bkL C.c.prog vals) hx (by simp [ValEnv.extend])
      (by rw [length_bkL]; omega)]
    exact e2

/-- **A call of a recursive function from outside it**, as `elab`'s `letRec`. -/
theorem sim_letRec {f : SpockIR.FnId} {fn : SpockIR.Function} {args : List SpockIR.Expr}
    {targs : List TypedTLA.Expr} {g x : Var} {xs : List Var} {B : TypedTLA.Expr} {ty : TyId}
    (hf : C.c.prog.fns[f]? = some fn) (hr : fn.recursive = true)
    (hs : SimL C N sc args targs) (hpt : tyEqvL C.c.prog tyFuel (args.map tyOf) (paramTys fn) = true)
    (hB : Sim (withRec C f g) fn.locals.length (paramScope 0 xs (paramTys fn)) fn.body B)
    (hxs : xs.Nodup) (hxl : xs.length = fn.params) (hx : x ∉ xs)
    (hfresh : ∀ h y, (h, y) ∈ C.recs → y ≠ g)
    (hty : tyEqv C.c.prog tyFuel (tyOf fn.body) ty = true) :
    Sim C N sc (.mk (.call f args) ty)
      (.letRec g x (letsE (unpackE x xs) B) (.call g (Pipeline.tup targs))) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, m', vals, hv, hlen, hle, hpos, hbody⟩ := Pipeline.IR.inv_callF hf h
  simp only [hr, ↓reduceIte] at hbody
  -- The arguments read the same with `g` bound: no enclosing function is `g`.
  let G := unfold (recStep δ ρ g x (letsE (unpackE x xs) B)) Pipeline.Surface.recDepth
  let δ₁ : GEnv C fuel := ⟨(δ : FnEnv).extend g G, δ.2.1, fun h y hy => by
    obtain ⟨fn', G', h1, h2, h3⟩ := δ.2.2 h y hy
    exact ⟨fn', G', h1, by simp [FnEnv.extend, hfresh h y hy, h2], h3⟩⟩
  obtain ⟨e1, v1⟩ := args_eval (δ := δ₁) hs hR hv
  have hsnd := sound_unfold hf hB hxs hxl hx hfresh δ ρ Pipeline.Surface.recDepth
  rw [Nat.min_eq_right δ.2.1] at hsnd
  obtain ⟨e2, v2⟩ := hsnd fuel m' vals w (Nat.le_refl _) (hpos hr) hlen hle (VTL.eqv hpt v1) hbody
  refine ⟨?_, VT.eqv _ hty v2⟩
  show (match evalM Pipeline.Surface.elabCfg ((δ : FnEnv).extend g G) ρ (Pipeline.tup targs) with
    | .ok v => match ((δ : FnEnv).extend g G) g with
      | some h => h v
      | none => .err
    | .err => .err) = _
  rw [show evalM Pipeline.Surface.elabCfg ((δ : FnEnv).extend g G) ρ (Pipeline.tup targs) =
    _ from e1]
  simp only [FnEnv.extend, ↓reduceIte]
  exact e2

end Pipeline.Lowering
