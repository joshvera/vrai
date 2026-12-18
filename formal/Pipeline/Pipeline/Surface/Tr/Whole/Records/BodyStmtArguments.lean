import Pipeline.Surface.Tr.Whole.Records.BodyStmtInline

/-! F0019, #440. Assemble an inline action from the receiver, explicit
argument terms and the callee block under the caller's continuation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St ActionCall)
open BodyLimits (RequestRoots)

variable {Φ : FnTyEnv} {Γ Δ : TyEnv} {c a : Cx} {j : Nat}
  {F : TyEnv → Type} {alg : Alg Φ F} {ret : Out Φ F}
  {xs : List SStmt} {tail : SExpr} {args : List Arg}
  {ps : List _root_.Surface.Param} {pcs : List Check.Ty} {pts : List Ty}

/-- One destination term for each argument, followed by the block at
the resulting environment. Length agreement is proved separately. -/
def ParamTerms (c : Cx) (alg : Alg Φ F) (ret : Out Φ F) (xs : List SStmt) (tail : SExpr)
    (j : Nat) (Γ : TyEnv) (a : Cx)
    (pairs : List ((_root_.Surface.Param × Check.Ty) × Ty × Arg)) : Prop :=
  match pairs with
  | ((.mk p _ _,t),τ,.mk _ e) :: rest =>
    (∃ v, trDest (j-1) Φ Γ c t τ e = .ok v) ∧
      ParamTerms c alg ret xs tail (j-1) (Γ.extend (a.name p.text) τ) (a.bind p.text) rest
  | [] => ∃ b, trBlockA (j-1) Φ Γ a F alg ret xs tail = .ok b

theorem bindArguments (count : args.length = ps.length) (types : pcs.length = ps.length)
    (layouts : pts.length = ps.length) (room : args.length < j)
    (terms : ParamTerms c alg ret xs tail j Γ a ((ps.zip pcs).zip (pts.zip args))) :
    ∃ b, bindParamsA j Φ Γ c a F alg ps pcs pts args ret xs tail = .ok b := by
  induction ps generalizing j Γ a pcs pts args with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at count types layouts
    subst args pcs pts
    cases j with
    | zero => contradiction
    | succ j =>
      rw [bindParamsA.eq_def]
      exact terms
  | cons p ps ih =>
    cases p
    cases args with
    | nil => contradiction
    | cons arg args =>
      cases arg
      cases pcs with
      | nil => contradiction
      | cons t pcs =>
        cases pts with
        | nil => contradiction
        | cons τ pts =>
          cases j with
          | zero => contradiction
          | succ j =>
            simp only [List.length_cons,Nat.succ.injEq,Nat.succ_lt_succ_iff] at count types layouts room
            simp only [List.zip_cons_cons,ParamTerms,Nat.add_sub_cancel] at terms
            obtain ⟨⟨v,hv⟩,more⟩ := terms
            obtain ⟨b,hb⟩ := ih count types layouts room more
            rw [bindParamsA.eq_def]
            simp only [hv,hb,Bind.bind,Except.bind]
            exact ⟨_,rfl⟩

variable {f : FnItem} {home : Nat} {σ : Ty} {call : ActionCall} {recv : Option SExpr}

def inlineScope (c : Cx) (home : Nat) (key : String) : Cx :=
  { Cx.forCall c.st home key (c.freshScope key) c.active with
    recs := c.recs, tempDepth := c.tempDepth, consts := c.consts, reserved := c.live }

/-- Use the same receiver term both to choose the binder and to index
the argument environments. An existing variable needs no temporary. -/
def InlineTerms (Γ : TyEnv) (c : Cx) (j : Nat) (alg : Alg Φ F) (σ : Ty)
    (call : ActionCall) (recv : Option SExpr) (args : List Arg)
    (f : FnItem) (home : Nat) (pts : List Ty) : Prop :=
  let .mk xs tail _ := f.body
  let a := inlineScope c home call.key
  let terms := fun Δ callee cs (ts : List Ty) =>
    ∀ ret : Out Φ F, (∀ Ξ, Preserves c Γ Ξ → ∀ t : Tm Φ Ξ σ, ∃ b, ret.k Ξ ⟨σ,t⟩ = .ok b) →
      ParamTerms c alg ret xs tail j Δ callee ((f.params.zip cs).zip (ts.zip args))
  match recv with
  | none => terms Γ a call.params pts
  | some x =>
    ∃ r, tr j Φ Γ c x = .ok r ∧
      match r.tm.e with
      | .var v => terms Γ { a with self := some v } (call.params.drop 1) pts.tail
      | _ =>
        let v := a.temp "receiver"
        terms (Γ.extend v r.ty) { a with self := some v } (call.params.drop 1) pts.tail

theorem inlineTerms {depth} (item : c.st.fnDefs.get? call.key = some (f,home))
    (sig : c.st.callables.get? call.key = some (.action call.params call.state))
    (regular : c.st.fxOps.lookup call.key = none)
    (seen : InlineScan c depth j call recv args)
    (arity : call.params.length = f.params.length + f.selfParam.toList.length)
    (count : args.length = f.params.length)
    (layout : Front.lay c.st Front.layDepth call.state = some σ)
    (mapped : call.params.mapM c.lay = .ok pts) (len : pts.length = call.params.length)
    (children : InlineTerms Γ c j alg σ call recv args f home pts) :
    InlineChild Φ Γ c (j+1) alg call.key recv args σ := by
  have checks := seen.checks item sig
  have room : args.length < j := by have := seen.room item sig; omega
  have form := checks.receiver
  have target : c.lay call.state = .ok σ := by rw [Cx.lay,layout]; rfl
  have dispatch : actionOf c call.key = .ok (f,home,call.params,call.state) := by
    simp only [actionOf,item,sig,pure,Except.pure]
  intro ret resume
  rw [inlineA.eq_def]
  simp only [dispatch,regular,checks.fresh,mapped,target,natDest,checks.result,
    Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure,Except.pure,Bind.bind,Except.bind]
  cases body : f.body with
  | mk xs tail sp =>
    unfold InlineTerms at children
    rw [body] at children
    cases h : f.selfParam <;> cases recv <;> simp [h] at form arity
    · exact bindArguments count arity (len.trans arity) room (children ret resume)
    · cases pts with
      | nil => simp at len; omega
      | cons τ pts =>
        obtain ⟨r,read,terms⟩ := children
        simp only [List.length_cons] at len
        have cs : (call.params.drop 1).length = f.params.length := by simp [arity]
        have ts : pts.length = f.params.length := by omega
        simp only [read]
        split at terms
        · rename_i var
          rw [var]
          exact bindArguments count cs ts room (terms ret resume)
        · rename_i other
          obtain ⟨b,pass⟩ := bindArguments count cs ts room (terms ret resume)
          split
          · rename_i eq
            exact (other _ eq).elim
          · erw [pass]
            exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
