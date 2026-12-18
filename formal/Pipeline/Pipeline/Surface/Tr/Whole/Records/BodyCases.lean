import Pipeline.Surface.Tr.Whole.Records.BodyDispatch

/-! F0019, #440. The children required by the two statement inductions.
These are proof obligations for the families, outside the source grammar.
No field asks for a translated suffix, block, function or model. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyStmt
open BodyLimits (RequestRoots)

variable {st : St} {rs : RequestRoots st}

structure ValueBindings (rs : RequestRoots st) (d : Nat) (want : Option Check.Ty)
    (tail : SExpr) (v : V) (after : St) (Φ : FnTyEnv) (τ : Ty) : Prop where
  reads : ∀ b m p ann e s rest n Δ c w t,
    ValueReached rs d want b (.let_ p ann e s :: rest) tail v after n Δ c τ →
    Rhs d b m p ann e w t → ValueReads c p ann e tail w t τ
  rhsIH : ∀ b m p ann e s rest n Δ c w t,
    ValueReached rs d want b (.let_ p ann e s :: rest) tail v after n Δ c τ →
    Rhs d b m p ann e w t →
    ∃ σ, LetChild Φ Δ c n e w t σ ∧
      (∀ x path pat, p = .mk (.path ⟨[x],path⟩) pat →
        BodyStmt.Frame m (Δ.extend (c.name x.text) σ) (c.bind x.text)) ∧
      (¬ Simple p → ∀ raw, c.checkTy e.sp = .ok raw →
        ∃ j r, n = j+2 ∧ rest.length < j ∧ PatternChild Φ c n p raw σ r ∧
        Ready r.lets (Δ.extend (c.temp "l") σ) ∧
        Post st m (letEnv r.lets (Δ.extend (c.temp "l") σ)) r.cx)

structure ValueCases (rs : RequestRoots st) (d : Nat) (want : Option Check.Ty)
    (tail : SExpr) (v : V) (after : St) (Φ : FnTyEnv) (τ : Ty) : Prop
    extends ValueBindings rs d want tail v after Φ τ where
  tailIH : ∀ b n Δ c, ValueReached rs d want b [] tail v after n Δ c τ →
    (Check.exprAt d tail want).run b = .ok (v,after) →
    ∃ t, tr n Φ Δ c tail = .ok ⟨τ,t⟩

structure ActionLets (rs : RequestRoots st) (d : Nat) (state : Check.Ty)
    (tail : SExpr) (after : St) {Φ : FnTyEnv} {F : TyEnv → Type}
    (alg : Alg Φ F) (out : Out Φ F) : Prop where
  reads : ∀ b m p ann e s rest n Δ c,
    ActionReached rs (d+1) state b (.let_ p ann e s :: rest) tail after n Δ c alg out →
    (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m) →
    StepReads d b m c p ann e
  letIH : ∀ b m p ann e s rest n Δ c,
    ActionReached rs (d+1) state b (.let_ p ann e s :: rest) tail after n Δ c alg out →
    (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m) →
    StepChild st d b m Δ c alg ann rest p e n

structure ActionBindings (rs : RequestRoots st) (d : Nat) (state : Check.Ty)
    (tail : SExpr) (after : St) {Φ : FnTyEnv} {F : TyEnv → Type}
    (alg : Alg Φ F) (out : Out Φ F) : Prop
    extends ActionLets rs d state tail after alg out where
  matchRead : ∀ b p e s rest n Δ c w u,
    ActionReached rs (d+1) state b (.requireLet p e s :: rest) tail after n Δ c alg out →
    (Check.exprAt d e none).run b = .ok (w,u) → c.checkTy e.sp = .ok w.ty
  matchIH : ∀ b m p e s rest n Δ c,
    ActionReached rs (d+1) state b (.requireLet p e s :: rest) tail after n Δ c alg out →
    (Check.stepStmtAt (d+1) (.requireLet p e s)).run b = .ok ((),m) →
    ∃ w u σ t, ∃ r : PRes Φ, (Check.exprAt d e none).run b = .ok (w,u) ∧
      Front.lay st Front.layDepth w.ty = some σ ∧ tr n Φ Δ c e = .ok ⟨σ,t⟩ ∧
      matchPat .testing n c.deeper p w.ty σ (fun _ => varAt (c.temp "l") σ) = .ok r ∧
      (∃ test, r.cond (Δ.extend (c.temp "l") σ) = .ok test) ∧
      Ready r.lets (Δ.extend (c.temp "l") σ) ∧
      Post st m (letEnv r.lets (Δ.extend (c.temp "l") σ)) r.cx

structure ActionCases (rs : RequestRoots st) (d : Nat) (state : Check.Ty)
    (tail : SExpr) (after : St) {Φ : FnTyEnv} {F : TyEnv → Type}
    (alg : Alg Φ F) (out : Out Φ F) : Prop
    extends ActionBindings rs d state tail after alg out where
  tailIH : ∀ b n Δ c, ActionReached rs (d+1) state b [] tail after n Δ c alg out →
    (Check.stepAt (d+1) tail state).run b = .ok ((),after) →
    ∃ a, trA n Φ Δ c F alg out tail = .ok a
  guardIH : ∀ b m e s rest n Δ c w,
    ActionReached rs (d+1) state b (.require e s :: rest) tail after n Δ c alg out →
    (Check.exprAt d e (some .bool)).run b = .ok (w,m) →
    w.ty = .bool ∧ BodyStmt.Frame m Δ c ∧ ∃ t, trAt n Φ Δ c .bool e = .ok t

/-- Fix the result, continuation and depth at a model boundary only.
The statement induction still quantifies over every reached environment. -/
structure Children (rs : RequestRoots st) (S : Ty) : Prop where
  values : ∀ e v z, ValueCases rs (checkDepth-1) (some .bool) e v z .empty .bool
  actions : ∀ e z, ActionCases rs (checkDepth-2) rs.state e z (Alg.act .empty S) (Out.top S)

variable {xs : List SStmt} {e : SExpr} {b z : St} {Γ : TyEnv} {c : Cx} {S : Ty}

theorem actionBlock (fam : Children rs S) (selected : BodyLimits.roots st = .ok rs)
    (here : ActionReached rs (checkDepth-1) rs.state b xs e z 999 Γ c
      (Alg.act .empty S) (Out.top S)) :
    ∃ a, trBlockA 1000 .empty Γ c _ (Alg.act .empty S) (Out.top S) xs e = .ok a := by
  have f := fam.actions e z
  exact actionInduction (d := checkDepth-2) selected here.run f.tailIH f.reads f.letIH
    f.guardIH f.matchRead f.matchIH 999 Γ c here

theorem predicateBlock {v} (fam : Children rs S) (selected : BodyLimits.roots st = .ok rs)
    (here : ValueReached rs (checkDepth-1) (some .bool) b xs e v z 998 Γ c .bool) :
    ∃ t, trBlockAt 1000 .empty Γ c .bool xs e = .ok t := by
  have f := fam.values e v z
  obtain ⟨t,done⟩ := valueInduction selected here.run .bool f.tailIH f.reads f.rhsIH 998 Γ c here
  refine ⟨t,?_⟩
  rw [trBlockAt.eq_def]
  change (do let u ← trBlock 999 .empty Γ c xs e
             u.at .bool "a block") = _
  rw [done]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
