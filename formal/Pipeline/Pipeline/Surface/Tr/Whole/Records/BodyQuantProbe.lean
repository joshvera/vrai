import Pipeline.Surface.Tr.Whole.Records.BodyQuantValues

/-! F0019, #440. Membership has three checking orders. A literal set
may use the inner probe directly. An inferred set gets the left type.
Otherwise the right operand supplies the probe type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {kt vt τ : Ty} {st before after : St} {rs : BodyLimits.RequestRoots st}

variable {l r : SExpr} {want : Option Check.Ty} {raw : V}

def literalType (l : SExpr) (v : V) : Check.M Check.Ty := do
  if Check.isBv v.ty then pure v.ty else do
    let _ ← Check.expectedV l v (some (Check.probeTy .int))
    pure Check.Ty.int

inductive ProbeRun (d : Nat) (b : St) (l r : SExpr) (z : St) : Prop where
  | literal {v m a t u}
      (lit : Check.literalSet r = true)
      (left : (Check.exprInnerAt d l (some (Check.probeTy .int))).run b = .ok (v,m))
      (width : (literalType l v).run m = .ok (t,u))
      (right : (Check.exprAt d r (some (.set t))).run u = .ok (a,z))
  | infer {s v m a}
      (lit : Check.literalSet r ≠ true)
      (test : (Check.needsContext r).run b = .ok (true,s))
      (left : (Check.exprAt d l none).run s = .ok (v,m))
      (right : (Check.exprAt d r (some (.set v.ty))).run m = .ok (a,z))
  | known {s v m a t}
      (lit : Check.literalSet r ≠ true)
      (test : (Check.needsContext r).run b = .ok (false,s))
      (right : (Check.exprAt d r none).run s = .ok (v,m))
      (element : v.ty = .set t)
      (left : (Check.exprAt d l (some (Check.probeTy t))).run m = .ok (a,z))

theorem literalProbe {v : V} {t : Check.Ty}
    (run : (literalType l v).run before = .ok (t,after)) :
    (Check.isBv v.ty = true ∧ t = v.ty ∧ after = before) ∨
    (Check.isBv v.ty ≠ true ∧ t = .int ∧
      ∃ a, (Check.expectedV l v (some (Check.probeTy .int))).run before = .ok (a,after)) := by
  unfold literalType at run
  split at run
  · cases run; exact .inl ⟨by assumption,rfl,rfl⟩
  · obtain ⟨v,m,checked,done⟩ := BodyHistory.bindRun run
    cases done
    exact .inr ⟨by assumption,rfl,v,checked⟩

theorem probeRun (run : (Check.binaryAt (d+1) .in_ l r want sp).run before =
    .ok (raw,after)) : raw.ty = .bool ∧ ProbeRun d before l r after := by
  rw [Check.binaryAt.eq_def] at run
  by_cases lit : Check.literalSet r = true
  · simp only [lit,↓reduceIte,pure_bind] at run
    obtain ⟨v,m,left,more⟩ := BodyHistory.bindRun run
    split at more
    · rename_i bv
      obtain ⟨a,z,right,done⟩ := BodyHistory.bindRun more
      cases done
      refine ⟨rfl,.literal lit left ?_ right⟩
      rw [literalType,if_pos bv] <;> rfl
    · rename_i int
      obtain ⟨_,u,expect,rest⟩ := BodyHistory.bindRun more
      obtain ⟨a,z,right,done⟩ := BodyHistory.bindRun rest
      cases done
      refine ⟨rfl,.literal lit left ?_ right⟩
      rw [literalType,if_neg int,StateT.run_bind,expect] <;> rfl
  · simp only [lit,↓reduceIte,bind_assoc,pure_bind] at run
    obtain ⟨test,s,probe,more⟩ := BodyHistory.bindRun run
    cases test with
    | true =>
      simp only [↓reduceIte,bind_assoc,pure_bind] at more
      obtain ⟨v,m,left,rest⟩ := BodyHistory.bindRun more
      obtain ⟨a,z,right,done⟩ := BodyHistory.bindRun rest
      cases done
      exact ⟨rfl,.infer lit probe left right⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind] at more
      obtain ⟨v,m,right,rest⟩ := BodyHistory.bindRun more
      split at rest
      · rename_i t elem
        try simp only [bind_assoc,pure_bind] at rest
        obtain ⟨a,z,left,done⟩ := BodyHistory.bindRun rest
        cases done
        exact ⟨rfl,.known lit probe right elem left⟩
      · obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun rest
        first | contradiction | (obtain ⟨_,_,bad,_⟩ := BodyHistory.bindRun bad; contradiction)

def PlainProbe (k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (l r : SExpr) : Prop :=
  match r with
  | .mk (.range lo hi _) _ =>
    (∃ a, trAt k Φ Γ cx .int l = .ok a) ∧
    (∃ b, trAt k Φ Γ cx .int lo = .ok b) ∧
    (∃ c, trAt k Φ Γ cx .int hi = .ok c)
  | _ => ∃ σ, (∃ a, trAt k Φ Γ cx σ l = .ok a) ∧
      (∃ b, tr k Φ Γ cx r = .ok ⟨.set σ,b⟩)

/-- Only the actual operands are recursive premises. The bit-width
observation chooses the translator branch independently of check order. -/
def ProbeTerms (k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (l r : SExpr) : Prop :=
  match bvAt cx l.sp <|> bvAt cx r.sp with
  | some (s,w) =>
    (∃ u, trAt k Φ Γ cx (.bv s w) l = .ok u) ∧
    (∃ v, trAt k Φ Γ cx (.set (.bv s w)) r = .ok v)
  | none => PlainProbe k Φ Γ cx l r

theorem membership {v : V} {z : St}
    (here : BodyExpr.ExprReached rs (d+2) before (.mk (.binary .in_ l r) sp)
      want raw after v z (k+2) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (children : ProbeRun d before l r after → ProbeTerms k Φ Γ cx l r) :
    BodyExpr.Ready (k+2) Φ Γ cx (.mk (.binary .in_ l r) sp) τ := by
  have check := here.body
  rw [Check.exprBodyAt.eq_def] at check
  simp only [_root_.Surface.Expr.k] at check
  obtain ⟨bool,run⟩ := probeRun (d := d) (l := l) (r := r) (sp := sp) (want := want) check
  have layout := here.toTrace.intrinsicLayout.trans here.layout
  rw [bool] at layout
  change some Ty.bool = some τ at layout
  cases layout
  have terms := children run
  unfold ProbeTerms at terms
  cases bits : (bvAt cx l.sp <|> bvAt cx r.sp) with
  | some pair =>
    obtain ⟨s,w⟩ := pair
    rw [bits] at terms
    exact bitMembership plain bits terms.1 terms.2
  | none =>
    rw [bits] at terms
    change PlainProbe k Φ Γ cx l r at terms
    by_cases range : ∃ lo hi inc pos, r = .mk (.range lo hi inc) pos
    · obtain ⟨lo,hi,inc,pos,rfl⟩ := range
      exact rangeMembership plain bits terms.1 terms.2.1 terms.2.2
    · unfold PlainProbe at terms
      split at terms
      · rename_i lo hi inc pos eq
        exact False.elim (range ⟨lo,hi,inc,pos,eq⟩)
      · obtain ⟨σ,probe,domain⟩ := terms
        exact setMembership plain bits range probe domain

set_option maxHeartbeats 1200000 in
/-- Dispatch a user-defined contains or contains_key before considering
builtins. Only the method invocation is left to the call induction. -/
theorem declaredContains {method : _root_.Surface.Ident} {args : List SArg}
    {key : String} {t : Check.Ty} {recv : STm Φ Γ}
    (name : method.text = "contains" ∨ method.text = "contains_key")
    (plain : cx.wantAtRec cx.unit sp = none)
    (receiver : cx.checkTy r.sp = .ok t) (allowed : readsHandler cx t = .ok ())
    (term : tr k Φ Γ cx r = .ok recv)
    (resolve : cx.resAtRec cx.unit method.span = some (.fn key))
    (invoke : ∃ a, inlineFn k Φ Γ cx key (some recv) (some r) args = .ok ⟨τ,a⟩) :
    BodyExpr.Ready (k+2) Φ Γ cx (.mk (.method r method args) sp) τ := by
  have skip : (method.text == "len") = false := by
    rcases name with h | h <;> rw [h] <;> decide
  obtain ⟨a,hit⟩ := invoke
  apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨a,?_⟩
  rw [tr,plain,trMethod.eq_def]
  simp only [receiver,allowed,Bind.bind,Except.bind,pure,Except.pure]
  split <;> simp only [skip,Bool.false_eq_true,↓reduceIte,term,resolve,hit,
    Bind.bind,Except.bind,pure,Except.pure] <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
