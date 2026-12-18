import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatProbe
import Pipeline.Surface.Tr.Whole.Records.BodyStmtPaths

/-! F0019, #440. A flat match visits one arm per constructor until
one refuses. Preserve the scanned prefix on the way to that retry. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface TypedTLA Families
open BodyLayout.ArmPlan (flat probe)
open BodyLimits (ScanCx splitRun)
open BodyLimits.Failure (expected)

variable {q : ScanCx} {c : Cx} {Γ Δ : TyEnv} {t : Check.Ty} {τ : Ty}
  {scanDepth n : Nat} {arms : List _root_.Surface.Arm} {retry : BodyLayout.ArmPlan}
  {ks all : List Check.Ctor} {pts : List Ty}

private theorem install {ts : List Ty} {binds : List (Nat × String)} {role : String}
    {body : Open .empty τ}
    (within : ∀ b ∈ binds, b.1 < ts.length)
    (payload : Δ (generated role) = some (Front.tupTy ts))
    (done : ∃ b, body (letEnv (fieldLets (Φ := .empty) c ts (generated role) binds).1 Δ) = .ok b) :
    ∃ b, Matching.Bound body (fieldLets c ts (generated role) binds).1 Δ b := by
  induction binds generalizing Δ with
  | nil =>
    obtain ⟨_,read⟩ := done
    exact ⟨_,.done read⟩
  | cons row rest ih =>
    obtain ⟨i,name⟩ := row
    have lt : i < ts.length := within _ List.mem_cons_self
    have index : ts[i]? = some (ts.getD i .bool) := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]; rfl
    have keep : (Δ.extend (c.name name) (ts.getD i .bool)) (generated role) =
        some (Front.tupTy ts) := by
      rw [TyEnv.extend,Cx.name,ite_eq_right (generated_ne_source role "" c.fn name),payload]
    obtain ⟨_,read⟩ := Guard.Reads.field (Guard.variableRead (Φ := .empty)) index payload
    obtain ⟨_,tail⟩ := ih (fun b h => within b (.tail _ h)) keep done
    exact ⟨_,.bind read tail⟩

/-- The binding index refers to the same position in the constructor
and its layout. Source variables cannot shadow the generated payload. -/
theorem projections {k : Check.Ctor} {ts binds e} {role : String}
    {body : Open .empty τ} (fields : k.fields.mapM (c.lay ·.ty) = .ok ts)
    (pick : ctorArm k.name (k.fields.map c.patternField) n arms = .ok (binds,e))
    (done : ∃ b, body (letEnv (fieldLets (Φ := .empty) c ts (generated role) binds).1
      (Δ.extend (generated role) (Front.tupTy ts))) = .ok b) :
    ∃ b, Matching.Bound body (fieldLets c ts (generated role) binds).1
      (Δ.extend (generated role) (Front.tupTy ts)) b := by
  obtain ⟨_,_,_,ok⟩ := BodyExpr.pickedArm pick
  refine install ?_ (by simp [TyEnv.extend]) done
  intro b mem
  simpa only [List.length_map,(Probe.mapped fields).1] using Probe.bound ok mem

/-- The chain reaches a constructor only after translating every
earlier branch. Each m binding uses the sum of the actual suffix. -/
inductive FlatAt (Γ : TyEnv) (c : Cx) (τ : Ty) (n : Nat)
    (arms : List _root_.Surface.Arm) (all : List Check.Ctor) :
    TyEnv → List Check.Ctor → Prop where
  | root : FlatAt Γ c τ n arms all Γ all
  | next {Δ k j rest ts us}
      (prev : FlatAt Γ c τ n arms all Δ (k::j::rest))
      (done : Matching.Branch .empty c τ n arms Δ (k.name,k.fields) (Front.tupTy ts))
      (layout : BodyExpr.Payloads c (Guard.rows (j::rest)) us) :
      FlatAt Γ c τ n arms all
        (Δ.extend (generated "m") (Matching.sum ((Guard.rows (j::rest)).zip us))) (j::rest)

theorem FlatAt.source (atCtor : FlatAt Γ c τ n arms all Δ ks) :
    BodyExpr.ChainEnv Γ Δ ∧ ∀ k ∈ ks, k ∈ all := by
  induction atCtor with
  | root => exact ⟨.root,fun _ h => h⟩
  | next _ _ _ ih => exact ⟨.next ih.1,fun k h => ih.2 k (.tail _ h)⟩

/-- These are the recursive translations of the selected bodies, in
the environment produced by the actual payload projection. -/
def FlatBodies (scanDepth : Nat) (q : ScanCx) (Γ : TyEnv) (c : Cx) (τ : Ty) (n : Nat)
    (arms : List _root_.Surface.Arm) (all : List Check.Ctor) : Prop :=
  ∀ {Δ} {k : Check.Ctor} {rest ts binds e}, FlatAt Γ c τ n arms all Δ (k::rest) →
    k.fields.mapM (c.lay ·.ty) = .ok ts →
    ctorArm k.name (k.fields.map c.patternField) n arms = .ok (binds,e) →
    expected scanDepth q n e = .ok () →
    let x := if binds.isEmpty then generated "ignore" else generated "p"
    let pair := fieldLets (Φ := .empty) c ts x binds
    ∃ b, trAt n .empty (letEnv pair.1 (Δ.extend x (Front.tupTy ts))) pair.2 τ e = .ok b

private theorem nextProbe {k : Check.Ctor}
    (same : q.toCx = scanCx { c with met := none })
    (ok : (flat q n arms retry (k::ks)).run scanDepth q false t = .ok ()) :
    let pick := ctorArm k.name (k.fields.map c.patternField) n arms
    (∃ binds e, pick = .ok (binds,e) ∧ expected scanDepth q n e = .ok () ∧
      (flat q n arms retry ks).run scanDepth q false t = .ok ()) ∨
    (retry.run scanDepth q false t = .ok () ∧ ∃ msg, msg ≠ exhausted ∧ pick = .error msg) := by
  have agree := Probe.arm (q := q) (n := n) (arms := arms) (k := k)
  have fields : q.toCx.patternField = c.patternField := by rw [same]; rfl
  rw [fields] at agree
  rw [flat] at ok
  cases found : probe q n arms k with
  | none =>
    rw [found] at agree ok
    exact .inr ⟨ok,agree⟩
  | some pair =>
    obtain ⟨tag,e⟩ := pair
    cases tag <;> rw [found] at agree ok
    case exhausted => contradiction
    case retry => exact .inr ⟨ok,agree⟩
    case selected =>
      obtain ⟨bs,pick⟩ := agree
      change (BodyLayout.ArmPlan.arm _ _ _).run scanDepth q false t = .ok () at ok
      rw [BodyLayout.ArmPlan.run] at ok
      obtain ⟨_,visit,rest⟩ := splitRun ok
      exact .inl ⟨bs,e,pick,visit,rest⟩

/-- Each successful probe uses the same arm budget. A later refusal
propagates through the translated prefix without inspecting the suffix. -/
theorem flatChain
    (same : q.toCx = scanCx { c with met := none })
    (known : flatNames c t arms = true)
    (ok : (flat q n arms retry ks).run scanDepth q false t = .ok ())
    (table : BodyExpr.Payloads c (Guard.rows ks) pts)
    (nonempty : ks ≠ []) (atCtor : FlatAt Γ c τ n arms all Δ ks)
    (bodies : FlatBodies scanDepth q Γ c τ n arms all)
    (term : Tm .empty Δ (Matching.sum ((Guard.rows ks).zip pts))) :
    Matching.Covered .empty c τ n arms Δ ((Guard.rows ks).zip pts) ∨
      (retry.run scanDepth q false t = .ok () ∧ ∃ msg, msg ≠ exhausted ∧
        trArms (n+1) .empty Δ c t τ (generated "m") (generated "p") arms
          ((Guard.rows ks).zip pts) term = .error msg) := by
  induction ks generalizing Δ pts with
  | nil => contradiction
  | cons k ks ih =>
    simp only [Guard.rows,List.map_cons] at table
    cases table with
    | @cons _ _ ts _ us fields more =>
      rcases nextProbe same ok with ⟨binds,e,pick,visited,rest⟩ | ⟨later,msg,done,fail⟩
      case inr =>
        refine .inr ⟨later,msg,done,?_⟩
        cases ks <;> cases more
        all_goals
          erw [trArms,known]
          simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
          erw [matchChain]
          simp only [fail,Bind.bind,Except.bind]
      let role := if binds.isEmpty then "ignore" else "p"
      let pair := fieldLets (Φ := .empty) c ts (generated role) binds
      have done := bodies atCtor fields pick visited
      have eq : (if binds.isEmpty then generated "ignore" else generated "p") = generated role := by
        unfold role
        split <;> rfl
      dsimp only at done
      rw [eq] at done
      have ready := projections (Δ := Δ) (role := role)
        (body := fun env => trAt n .empty env pair.2 τ e) fields pick done
      unfold pair at ready
      rw [← eq] at ready
      have branch : Matching.Branch .empty c τ n arms Δ (k.name,k.fields) (Front.tupTy ts) :=
        ⟨binds,e,ts,pick,fields,ready⟩
      cases ks with
      | nil =>
        cases more
        exact .inl (.last branch)
      | cons next tail =>
        let ty := Matching.sum ((Guard.rows (next :: tail)).zip us)
        let x := generated "m"
        have get : Δ.extend x ty x = some ty := by simp [TyEnv.extend]
        obtain ⟨v,read⟩ := Guard.variableRead (Φ := .empty) get
        rcases ih rest more (by simp) (.next atCtor branch more) v with
          covered | ⟨later,msg,done,fail⟩
        · cases more
          exact .inl (.more branch covered)
        refine .inr ⟨later,msg,done,?_⟩
        obtain ⟨_,body⟩ := ready
        cases more
        erw [trArms,known] at fail ⊢
        simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at fail ⊢
        erw [matchChain]
        simp only [pick,fields,Bind.bind,Except.bind,body.sound,pure,Except.pure]
        simp only [x,ty] at read
        erw [read]
        simp only
        erw [fail]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
