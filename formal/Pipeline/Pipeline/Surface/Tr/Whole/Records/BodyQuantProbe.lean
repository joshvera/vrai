import Pipeline.Surface.Tr.Whole.Records.BodyQuantValues
import Pipeline.Surface.Tr.Whole.Records.BodyQuantLookup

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
      rw [literalType,ite_eq_left bv] <;> rfl
    · rename_i int
      obtain ⟨_,u,expect,rest⟩ := BodyHistory.bindRun more
      obtain ⟨a,z,right,done⟩ := BodyHistory.bindRun rest
      cases done
      refine ⟨rfl,.literal lit left ?_ right⟩
      rw [literalType,ite_eq_right int,StateT.run_bind,expect] <;> rfl
  · simp only [lit,pure_bind] at run
    obtain ⟨test,s,probe,more⟩ := BodyHistory.bindRun run
    cases test with
    | true =>
      simp only [↓reduceIte] at more
      obtain ⟨v,m,left,rest⟩ := BodyHistory.bindRun more
      obtain ⟨a,z,right,done⟩ := BodyHistory.bindRun rest
      cases done
      exact ⟨rfl,.infer lit probe left right⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at more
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
      · exact False.elim (range ⟨_,_,_,_,rfl⟩)
      · obtain ⟨σ,probe,domain⟩ := terms
        exact setMembership plain bits range probe domain

/-- The scanner inspects both recorded layouts. The translator chooses
the first bit width, if one was found. -/
theorem probeBits_eq (cx : Cx) (l r : SExpr) :
    probeBits cx l r = (bvAt cx l.sp <|> bvAt cx r.sp).isSome := by
  have flag (e : SExpr) :
      ((BodyLimits.typed cx e.sp >>= Front.lay cx.st Front.layDepth) matches some (.bv ..)) =
        (bvAt cx e.sp).isSome := by
    unfold bvAt BodyLimits.typed
    cases cx.tyAtRec cx.unit e.sp >>= Front.lay cx.st Front.layDepth with
    | none => rfl
    | some t => cases t <;> rfl
  simp only [probeBits,List.any_cons,List.any_nil,Bool.or_false]
  refine (congr (congrArg Bool.or (flag l)) (flag r)).trans ?_
  cases bvAt cx l.sp <;> rfl

private theorem untypedBits {x : SExpr} {s w} (hit : Check.untypedLiteral x = true) :
    BodyExpr.BVLiteral (.bv s w) x := by
  rw [Check.untypedLiteral.eq_def] at hit
  split at hit
  · exact .pos
  · exact .neg
  · contradiction

/-- A nonempty set under a bit-vector expectation bypasses the outer
set translation. Only elements that need a recursive translation are
premises. The caller never owes a term for an untyped integer. -/
def BitChildren (j k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (t : Ty) (r : SExpr) : Prop :=
  match r.k with
  | .set (x::xs) => ∀ i e, (x::xs)[i]? = some e → Check.untypedLiteral e ≠ true →
      BodyLimits.AtTypeScan j cx (k-2-i) e → ∃ a, trAt (k-2-i) Φ Γ cx t e = .ok a
  | _ => BodyLimits.AtTypeScan j cx k r → ∃ a, trAt k Φ Γ cx (.set t) r = .ok a

theorem bitSetTerm {j s w}
    (scan : BitSetScan j cx k r)
    (children : BitChildren j k Φ Γ cx (.bv s w) r) :
    ∃ a, trAt k Φ Γ cx (.set (.bv s w)) r = .ok a := by
  obtain ⟨kind,pos⟩ := r
  cases kind <;> try exact children scan
  case set xs =>
    cases xs with
    | nil => exact children scan
    | cons x xs =>
      obtain ⟨_,room,each⟩ := scan
      cases k with
      | zero => contradiction
      | succ k =>
        have enough : (x::xs).length < k := room
        have items : Elements k Φ Γ cx (.bv s w) (x::xs) := by
          intro i e hit
          by_cases direct : Check.untypedLiteral e = true
          · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
            obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show k-1-i ≠ 0 by omega)
            rw [eq]
            exact BodyExpr.BVLiteral.argument (untypedBits direct)
          · exact children i e hit direct (each i e hit)
        obtain ⟨ts,run,_⟩ := elements enough items
        simp [trAt.eq_def,run,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

theorem literalChildren {j} (lit : Check.literalSet r = true) :
    BitChildren j k Φ Γ cx τ r := by
  rw [Check.literalSet.eq_def] at lit
  split at lit
  · rename_i xs pos
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have all : (x::xs).all Check.untypedLiteral = true := (Bool.and_eq_true _ _).mp lit |>.2
      intro i e hit other
      have mem := List.mem_of_getElem? hit
      exact False.elim (other (List.all_eq_true.mp all e mem))
  · contradiction

/-- A range supplies the probe type. The two endpoint checks run inside
the right operand, before its recording and the left operand check. -/
structure RangeVisit (d : Nat) (before after : St) (l lo hi : SExpr)
    (inc : Bool) (pos : Span) where
  i : Nat
  depth : d = i+3
  domain : V
  mid : St
  right : (Check.exprAt d (.mk (.range lo hi inc) pos) none).run before = .ok (domain,mid)
  element : domain.ty = .set .int
  a : V
  u : St
  b : V
  z : St
  lower : (Check.exprAt i lo (some .int)).run before = .ok (a,u)
  upper : (Check.exprAt i hi (some .int)).run u = .ok (b,z)
  probe : V
  left : (Check.exprAt d l (some .int)).run mid = .ok (probe,after)

variable {lo hi : SExpr} {inc : Bool} {pos : Span}

theorem rangeVisit (run : ProbeRun d before l (.mk (.range lo hi inc) pos) after) :
    Nonempty (RangeVisit d before after l lo hi inc pos) := by
  have test : (Check.needsContext (.mk (.range lo hi inc) pos)).run before =
      .ok (false,before) := rfl
  cases run with
  | literal lit => contradiction
  | infer _ check => rw [test] at check; cases check
  | @known s v mid a t _ check right element left =>
    rw [test] at check
    cases check
    obtain ⟨i,raw,z,depth,trace⟩ := BodyExpr.traceExpr right
    cases i with
    | zero =>
      have bad := trace.body
      rw [Check.exprBodyAt.eq_1] at bad
      contradiction
    | succ i =>
      obtain ⟨ty,x,u,y,lower,upper⟩ := BodyExpr.intervalRun trace.body
      have shape : v.ty = .set .int := by rw [trace.resultEq]; exact ty
      rw [shape] at element
      cases element
      exact ⟨⟨i,depth,v,mid,right,shape,x,u,y,z,lower,upper,a,left⟩⟩

/-- The final read of the left slot can differ from the intrinsic type
after coercion. Its layout still agrees with the integer expectation. -/
theorem RangeVisit.noBits (visit : RangeVisit d before after l lo hi inc pos)
    (record : before.record = true)
    (domain : BodyStmt.TypeWrite.Survives cx visit.mid pos)
    (probe : BodyStmt.TypeWrite.Survives cx after l.sp) :
    (bvAt cx l.sp <|> bvAt cx pos) = none := by
  obtain ⟨_,read,_,exactType⟩ := BodyStmt.TypeWrite.agreement visit.right record domain
  have active := (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) visit.right).record
  obtain ⟨t,left,compat,_⟩ := BodyStmt.TypeWrite.agreement visit.left (active.trans record) probe
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr visit.left
  have int : Front.lay cx.st Front.layDepth t = some .int :=
    (BodyExpr.compatibleLayout compat).trans trace.intLayout
  change cx.tyAtRec cx.unit pos = _ at read
  simp only [bvAt,left,read,exactType rfl,visit.element,Bind.bind,Option.bind,int]
  rfl

/-- Range operands come from the actual checker visits. Only the
recording history is needed to select the integer branch. -/
def ProbeChildren (d j k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (before after : St) (l r : SExpr) : Prop :=
  match r with
  | .mk (.range lo hi inc) pos =>
      ∀ visit : RangeVisit d before after l lo hi inc pos,
      BodyStmt.TypeWrite.Survives cx visit.mid pos ∧
      BodyStmt.TypeWrite.Survives cx after l.sp ∧
      (BodyLimits.AtTypeScan j cx k l → ∃ u, trAt k Φ Γ cx .int l = .ok u) ∧
      (BodyLimits.AtTypeScan j cx k lo → ∃ u, trAt k Φ Γ cx .int lo = .ok u) ∧
      (BodyLimits.AtTypeScan j cx k hi → ∃ u, trAt k Φ Γ cx .int hi = .ok u)
  | _ =>
    match bvAt cx l.sp <|> bvAt cx r.sp with
    | some (s,w) =>
        (BodyLimits.AtTypeScan j cx k l → ¬ BodyExpr.BVLiteral (.bv s w) l →
          ∃ u, trAt k Φ Γ cx (.bv s w) l = .ok u) ∧
        (Check.literalSet r ≠ true → BitChildren j k Φ Γ cx (.bv s w) r)
    | none => ∃ σ,
        (BodyLimits.AtTypeScan j cx k l → ∃ u, trAt k Φ Γ cx σ l = .ok u) ∧
        (BodyLimits.Scanned j cx k (.value r) → ∃ u, tr k Φ Γ cx r = .ok ⟨.set σ,u⟩)

theorem probeChildren {j} (scan : ProbeScans j cx k l r)
    (record : before.record = true) (run : ProbeRun d before l r after)
    (children : ProbeChildren d j k Φ Γ cx before after l r) : ProbeTerms k Φ Γ cx l r := by
  obtain ⟨left,right⟩ := scan
  unfold ProbeChildren at children
  unfold ProbeTerms
  split at children
  · obtain ⟨visit⟩ := rangeVisit run
    obtain ⟨domain,probe,lhs,lo,hi⟩ := children visit
    erw [visit.noBits record domain probe]
    exact ⟨lhs left,lo right.1,hi right.2⟩
  · rename_i ordinary
    split at right
    · rename_i lo hi inc eq
      obtain ⟨kind,pos⟩ := r
      change kind = _ at eq
      subst kind
      exact False.elim (ordinary _ _ _ _ rfl)
    · rw [probeBits_eq] at right
      cases hit : (bvAt cx l.sp <|> bvAt cx r.sp) with
      | some pair =>
        obtain ⟨s,w⟩ := pair
        rw [hit] at children right
        refine ⟨probeArgument left (children.1 left),bitSetTerm right ?_⟩
        by_cases literal : Check.literalSet r = true
        · exact literalChildren literal
        · exact children.2 literal
      | none =>
        rw [hit] at children right
        obtain ⟨σ,lhs,rhs⟩ := children
        change PlainProbe k Φ Γ cx l r
        unfold PlainProbe
        split
        · exact False.elim (ordinary _ _ _ _ rfl)
        · exact ⟨σ,lhs left,rhs right⟩

/-- Invert the binary dispatch and its fuel charges before selecting the
operands of the actual probe order. -/
theorem scannedMembership {j : Nat} {v : V} {z : St}
    (here : BodyExpr.ExprReached rs (d+1) before (.mk (.binary .in_ l r) sp)
      want raw after v z (k+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (scan : BodyLimits.Scanned (j+1) cx (k+1) (.value (.mk (.binary .in_ l r) sp)))
    (children : ∀ i, d = i+1 → ProbeRun i before l r after →
      ProbeChildren i j (k-1) Φ Γ cx before after l r) :
    BodyExpr.Ready (k+1) Φ Γ cx (.mk (.binary .in_ l r) sp) τ := by
  obtain ⟨room,visits⟩ := membershipScan plain scan
  cases d with
  | zero =>
    have checked := here.body
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k,Check.binaryAt.eq_1] at checked
    contradiction
  | succ i =>
    cases k with
    | zero => contradiction
    | succ n =>
      apply membership here plain
      exact fun run => probeChildren visits here.recording run (children i rfl run)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
