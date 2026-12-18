import Pipeline.Surface.Tr.Whole.Records.BodyEndpointIntegerPair

/-! F0019, #440. The scanner and translator both choose bitvector
arithmetic from the operand layouts. Integer subtraction consumes a
value on the left, while the other operations consume two trAt terms. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface TypedTLA
open BodyLimits (ScanCx site typed)
open BodyLimits.Failure (visit valueSite charge expected immediate)
variable {c : ScanCx} {cx : Cx} {l r x : SExpr} {s : Span} {cut : Check.St}
  {d n k : Nat} {g : Graph} {m : String} {op : BinaryOp} {Φ : FnTyEnv} {Γ : TyEnv}

namespace IntegerOp

/-- The left value of a subtraction omits the expected-type wrapper. -/
def leftFuel (op : BinaryOp) (j : Nat) := if op == .sub then j+1 else j

def Numeric (c : ScanCx) (x : SExpr) :=
  site c x.sp = .ok () → IntegerSite c x.sp ∨ typed c x.sp = none

theorem Numeric.none (h : Numeric c x) (clean : site c x.sp = .ok ()) : bvAt c x.sp = none := by
  rcases h clean with slot | miss
  · exact slot.noBits
  unfold typed at miss
  rw [bvAt,miss]
  rfl

private theorem noImmediate (noBits : Numeric c x)
    (ok : expected d c (n+1) x = .ok ()) : visit d c n (.value x) = .ok () := by
  rw [BodyLimits.Failure.expectedSucc] at ok
  split at ok
  · rename_i direct
    unfold BodyLimits.immediateCheck at ok
    obtain ⟨_,clean,_⟩ := BodyLimits.splitRun ok
    unfold immediate at direct
    rcases noBits clean with ⟨ty,read,scalar⟩ | miss
    · rw [read] at direct
      cases ty <;> contradiction
    rw [miss] at direct; contradiction
  exact ok

private theorem ordinary (left : bvAt c l.sp = none) (right : bvAt c r.sp = none) :
    ValueOperands.bits c l r = false := by
  have bit {sp} (absent : bvAt c sp = none) :
      ((typed c sp >>= Front.lay c.st Front.layDepth) matches some (.bv ..)) = false := by
    unfold bvAt at absent
    unfold typed
    split
    · rename_i eq; rw [eq] at absent; contradiction
    · rfl
  simp only [ValueOperands.bits,List.any_cons,List.any_nil]
  exact congr (congrArg Bool.or (bit left)) (congrArg (· || false) (bit right))

theorem inputs (kind : IntegerOp op)
    (left : Numeric c l)
    (right : IntegerVisit c cut r) (hc : Check.checkModel g m true = .ok c.st)
    (ok : visit (d+1) c n (.value (.mk (.binary op l r) s)) = .ok ()) :
    ∃ j, valueBudget c n s - 1 = j+1 ∧
      visit d c (leftFuel op j) (.value l) = .ok () ∧ visit d c j (.value r) = .ok () := by
  have other : op ≠ .in_ := by
    cases kind with
    | sub => nofun
    | arithmetic arith => cases arith <;> nofun
  obtain ⟨clean,room⟩ := valueSite ok
  rw [ValueOperands.Form.run (s := s) (.binary other) clean room] at ok
  have plan : ValueOperands.plan c (valueBudget c n s) (.binary op l r) =
      .two (if op == .sub then ValueOperands.bits c l r else true) (valueBudget c n s - 1) l r := by
    cases kind with
    | sub => rfl
    | arithmetic arith => cases arith <;> rfl
  have both {atType m} : (ValueOperands.Plan.two atType m l r).run d c s =
      ((if atType then expected d c m l else visit d c m (.value l)) >>= fun _ =>
        expected d c m r) := by cases atType <;> rfl
  rw [plan,both] at ok
  obtain ⟨_,lhs,rhs⟩ := BodyLimits.splitRun ok
  obtain ⟨j,paid,seen⟩ := right.expectedChild hc rhs
  refine ⟨j,paid,?_,seen⟩
  rw [paid] at lhs
  cases kind with
  | arithmetic arith => cases arith <;> exact noImmediate left lhs
  | sub =>
    cases bits : ValueOperands.bits c l r with
    | false => rw [bits] at lhs; exact lhs
    | true =>
      rw [bits] at lhs
      have one := noImmediate left lhs
      cases d with
      | zero => contradiction
      | succ d =>
        have none := ordinary (l := l) (r := r) (left.none (valueSite one).1)
          (right.recorded hc (valueSite seen).1).noBits
        exact False.elim (by rw [none] at bits; contradiction)

private theorem binary (kind : IntegerOp op) (left : bvAt cx l.sp = none)
    (right : bvAt cx r.sp = none)
    (lhs : BodyExpr.Ready (leftFuel op k) Φ Γ cx l .int)
    (rhs : BodyExpr.Ready k Φ Γ cx r .int) :
    ∃ a, trBinary (k+2) Φ Γ cx op l r = .ok ⟨.int,a⟩ := by
  have no : (bvAt cx l.sp <|> bvAt cx r.sp) = none := by rw [left,right]; rfl
  obtain ⟨b,second⟩ := rhs.2
  cases kind with
  | arithmetic arith =>
    obtain ⟨a,first⟩ := lhs.2
    have cost : leftFuel op k = k := by cases arith <;> rfl
    rw [cost] at first
    cases arith <;> rw [trBinary] <;> simp only [no,first,second] <;> exact ⟨_,rfl⟩
  | sub =>
    obtain ⟨a,first⟩ := lhs.1
    change tr (k+1) Φ Γ cx l = _ at first
    rw [trBinary]
    simp only [no,first,Bind.bind,Except.bind,
      show (STm.mk .int a).at .int "an integer" = .ok a from rfl,second]
    exact ⟨_,rfl⟩

theorem unwrapped (kind : IntegerOp op) (skip : IntegerSite.Skip cx s)
    (left : bvAt cx l.sp = none) (right : bvAt cx r.sp = none)
    (lhs : BodyExpr.Ready (leftFuel op k) Φ Γ cx l .int)
    (rhs : BodyExpr.Ready k Φ Γ cx r .int) :
    ∃ a, tr (k+3) Φ Γ cx (.mk (.binary op l r) s) = .ok ⟨.int,a⟩ := by
  rw [tr.eq_def]
  rcases skip with plain | ⟨_,want,done⟩
  · simp only [plain]
    exact kind.binary left right lhs rhs
  simp only [want,done,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  exact kind.binary left right lhs rhs

/-- A flattened intermediate has no intrinsic write. Its parent still
consults its layout, and the conversion wrapper still consults its mark. -/
def Root (c : ScanCx) (s : Span) : Prop :=
  site c s = .ok () → IntegerSite c s ∨ (typed c s = none ∧ c.wantAtRec c.unit s = none)

theorem term (kind : IntegerOp op) (root : Root c s) (left : Numeric c l)
    (right : IntegerVisit c cut r) (hc : Check.checkModel g m true = .ok c.st)
    (ok : visit (d+1) c n (.value (.mk (.binary op l r) s)) = .ok ())
    (lhs : ∀ j, visit d c j (.value l) = .ok () → IntegerTerm c j l)
    (rhs : ∀ j, visit d c j (.value r) = .ok () → IntegerTerm c j r) :
    IntegerTerm c n (.mk (.binary op l r) s) := by
  obtain ⟨clean,room⟩ := valueSite ok
  obtain ⟨j,paid,one,two⟩ := kind.inputs left right hc ok
  cases d with
  | zero => contradiction
  | succ d =>
    have nl := left.none (valueSite one).1
    have nr := (right.recorded hc (valueSite two).1).noBits
    intro Γ met fuel enough
    let ctx := {c.toCx with locals := [], self := none, met}
    have core : ∀ k mark, fuel - charge c s ≤ k+1 → IntegerSite.Skip {ctx with met := mark} s →
        ∃ a, tr (k+1) .empty Γ {ctx with met := mark} (.mk (.binary op l r) s) = .ok ⟨.int,a⟩ := by
      intro k mark le skip
      unfold valueBudget at paid
      have bound : j+2 ≤ k := by omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
      rw [Nat.add_comm 2 k] at bound ⊢
      have leftLe : leftFuel op j ≤ leftFuel op k := by
        unfold leftFuel
        split <;> omega
      exact kind.unwrapped skip nl nr (lhs _ one Γ mark _ leftLe) (rhs _ two Γ mark k (by omega))
    rcases root clean with read | ⟨_,plain⟩
    · exact IntegerSite.ready (cx := ctx) read (Nat.lt_of_lt_of_le room enough) core
    cases fuel with
    | zero => omega
    | succ k =>
      obtain ⟨a,raw⟩ := core k met (Nat.sub_le ..) (.inl plain)
      exact ⟨⟨a,raw⟩,⟨a,BodyExpr.intAt raw⟩⟩

end IntegerOp

/-- A direct pair has two recorded operands. The separate chain case
uses the same translation step on unrecorded intermediate results. -/
theorem IntegerVisit.binary (h : IntegerVisit c cut (.mk (.binary op l r) s))
    (kind : IntegerOp op) (plain : BodyExpr.sameLeft op l = false)
    (hc : Check.checkModel g m true = .ok c.st)
    (ok : visit (d+1) c n (.value (.mk (.binary op l r) s)) = .ok ())
    (lhs : ∀ j, IntegerVisit c cut l → visit d c j (.value l) = .ok () → IntegerTerm c j l)
    (rhs : ∀ j, IntegerVisit c cut r → visit d c j (.value r) = .ok () → IntegerTerm c j r) :
    IntegerTerm c n (.mk (.binary op l r) s) := by
  obtain ⟨one,two⟩ := h.direct kind plain
  exact kind.term (fun ok => .inl (h.recorded hc ok)) (fun ok => .inl (one.recorded hc ok))
    two hc ok (fun j => lhs j one) (fun j => rhs j two)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
