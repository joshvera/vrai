import Pipeline.Surface.Tr.Whole.Records.BodyValueBranch

/-! F0019, #440. Operand visits after the outer expression charge.
Binary operators pay one more unit than indexing and ranges. Membership
has its own traversal for ranges and nonempty bitvector sets. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Result Problem site typed budget stop splitRun)
open BodyLimits.Failure (visit charge valueSite expected)

namespace ValueOperands

inductive Form : ExprKind → Prop where
  | digits : Form (.bitVec raw)
  | projection : Form (.component x i pos)
  | index : Form (.index x i)
  | range : Form (.range lo hi closed)
  | unary : Form (.unary op x)
  | binary (other : op ≠ .in_) : Form (.binary op x y)

def input (c : ScanCx) (atType : Bool) (n : Nat) (x : Expr) : Child :=
  if atType then .expected c n x else .job c n (.value x)

def hasDigit (raw : String) :=
  let digits := if raw.startsWith "-" then raw.drop 1 else raw.toSlice
  (digits.takeWhile (fun x => x.isDigit || x == '_')).toString.toList.any Char.isDigit

inductive Plan where
  | done
  | digits (raw : String)
  | invert (fuel : Nat) (x : Expr)
  | one (atType : Bool) (fuel : Nat) (x : Expr)
  | two (atType : Bool) (fuel : Nat) (x y : Expr)

def bits (c : ScanCx) (a b : Expr) :=
  [a,b].any fun v => (typed c v.sp >>= Front.lay c.st Front.layDepth) matches some (.bv ..)

def plan (c : ScanCx) (n : Nat) : ExprKind → Plan
  | .bitVec raw => .digits raw
  | .component x _ _ => .one true n x
  | .index x i => .two false n x i
  | .range x y _ => .two true n x y
  | .unary .not x => .invert n x
  | .unary .neg x =>
    match x.k with
    | .int _ => .done
    | .bitVec _ => .one false n x
    | _ => .one true n x
  | .binary op x y =>
    let m := n-1
    match op with
    | .eq | .ne | .sub | .union | .intersect | .concat =>
      .two (bits c x y) m x y
    | _ => .two true m x y
  | _ => .done

def Plan.run (d : Nat) (c : ScanCx) (s : Span) : Plan → Result
  | .done => pure ()
  | .digits raw => do
    unless hasDigit raw do
      stop c s .bitDigits raw
  | .invert n x => do
    if (typed c x.sp).any Check.isBv then stop c s .bitNot "bit-vector not"
    expected d c n x
  | .one atType n x => (input c atType n x).run d
  | .two atType n x y => do
    if atType then expected d c n x else visit d c n (.value x)
    expected d c n y

variable {d n : Nat} {c : ScanCx} {s : Span} {p : Problem} {k : ExprKind} {child : Child}
  {tag : BodyLimits.Tag}

private def scan (d : Nat) (c : ScanCx) (n : Nat) (s : Span) (k : ExprKind) : Result := do
  site c s
  budget c s (n-charge c s) "expression"
  (plan c (valueBudget c n s) k).run d c s

theorem Form.run (form : Form k) (clean : site c s = .ok ()) (room : charge c s < n) :
    visit (d+1) c n (.value (.mk k s)) = (plan c (valueBudget c n s) k).run d c s := by
  have paid : budget c s (n - charge c s) "expression" = .ok () := by
    simp [budget,Nat.ne_of_gt (Nat.sub_pos_of_lt room),pure,Except.pure]
  have eq : visit (d+1) c n (.value (.mk k s)) = scan d c n s k := by
    cases form with
    | projection | index | range => rfl
    | @unary op x =>
      cases op with
      | neg => cases x with | mk kind _ => cases kind <;> rfl
      | not => rfl
    | @binary op x y other => cases op <;> first | contradiction | rfl
    | digits => rfl
  rw [eq,scan,clean,paid]
  rfl


inductive Fault (c : ScanCx) : Plan → BodyLimits.Tag → Prop where
  | digits (none : hasDigit raw = false) : Fault c (.digits raw) .bitDigits
  | invert {x : Expr} (bv : (typed c x.sp).any Check.isBv = true) : Fault c (.invert m x) .bitNot

inductive Edge (c : ScanCx) : Plan → Child → Prop where
  | invert {x : Expr} (plain : (typed c x.sp).any Check.isBv = false) :
      Edge c (.invert m x) (.expected c m x)
  | one : Edge c (.one atType m x) (input c atType m x)
  | left : Edge c (.two atType m x y) (input c atType m x)
  | right : Edge c (.two atType m x y) (.expected c m y)

private theorem pairRun {atType x y} :
    (Plan.two atType n x y).run d c s = (do
      (input c atType n x).run d
      expected d c n y) := by
  cases atType <;> rfl

theorem Edge.state {a} (edge : Edge c a child) : child.state = c.st := by
  cases edge <;> try rfl
  all_goals unfold input; split <;> rfl

theorem Edge.passes (form : Form k) (edge : Edge c (plan c (valueBudget c n s) k) child)
    (ok : visit (d+1) c n (.value (.mk k s)) = .ok ()) : child.run d = .ok () := by
  obtain ⟨clean,room⟩ := valueSite ok
  rw [form.run (s := s) clean room] at ok
  generalize plan c (valueBudget c n s) k = a at ok edge
  cases edge with
  | invert plain =>
    simp only [Plan.run,plain,Bool.false_eq_true,↓reduceIte] at ok
    exact ok
  | one => exact ok
  | left => rw [pairRun] at ok; exact (splitRun ok).choose_spec.1
  | right => rw [pairRun] at ok; exact (splitRun ok).choose_spec.2

theorem Fault.rejects (form : Form k) (why : Fault c (plan c (valueBudget c n s) k) tag) :
    visit (d+1) c n (.value (.mk k s)) ≠ .ok () := by
  intro ok
  obtain ⟨clean,room⟩ := valueSite ok
  rw [form.run (s := s) clean room] at ok
  generalize plan c (valueBudget c n s) k = a at ok why
  cases why with
  | digits none => rw [Plan.run,none] at ok; contradiction
  | invert bv => rw [Plan.run,bv] at ok; contradiction

theorem failure {a : Plan} (bad : a.run d c s = .error p) :
    (Located c s p ∧ ∃ tag, p.kind = .limit tag ∧ Fault c a tag) ∨
      ∃ child, Edge c a child ∧ child.run d = .error p := by
  cases a with
  | done => contradiction
  | digits raw =>
    cases test : hasDigit raw <;> rw [Plan.run,test] at bad
    · cases bad
      exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.digits test⟩
    contradiction
  | invert n x =>
    cases test : (typed c x.sp).any Check.isBv <;> rw [Plan.run,test] at bad
    · exact .inr ⟨_,.invert test,bad⟩
    cases bad
    exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.invert test⟩
  | one => exact .inr ⟨_,.one,bad⟩
  | two =>
    rw [pairRun] at bad
    rcases failedBind bad with err | ⟨_,_,err⟩
    · exact .inr ⟨_,.left,err⟩
    exact .inr ⟨_,.right,err⟩

end ValueOperands

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
