import Pipeline.Surface.Tr.Whole.Records.BodyCollection
import Pipeline.Surface.Tr.Whole.Records.BodyValueOperands

/-! F0019, #440. Membership always checks its left operand at the
expected type. On the right it visits range endpoints directly, and
can enter a nonempty bitvector set without a second value visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Result Problem site budget splitRun)
open BodyLimits.Failure (visit expected charge valueSite)
open ValueOperands (bits input)

namespace MemberVisit

inductive Right where
  | range (lo hi : Expr)
  | operand (atType : Bool) (x : Expr)
  | literal (s : Span) (x : Expr) (xs : List Expr)

def right (c : ScanCx) (x y : Expr) : Right :=
  if let .range l h _ := y.k then .range l h
  else if bits c x y then
    match y.k with
    | .set (a :: xs) => .literal y.sp a xs
    | _ => .operand true y
  else .operand false y

def Right.run (d : Nat) (c : ScanCx) (n : Nat) : Right → Result
  | .range lo hi => do expected d c n lo; expected d c n hi
  | .operand atType x => (input c atType n x).run d
  | .literal s x xs => do
    budget c s n "expected type"
    site c s
    (CollectionLiteral.values .set (x :: xs)).run d c s (n-1)

private def bitSet (d : Nat) (c : ScanCx) (n : Nat) (y : Expr) : Result := do
  let .set xs := y.k | return ← expected d c n y
  if xs.isEmpty then return ← expected d c n y
  budget c y.sp n "expected type"
  site c y.sp
  for (x,i) in xs.zipIdx do expected d c (n-2-i) x
  budget c y.sp (n-1-xs.length) "literal list"

private def rhs (d : Nat) (c : ScanCx) (n : Nat) (x y : Expr) : Result := do
  if let .range l h _ := y.k then
    expected d c n l
    expected d c n h
  else if bits c x y then bitSet d c n y else visit d c n (.value y)

variable {d n : Nat} {c : ScanCx} {p : Problem} {x y : Expr} {s z : Span} {r : Right}
  {child : Child} {tag : BodyLimits.Tag}

private theorem bitSetRun : bitSet d c n y = (match y.k with
    | .set (a :: xs) => Right.literal y.sp a xs
    | _ => .operand true y).run d c n := by
  have sub : n-2 = n-1-1 := by omega
  unfold bitSet
  rw [sub]
  cases y with
  | mk k sp =>
    cases k <;> try rfl
    case set xs => cases xs <;> rfl

private theorem rhsRun : rhs d c n x y = (right c x y).run d c n := by
  unfold rhs right
  split
  · rfl
  split
  · exact bitSetRun
  rfl

def run (d : Nat) (c : ScanCx) (n : Nat) (x y : Expr) : Result := do
  expected d c n x
  (right c x y).run d c n

theorem valueRun (clean : site c s = .ok ()) (room : charge c s < n) :
    visit (d+1) c n (.value (.mk (.binary .in_ x y) s)) =
      run d c (valueBudget c n s - 1) x y := by
  have paid : budget c s (n - charge c s) "expression" = .ok () := by
    simp [budget,Nat.ne_of_gt (Nat.sub_pos_of_lt room),pure,Except.pure]
  have eq : visit (d+1) c n (.value (.mk (.binary .in_ x y) s)) = (do
      site c s
      budget c s (n-charge c s) "expression"
      expected d c (valueBudget c n s - 1) x
      rhs d c (valueBudget c n s - 1) x y) := by rfl
  rw [eq,clean,paid,rhsRun]
  rfl


inductive Edge (c : ScanCx) (fuel : Nat) (a : Expr) : Right → Child → Prop where
  | left : Edge c fuel a rhsPlan (.expected c fuel a)
  | lower : Edge c fuel a (.range lo hi) (.expected c fuel lo)
  | upper : Edge c fuel a (.range lo hi) (.expected c fuel hi)
  | operand : Edge c fuel a (.operand atType b) (input c atType fuel b)
  | entry (edge : CollectionLiteral.Entry c (fuel-1) (.values .set (b :: bs)) item) :
      Edge c fuel a (.literal pos b bs) item

inductive Fault (c : ScanCx) (fuel : Nat) : Right → Span → BodyLimits.Tag → Prop where
  | zero (spent : fuel = 0) : Fault c fuel (.literal pos b bs) pos .bodyFuel
  | recorded (why : SiteLimit c pos 64 t) : Fault c fuel (.literal pos b bs) pos t
  | literal (why : CollectionLiteral.Issue c pos (fuel-1) (.values .set (b :: bs)) (.limit t)) :
      Fault c fuel (.literal pos b bs) pos t

theorem Edge.state (edge : Edge c n x r child) : child.state = c.st := by
  cases edge with
  | operand => unfold input; split <;> rfl
  | entry edge => exact edge.state
  | _ => rfl

theorem Edge.passes (edge : Edge c (valueBudget c n s - 1) x (right c x y) child)
    (ok : visit (d+1) c n (.value (.mk (.binary .in_ x y) s)) = .ok ()) :
    child.run d = .ok () := by
  obtain ⟨clean,room⟩ := valueSite ok
  rw [valueRun (s := s) clean room,run] at ok
  obtain ⟨_,first,last⟩ := splitRun ok
  generalize right c x y = side at edge last
  cases edge with
  | left => exact first
  | lower => rw [Right.run] at last; exact (splitRun last).choose_spec.1
  | upper => rw [Right.run] at last; exact (splitRun last).choose_spec.2
  | operand => exact last
  | entry edge =>
    rw [Right.run] at last
    exact edge.checked (splitRun (splitRun last).choose_spec.2).choose_spec.2

theorem Fault.rejects (why : Fault c (valueBudget c n s - 1) (right c x y) z tag) :
    visit (d+1) c n (.value (.mk (.binary .in_ x y) s)) ≠ .ok () := by
  intro ok
  obtain ⟨clean,room⟩ := valueSite ok
  rw [valueRun (s := s) clean room,run] at ok
  obtain ⟨_,_,last⟩ := splitRun ok
  generalize right c x y = side at why last
  cases why with
  | zero spent => rw [Right.run,spent] at last; contradiction
  | recorded why =>
    rw [Right.run] at last
    exact why.rejects (splitRun (splitRun last).choose_spec.2).choose_spec.1
  | literal why =>
    rw [Right.run] at last
    exact why.excludes (splitRun (splitRun last).choose_spec.2).choose_spec.2

theorem failure {g : Graph} {m : String} (hc : Check.checkModel g m true = .ok c.st)
    (bad : run d c n x y = .error p) :
    (∃ z tag, Located c z p ∧ p.kind = .limit tag ∧ Fault c n (right c x y) z tag) ∨
      ∃ child, Edge c n x (right c x y) child ∧ child.run d = .error p := by
  rw [run] at bad
  rcases failedBind bad with err | ⟨_,_,rest⟩
  · exact .inr ⟨_,.left,err⟩
  generalize right c x y = side at rest ⊢
  cases side with
  | range lo hi =>
    rw [Right.run] at rest
    rcases failedBind rest with err | ⟨_,_,err⟩
    · exact .inr ⟨_,.lower,err⟩
    exact .inr ⟨_,.upper,err⟩
  | operand => exact .inr ⟨_,.operand,rest⟩
  | literal pos b bs =>
    rw [Right.run] at rest
    rcases failedBind rest with spent | ⟨_,_,rest⟩
    · cases n with
      | zero =>
        cases spent
        exact .inl ⟨_,_,⟨rfl,rfl,rfl⟩,rfl,.zero rfl⟩
      | succ => contradiction
    rcases failedBind rest with err | ⟨_,_,entries⟩
    · obtain ⟨loc,t,eq,why⟩ := siteFailure hc err
      exact .inl ⟨_,t,loc,eq,.recorded why⟩
    rcases CollectionLiteral.failure entries with ⟨loc,why⟩ | ⟨_,edge,err⟩
    · generalize p.kind = k at why ⊢
      cases why with
      | spent short => exact .inl ⟨_,_,loc,rfl,.literal (.spent short)⟩
      | missingType empty _ | wrongType empty _ _ => contradiction
    exact .inr ⟨_,.entry edge,err⟩

end MemberVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
