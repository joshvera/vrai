import Pipeline.Surface.Tr.Whole.Records.BodyRecordVisit
import Pipeline.Surface.Tr.Whole.Records.BodyMembership

/-! F0019, #440. Enumerate the remaining value forms. A syntactic
non-value can stop as a missing record, but cannot silently contribute
a named limit after the common site and budget checks. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem budget site)
open BodyLimits.Failure (visit charge)

inductive CompoundForm : ExprKind → Prop where
  | call : CompoundForm (.call f args)
  | method : CompoundForm (.method x m args)
  | field : CompoundForm (.field x f)
  | setOf : CompoundForm (.setOf x bs filter)
  | seqOf : CompoundForm (.seqOf x bs filter)
  | mapOf : CompoundForm (.mapOf key value bs)
  | quant : CompoundForm (.quant q bs body)

inductive NonValue : ExprKind → Prop where
  | if_ : NonValue (.if_ x b none)
  | any : NonValue (.any bs body)
  | random : NonValue (.random name dom out)
  | within : NonValue (.within n b)
  | lambda : NonValue (.lambda style ps ret body)
  | closure : NonValue (.closure ps body)
  | hole : NonValue .hole

theorem NonValue.missing {d n : Nat} {c : ScanCx} {s : Span} {k : ExprKind} {p : Problem}
    (form : NonValue k) (clean : site c s = .ok ()) (room : charge c s < n)
    (bad : visit (d+1) c n (.value (.mk k s)) = .error p) :
    Located c s p ∧ p.kind = .missingRecord := by
  have paid : budget c s (n - charge c s) "expression" = .ok () := by
    simp [budget,Nat.ne_of_gt (Nat.sub_pos_of_lt room),pure,Except.pure]
  have eq : visit (d+1) c n (.value (.mk k s)) = (do
      site c s
      budget c s (n-charge c s) "expression"
      BodyLimits.missing c s "not a checked value") := by cases form <;> rfl
  rw [eq,clean,paid] at bad
  cases bad
  exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩

theorem remainingValue {k : ExprKind} (more : ∀ t, ¬ BodyLimits.Failure.Leaf k t) (other : ¬ ValueBranch k)
    (literal : ¬ ∃ a : CollectionLiteral, k = a.kind)
    (operand : ¬ ValueOperands.Form k)
    (member : ¬ ∃ a b, k = .binary .in_ a b)
    (path : ¬ ∃ pos, PathVisit.Form k pos)
    (record : ¬ ∃ p ts fs b, k = .struct p ts fs b) :
    CompoundForm k ∨ NonValue k := by
  cases k with
  | bool => exact False.elim (more _ .boolean)
  | int => exact False.elim (more _ .integer)
  | selfValue => exact False.elim (more _ .receiver)
  | floatLit => exact False.elim (more _ .floating)
  | charLit => exact False.elim (more _ .char)
  | strLit => exact False.elim (more _ .string)
  | guardedMatch => exact False.elim (more _ .guarded)
  | try_ => exact False.elim (more _ .result)
  | tuple xs => exact False.elim (literal ⟨.values .tuple xs,rfl⟩)
  | seq xs => exact False.elim (literal ⟨.values .seq xs,rfl⟩)
  | set xs => exact False.elim (literal ⟨.values .set xs,rfl⟩)
  | map xs => exact False.elim (literal ⟨.pairs xs,rfl⟩)
  | component | index | range | unary | bitVec => exact False.elim (operand (by constructor))
  | binary op a b =>
    by_cases eq : op = .in_
    · exact False.elim (member ⟨a,b,by rw [eq]⟩)
    exact False.elim (operand (.binary eq))
  | path => exact False.elim (path ⟨_,.plain⟩)
  | genericPath => exact False.elim (path ⟨_,.generic⟩)
  | struct => exact False.elim (record ⟨_,_,_,_,rfl⟩)
  | block => exact False.elim (other .block)
  | match_ => exact False.elim (other .matching)
  | if_ _ _ no =>
    cases no with
    | none => exact .inr .if_
    | some => exact False.elim (other .branch)
  | call | method | field | setOf | seqOf | mapOf | quant => exact .inl (by constructor)
  | any | random | within | lambda | closure | hole => exact .inr (by constructor)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
