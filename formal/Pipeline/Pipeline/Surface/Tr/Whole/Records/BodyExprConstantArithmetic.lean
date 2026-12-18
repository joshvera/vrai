import Pipeline.Surface.Tr.Whole.Records.BodyExprConstantRegion
import Pipeline.Surface.Tr.Whole.Records.BodyExprImmediate

/-! F0019, #440. Arithmetic constant operands use their actual checker
intervals, even when the first source operand was checked last. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLayout BodyLayout.Operand
open BodyLimits (ScanCx)

variable {q : ScanCx} {a b z : St} {d : Nat} {x l r : SExpr}
  {w : Option Check.Ty} {v : V} {s : Span} {op : BinaryOp} {τ : Ty} {t : Check.Ty}

local notation "walk" => BodyLimits.Occurrence.visit

/-- The occurrence walk remains in source order. Apply the right
interval before the protected left slot and the left interval after
the protected right slot. -/
theorem ConstantRegion.reverse {full} (reg : ConstantRegion q b z x full) (pair : Pair l r x)
    (first : Interval b a r) (last : Interval a z l) :
    ConstantRegion q a z l true ∧ ConstantRegion q b a r true := by
  obtain ⟨left,right⟩ := reg.slots.reverse pair first last
  refine ⟨⟨left,?_⟩,⟨right,?_⟩⟩
  · intro y cost _ keep
    have both : ∀ n, Cost y.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq (cost n) growsVisit
    obtain ⟨whole,proper⟩ := pair.enclose (x := y) both
    apply reg.vacant (y := y) whole (fun _ => proper)
    rintro m (_|n) start room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [pair.walks] at room
    obtain ⟨here,away⟩ := (room.split growsAdd (both n)).2.split (cost n) growsVisit
    exact keep (first.safe (child.expr (d := n) fun _ => away.none growsVisit) start) here
  · intro y cost _ keep
    have both : ∀ n, Cost y.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq growsVisit (cost n)
    obtain ⟨whole,proper⟩ := pair.enclose (x := y) both
    apply reg.vacant (y := y) whole (fun _ => proper)
    rintro m (_|n) start room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [pair.walks] at room
    obtain ⟨away,here⟩ := (room.split growsAdd (both n)).2.split growsVisit (cost n)
    exact last.safe (child.expr (d := n) fun _ => away.none growsVisit) (keep start here)

/-- A skipped arithmetic prefix contributes neither a width nor a
conversion. The enclosing operator can still read its right operand. -/
theorem ConstantRegion.arithmeticSkip (reg : ConstantRegion q b z (.mk (.binary op l r) s) true)
    (tree : ArithSpine op d t (d+4) b (.mk (.binary op l r) s) v z) :
    q.wantAtRec q.unit s = none ∧ bvAt q s = none := by
  have pos : ArithPrefix op (.mk (.binary op l r) s) (.mk (.binary op l r) s) :=
    .here (by cases op <;> rfl)
  obtain ⟨hit,plain⟩ := reg.vacant (y := .mk (.binary op l r) s) pos.cost (by simp)
    (fun h room => pos.preserve tree room h)
  simp only [_root_.Surface.Expr.sp] at hit
  exact ⟨plain,by rw [bvAt,hit]; rfl⟩

/-- A real visit has a layout even inside a flattened chain. In
contrast, a skipped prefix inherits its layout from the first leaf. -/
inductive ConstantNumber (q : ScanCx) : SExpr → Ty → Prop where
  | actual {d e w b z v τ} (run : (Check.exprAt d e w).run b = .ok (v,z))
      (good : Index.Good (Index.extent b) w) (reg : ConstantRegion q b z e true)
      (layout : RecordedLayout q e.sp τ) : ConstantNumber q e τ
  | flattened {op d t b l r sp v z τ}
      (tree : ArithSpine op d t (d+4) b (.mk (.binary op l r) sp) v z)
      (reg : ConstantRegion q b z (.mk (.binary op l r) sp) true)
      (layout : Front.lay q.st Front.layDepth t = some τ) :
      ConstantNumber q (.mk (.binary op l r) sp) τ

theorem ConstantRegion.resultLayout (reg : ConstantRegion q b z x true)
    (run : (Check.exprAt d x w).run b = .ok (v,z))
    (lay : Front.lay q.st Front.layDepth v.ty = some τ) : RecordedLayout q x.sp τ := by
  obtain ⟨_,hit,ok⟩ := reg.read run
  unfold RecordedLayout
  rw [hit]
  exact (compatibleLayout ok).trans lay

theorem ConstantNumber.spine {full}
    (tree : ArithSpine op d t (d+4) b (.mk (.binary op l r) s) v z)
    (reg : ConstantRegion q b z (.mk (.binary op l r) s) full)
    (layout : Front.lay q.st Front.layDepth t = some τ) :
    (∃ u, scalar u = some t) ∧ ConstantNumber q l τ ∧ ConstantNumber q r τ ∧
    RecordedLayout q r.sp τ := by
  cases tree with
  | @branch _ _ a _ _ _ _ _ _ _ left right ty _ =>
    have good := wantScalar a ty
    obtain ⟨lhs,rhs⟩ := reg.split .binary (intervalSpine (arithmeticVisits left))
      (BodyLayout.Operand.interval right good)
    have hit := rhs.resultLayout right ((scalarLayout ty _).trans layout)
    refine ⟨⟨_,ty⟩,?_,.actual right good rhs hit,hit⟩
    cases left with
    | leaf _ run lt =>
      exact .actual run Index.Good.none lhs (lhs.resultLayout run ((scalarLayout lt _).trans layout))
    | branch prev run lt combine =>
      exact .flattened (.branch prev run lt combine) lhs layout

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
