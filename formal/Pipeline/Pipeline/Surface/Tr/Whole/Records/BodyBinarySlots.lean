import Pipeline.Surface.Tr.Whole.Records.BodyIntrinsicSlot

/-! F0019, #440. The checker can visit the right operand first to
supply context. Occurrence separation still follows source order. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
local notation "walk" => BodyLimits.Occurrence.visit

namespace Operand
variable {b a z : St} {l r e x : Expr} {d : Nat} {full : Bool}
  {v w : V} {c : ScanCx} {want : Option Check.Ty} {sp : Span} {op : BinaryOp}

theorem Region.reverse (reg : Region c b z e full) (pair : Pair l r e)
    (first : Interval b a r) (last : Interval a z l) :
    Region c a z l true ∧ Region c b a r true := by
  constructor
  · refine ⟨reg.registry,reg.ready,first.indices reg.valid,first.progress.cur.trans reg.home,
      reg.tables,?_⟩
    intro x u site _
    have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq (site.cost n) growsVisit
    obtain ⟨whole,proper⟩ := pair.enclose (x := x) cost
    refine reg.keep ⟨site.later,whole,?_⟩ (fun _ => proper)
    intro mode m k h active room
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [pair.walks] at room
      obtain ⟨focus,away⟩ := (room.split growsAdd (cost m)).2.split (site.cost m) growsVisit
      have pre := first.safe (child.expr (k := k) (d := m) fun _ => away.none growsVisit) h
      exact site.protect pre (first.progress.record.trans active) focus
  · refine ⟨reg.registry,reg.ready,reg.valid,reg.home,last.progress.during.trans reg.tables,?_⟩
    intro x u site _
    have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq growsVisit (site.cost n)
    obtain ⟨whole,proper⟩ := pair.enclose (x := x) cost
    refine reg.keep ⟨site.later.trans last.progress.during,whole,?_⟩ (fun _ => proper)
    intro mode m k h active room
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [pair.walks] at room
      obtain ⟨away,focus⟩ := (room.split growsAdd (cost m)).2.split growsVisit (site.cost m)
      obtain ⟨held,snap⟩ := site.protect h active focus
      exact ⟨last.safe (child.expr (d := m) fun _ => away.none growsVisit) held,snap⟩

theorem Region.afterContext {test} (reg : Region c b z e full)
    (run : (Check.needsContext x).run b = .ok (test,a)) : Region c a z e full := by
  have pre := (Pass.Safe.needsContext x).progress (b := true) run
  have valid := ((Index.Safe.needsContext x) (Index.Extent.refl _) reg.valid run).2.1
  refine ⟨reg.registry,reg.ready,valid,pre.cur.trans reg.home,reg.tables,?_⟩
  intro y u site proper
  refine reg.keep ⟨site.later,site.cost,?_⟩ proper
  intro mode n k h active room
  exact site.protect ((Slots.Safe.needsContext x h run).1) (pre.record.trans active) room

theorem Region.before {α} [Support α] {f : Check.M α} {out} (reg : Region c b z e full)
    (run : f.run a = .ok (out,z)) (effects : Pass.Safe f)
    (slots : ∀ k : Focus, Slots.Safe k f) : Region c b a e full := by
  refine ⟨reg.registry,reg.ready,reg.valid,reg.home,
    (effects.progress (b := true) run).during.trans reg.tables,?_⟩
  intro y u site proper
  refine reg.keep ⟨site.later.trans (effects.progress (b := true) run).during,site.cost,?_⟩ proper
  intro mode n k h active room
  obtain ⟨held,snap⟩ := site.protect h active room
  exact ⟨(slots _ held run).1,snap⟩

theorem Region.rightFirst (reg : Region c b z (.mk (.binary op l r) sp) full)
    (rhs : (Check.exprAt d r none).run b = .ok (v,a))
    (lhs : (Check.exprAt d l want).run a = .ok (w,z))
    (dest : want = none ∨ want = some v.ty) : ValueRecording c l ∧ ValueRecording c r := by
  have good : Index.Good (Index.extent a) want := by
    rcases dest with rfl | rfl
    · exact Index.Good.none
    · exact Index.Good.some
        (((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) reg.valid rhs).2.2 :
          Index.Good (Index.extent a) v.ty)
  obtain ⟨one,two⟩ := reg.reverse .binary (interval rhs Index.Good.none) (interval lhs good)
  exact ⟨one.checked lhs good,two.checked rhs Index.Good.none⟩

theorem Region.sibling {out} (reg : Region c b z (.mk (.binary op l r) sp) full)
    (lhs : (Check.exprAt d l none).run b = .ok (v,a))
    (run : (Check.pairRhsAt d v r).run a = .ok (out,z)) : ValueRecording c l ∧ ValueRecording c r := by
  have good : Index.Good (Index.extent a) v.ty :=
    ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) reg.valid lhs).2.2
  have dest := Index.Good.some (Index.Good.siblingTy good)
  cases d with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ i =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨_,_,inner,post⟩ := bindRun run
    have mid := reg.before post (Pass.Safe.pairCheckedV _ _ _) (fun _ => Slots.Safe.pairCheckedV _ _ _)
    obtain ⟨one,two⟩ := mid.split .binary (interval lhs Index.Good.none) (intrinsicInterval inner dest)
    exact ⟨one.checked lhs Index.Good.none,(two.intrinsic inner dest).1⟩

theorem Region.pair {out} (reg : Region c b z (.mk (.binary op l r) sp) full)
    (run : (Check.pairAt d l r).run b = .ok (out,z)) : ValueRecording c l ∧ ValueRecording c r := by
  cases d with
  | zero => rw [Check.pairAt] at run; contradiction
  | succ i =>
    rw [Check.pairAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,first,h⟩ := bindRun run
    have next := reg.afterContext first
    split at h
    · obtain ⟨_,_,rhs,h⟩ := bindRun h
      split at h
      · obtain ⟨_,_,lhs,done⟩ := bindRun h
        cases done
        exact next.rightFirst rhs lhs (.inr rfl)
      · obtain ⟨_,_,lhs,post⟩ := bindRun h
        have mid := next.before post (Pass.Safe.pairCheckedV _ _ _) (fun _ => Slots.Safe.pairCheckedV _ _ _)
        exact mid.rightFirst rhs lhs (.inl rfl)
    · obtain ⟨_,_,x,h⟩ := bindRun h
      obtain ⟨_,_,y,h⟩ := bindRun h
      have mid := (next.afterContext x).afterContext y
      split at h
      · obtain ⟨_,_,rhs,h⟩ := bindRun h
        obtain ⟨_,_,lhs,done⟩ := bindRun h
        cases done
        exact mid.rightFirst rhs lhs (.inr rfl)
      · obtain ⟨_,_,lhs,rest⟩ := bindRun h
        exact mid.sibling lhs rest


theorem Region.kept (reg : Region c b z (.mk (.binary op l r) sp) full)
    (good : Index.Good (Index.extent b) want)
    (lhs : (Check.exprAt d l (want.map (Check.operandTy op))).run b = .ok (v,a))
    (rhs : (Check.exprAt d r (some (Check.operandTy op v.ty))).run a = .ok (w,z)) :
    ValueRecording c l ∧ ValueRecording c r := by
  have left := Index.Good.optionMap (f := Check.operandTy op) good
    (fun _ h => Index.Good.operand h)
  have result : Index.Good (Index.extent a) v.ty :=
    ((Index.step d).exprAt _ _ left (Index.Extent.refl _) reg.valid lhs).2.2
  have right := Index.Good.some (Index.Good.operand (op := op) result)
  obtain ⟨one,two⟩ := reg.split .binary (interval lhs left) (interval rhs right)
  exact ⟨one.checked lhs left,two.checked rhs right⟩

private theorem ifRun {p : Prop} [Decidable p] {f g : Check.M V}
    (run : (if p then f else g).run b = .ok (v,z)) :
    (p ∧ f.run b = .ok (v,z)) ∨ (¬ p ∧ g.run b = .ok (v,z)) := by
  split at run
  · exact .inl ⟨by assumption,run⟩
  · exact .inr ⟨by assumption,run⟩

theorem Region.defaultPair (reg : Region c b z (.mk (.binary op l r) sp) full)
    (good : Index.Good (Index.extent b) want)
    (run : (Check.defaultBinaryAt d op l r want sp).run b = .ok (v,z)) :
    ValueRecording c l ∧ ValueRecording c r := by
  cases d with
  | zero => rw [Check.defaultBinaryAt] at run; contradiction
  | succ i =>
    rw [Check.defaultBinaryAt.eq_def] at run
    dsimp only at run
    rcases ifRun run with ⟨_,run⟩ | ⟨_,run⟩
    · obtain ⟨_,_,lhs,rest⟩ := bindRun run
      obtain ⟨_,_,rhs,rest⟩ := bindRun rest
      obtain ⟨_,_,done,post⟩ := bindRun rest
      cases done
      have mid := reg.before post ((Pass.step i).binaryValuesAt _ _ _ _)
        (fun _ => (Slots.step i).binaryValuesAt _ _ _ _)
      exact mid.kept good lhs rhs
    · obtain ⟨_,_,check,post⟩ := bindRun run
      have mid := reg.before post ((Pass.step i).binaryValuesAt _ _ _ _)
        (fun _ => (Slots.step i).binaryValuesAt _ _ _ _)
      exact mid.pair check

/-- The non-membership, non-logical operators that do not take the
flattened branch of binaryAt at this node. -/
def Direct (op : BinaryOp) (l : Expr) : Prop :=
  match op with
  | .and | .or | .implies | .in_ => False
  | .add | .mul | .div | .rem | .sub | .union | .intersect | .concat =>
    (match l.k with | .binary op2 _ _ => op2 == op | _ => false) = false
  | _ => True

theorem Direct.defaultRun (direct : Direct op l)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) want).run b = .ok (v,z)) :
    ∃ i, (Check.defaultBinaryAt i op l r want sp).run b = .ok (v,z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  cases d with
  | zero => rw [Check.binaryAt] at run; contradiction
  | succ i =>
    refine ⟨i,?_⟩
    rw [Check.binaryAt.eq_def] at run
    cases op <;> first | contradiction | exact run | skip
    all_goals
      simp only [Direct] at direct
      rcases ifRun run with ⟨yes,_⟩ | ⟨_,no⟩
      · exact False.elim ((Bool.eq_false_iff.mp direct) yes)
      · exact no

theorem Region.direct (reg : Region c b z (.mk (.binary op l r) sp) false)
    (good : Index.Good (Index.extent b) want) (direct : Direct op l)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) want).run b = .ok (v,z)) :
    ValueRecording c l ∧ ValueRecording c r := by
  obtain ⟨_,pair⟩ := direct.defaultRun run
  exact reg.defaultPair good pair

theorem Direct.other (h : Direct op l) : op ≠ .in_ := by
  intro eq
  subst op
  exact h

end Operand

theorem ValueRecording.binary {op l r sp} {c : ScanCx}
    (ok : ValueRecording c (.mk (.binary op l r) sp)) (direct : Operand.Direct op l) :
    ValueRecording c l ∧ ValueRecording c r := by
  obtain ⟨_,_,_,_,_,run,good,region⟩ := Operand.Region.body ok
  exact region.direct good direct run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
