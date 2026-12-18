import Pipeline.Surface.Tr.Whole.Records.BodyReplaySlice

/-! F0019, #440. Recover both binary operands at their actual checker
positions, including a right-first inference or an intrinsic sibling. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open Operand

variable {b a u z h : St} {l r e x y : Expr} {op : BinaryOp} {s : Span}
  {w : Option Check.Ty} {d : Nat} {v p : V} {c : ScanCx}

def Piece (b z : St) (e x : Expr) : Prop :=
  ∃ a u d w, Slice b z e a u x ∧ Index.Good (Index.extent a) w ∧ ValueRun d a x w u

namespace Piece

theorem full (part : Slice b z e a u x)
    (run : (Check.exprAt d x w).run a = .ok (v,u)) (good : Index.Good (Index.extent a) w) :
    Piece b z e x := by
  obtain ⟨_,value⟩ := ValueRun.full run
  exact ⟨_,_,_,_,part,good,value⟩

theorem inner (part : Slice b z e a u x)
    (run : (Check.exprInnerAt d x w).run a = .ok (v,u)) (good : Index.Good (Index.extent a) w) :
    Piece b z e x := by
  cases d with
  | zero => rw [Check.exprInnerAt] at run; contradiction
  | succ => exact ⟨_,_,_,_,part,good,v,.inr run⟩

theorem under (sub : Piece a u x y) (part : Slice b z e a u x) : Piece b z e y := by
  obtain ⟨_,_,_,_,inside,good,run⟩ := sub
  exact ⟨_,_,_,_,part.trans inside,good,run⟩

theorem before (sub : Piece b u e x) (post : Arguments.Frame u z) : Piece b z e x := by
  obtain ⟨_,_,_,_,part,good,run⟩ := sub
  exact ⟨_,_,_,_,part.before post,good,run⟩

theorem after (sub : Piece a z e x) (pre : Arguments.Frame b a) : Piece b z e x := by
  obtain ⟨_,_,_,_,part,good,run⟩ := sub
  exact ⟨_,_,_,_,part.after pre,good,run⟩

end Piece

def Pieces (b z : St) (op : BinaryOp) (l r : Expr) (s : Span) : Prop :=
  Piece b z (.mk (.binary op l r) s) l ∧ Piece b z (.mk (.binary op l r) s) r

namespace Pieces

theorem before (both : Pieces b u op l r s) (post : Arguments.Frame u z) :
    Pieces b z op l r s := ⟨both.1.before post,both.2.before post⟩

theorem context {test} (valid : Index.State (Index.extent b) b)
    (run : (Check.needsContext x).run b = .ok (test,a)) :
    Index.State (Index.extent a) a ∧ (Pieces a z op l r s → Pieces b z op l r s) := by
  have frame := Arguments.frame (Pass.Safe.needsContext x) (fun {_} => Slots.Safe.needsContext x) run
  exact ⟨((Index.Safe.needsContext x) (Index.Extent.refl _) valid run).2.1,
    fun pair => ⟨pair.1.after frame,pair.2.after frame⟩⟩

theorem reversed (valid : Index.State (Index.extent b) b)
    (rhs : (Check.exprAt d r none).run b = .ok (v,a))
    (lhs : (Check.exprAt d l w).run a = .ok (p,z)) (dest : w = none ∨ w = some v.ty) :
    Pieces b z op l r s := by
  have good : Index.Good (Index.extent a) w := by
    rcases dest with rfl | rfl
    · exact Index.Good.none
    exact Index.Good.some (((Index.step d).exprAt _ _ Index.Good.none
      (Index.Extent.refl _) valid rhs).2.2 : Index.Good (Index.extent a) v.ty)
  obtain ⟨one,two⟩ := Slice.reverse (.binary (op := op) (sp := s)) valid
    (interval rhs Index.Good.none) (interval lhs good)
  exact ⟨.full one lhs good,.full two rhs Index.Good.none⟩

theorem sibling {out} (valid : Index.State (Index.extent b) b)
    (lhs : (Check.exprAt d l none).run b = .ok (v,a))
    (run : (Check.pairRhsAt d v r).run a = .ok (out,z)) : Pieces b z op l r s := by
  have ty : Index.Good (Index.extent a) v.ty :=
    ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid lhs).2.2
  have dest := Index.Good.some (Index.Good.siblingTy ty)
  cases d with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ i =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨_,_,inner,post⟩ := bindRun run
    refine before ?_ (Arguments.frame (Pass.Safe.pairCheckedV _ _ _) (fun {_} => Slots.Safe.pairCheckedV _ _ _) post)
    obtain ⟨one,two⟩ := Slice.sibling (.binary (op := op) (sp := s)) valid
      (interval lhs Index.Good.none) (intrinsicInterval inner dest)
    exact ⟨.full one lhs Index.Good.none,.inner two inner dest⟩

/-- Keep the actual pair traversal for both replayed type slots and
resolution slots. In the right-first case only one branch checks the
pair after the two full expression visits. -/
inductive Order (l r : Expr) : St → St → Prop where
  | context {b a z : St} {x : Expr} {test : Bool} (probe : (Check.needsContext x).run b = .ok (test,a))
      (rest : Order l r a z) : Order l r b z
  | reversed {d : Nat} {b a z : St} {v p : V} {w : Option Check.Ty}
      (rhs : (Check.exprAt d r none).run b = .ok (v,a))
      (lhs : (Check.exprAt d l w).run a = .ok (p,z))
      (dest : w = none ∨ w = some v.ty) : Order l r b z
  | checked {b a z : St} {v p : V} {sp : Span} {out : V × V} (inputs : Order l r b a)
      (post : (Check.pairCheckedV v p sp).run a = .ok (out,z)) : Order l r b z
  | sibling {d : Nat} {b a z : St} {v : V} {out : V × V} (lhs : (Check.exprAt d l none).run b = .ok (v,a))
      (rhs : (Check.pairRhsAt d v r).run a = .ok (out,z)) : Order l r b z

theorem orderOf {out} (run : (Check.pairAt d l r).run b = .ok (out,z)) : Order l r b z := by
  cases d with
  | zero => rw [Check.pairAt] at run; contradiction
  | succ i =>
    rw [Check.pairAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,first,h⟩ := bindRun run
    apply Order.context first
    split at h
    · obtain ⟨_,_,rhs,h⟩ := bindRun h
      split at h
      · obtain ⟨_,_,lhs,done⟩ := bindRun h
        cases done
        exact .reversed rhs lhs (.inr rfl)
      · obtain ⟨_,_,lhs,post⟩ := bindRun h
        exact .checked (.reversed rhs lhs (.inl rfl)) post
    · obtain ⟨_,_,x,h⟩ := bindRun h
      obtain ⟨_,_,y,h⟩ := bindRun h
      apply Order.context x
      apply Order.context y
      split at h
      · obtain ⟨_,_,rhs,h⟩ := bindRun h
        obtain ⟨_,_,lhs,done⟩ := bindRun h
        cases done
        exact .reversed rhs lhs (.inr rfl)
      · obtain ⟨_,_,lhs,rest⟩ := bindRun h
        exact .sibling lhs rest

theorem pair {out} (valid : Index.State (Index.extent b) b)
    (run : (Check.pairAt d l r).run b = .ok (out,z)) : Pieces b z op l r s := by
  have trace := orderOf run
  clear run
  induction trace with
  | context probe _ ih =>
    obtain ⟨mid,back⟩ := context (op := op) (s := s) (l := l) (r := r) valid probe
    exact back (ih mid)
  | reversed rhs lhs dest => exact reversed valid rhs lhs dest
  | checked _ post ih =>
    exact before (ih valid)
      (Arguments.frame (Pass.Safe.pairCheckedV _ _ _) (fun {_} => Slots.Safe.pairCheckedV _ _ _) post)
  | sibling lhs rhs => exact sibling valid lhs rhs

theorem branch {p : Prop} [Decidable p] {f g : Check.M V}
    (run : (if p then f else g).run b = .ok (v,z)) :
    f.run b = .ok (v,z) ∨ g.run b = .ok (v,z) := by split at run <;> simp [run]

theorem ordinary (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (run : (Check.defaultBinaryAt d op l r w s).run b = .ok (v,z)) : Pieces b z op l r s := by
  cases d with
  | zero => rw [Check.defaultBinaryAt] at run; contradiction
  | succ i =>
    rw [Check.defaultBinaryAt.eq_def] at run
    dsimp only at run
    rcases branch run with run | run
    · obtain ⟨base,mid,lhs,rest⟩ := bindRun run
      obtain ⟨_,_,rhs,rest⟩ := bindRun rest
      obtain ⟨_,_,done,post⟩ := bindRun rest
      cases done
      have left := Index.Good.optionMap (f := Check.operandTy op) good (fun _ h => Index.Good.operand h)
      have ty : Index.Good (Index.extent mid) base.ty :=
        ((Index.step i).exprAt _ _ left (Index.Extent.refl _) valid lhs).2.2
      have right := Index.Good.some (Index.Good.operand (op := op) ty)
      refine before ?_ (Arguments.frame ((Pass.step i).binaryValuesAt _ _ _ _)
        (fun {_} => (Slots.step i).binaryValuesAt _ _ _ _) post)
      obtain ⟨one,two⟩ := Slice.sibling (.binary (op := op) (sp := s)) valid
        (interval lhs left) (interval rhs right)
      exact ⟨.full one lhs left,.full two rhs right⟩
    · obtain ⟨_,_,check,post⟩ := bindRun run
      exact before (pair valid check) (Arguments.frame ((Pass.step i).binaryValuesAt _ _ _ _)
        (fun {_} => (Slots.step i).binaryValuesAt _ _ _ _) post)

end Pieces
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
