import Pipeline.Surface.Tr.Whole.Records.BodyBinarySlots

/-! F0019, #440. Split typed chains at their last operand. The
prefix computes an accumulator without writing a type at its root. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)

namespace Operand.Chain

variable {op : BinaryOp} {b a z : St} {d : Nat} {l r x y : Expr}
  {s t : Span} {want : Option Check.Ty} {v w p : V} {c : ScanCx}

private def operand (d : Nat) (op : BinaryOp) (want : Option Check.Ty) (p : V) (r : Expr) :
    Check.M (V × V) := do
  if (want.map Check.isSetOrSeq).getD false then
    let y ← Check.exprAt d r (some (Check.operandTy op p.ty))
    pure (p,y)
  else Check.pairRhsAt d p r

private def more (d : Nat) (op : BinaryOp) (want : Option Check.Ty)
    (p : V) (xs : List (Expr × Span)) : Check.M V := do
  let mut acc := p
  for (r,s) in xs do
    let (l,v) ← operand d op want acc r
    acc ← Check.binaryValuesAt d op l v s
  return acc

private theorem pop {xs : List (Expr × Span)}
    (h : (more d op want p (xs ++ [(r,s)])).run b = .ok (v,z)) :
    ∃ a acc u pair, (more d op want p xs).run b = .ok (acc,a) ∧
      (operand d op want acc r).run a = .ok (pair,u) ∧
      (Check.binaryValuesAt d op pair.1 pair.2 s).run u = .ok (v,z) := by
  induction xs generalizing b p with
  | nil =>
    simp only [more,List.nil_append,List.forIn_cons,List.forIn_nil,bind_assoc,pure_bind] at h
    obtain ⟨⟨l,v⟩,_,first,h⟩ := bindRun h
    obtain ⟨_,_,last,done⟩ := bindRun h
    cases done
    exact ⟨b,p,_,_,by simp [more]; rfl,first,last⟩
  | cons head xs ih =>
    obtain ⟨x,t⟩ := head
    simp only [more,List.cons_append,List.forIn_cons,bind_assoc,pure_bind] at h
    obtain ⟨⟨l,v⟩,_,first,h⟩ := bindRun h
    obtain ⟨_,_,next,h⟩ := bindRun h
    obtain ⟨_,_,_,_,prior,last,finish⟩ := ih h
    refine ⟨_,_,_,_,?_,last,finish⟩
    simp only [more,List.forIn_cons,bind_assoc,pure_bind]
    rw [StateT.run_bind,first,okBind]
    dsimp only
    rw [StateT.run_bind,next,okBind]
    exact prior

private theorem extend (x : Expr) (tail : List (Expr × Span)) (op : BinaryOp)
    (last : Expr × Span) :
    Check.chain.go op x (tail ++ [last]) =
      ((Check.chain.go op x tail).1, (Check.chain.go op x tail).2 ++ [last]) := by
  induction x,tail using Check.chain.go.induct op with
  | case1 tail op' l r sp same ih =>
    rw [Check.chain.go.eq_def,Check.chain.go.eq_def (cur := .mk (.binary op' l r) sp)]
    simp only [same,↓reduceIte]
    exact ih
  | case2 tail op' l r sp other =>
    rw [Check.chain.go.eq_def,Check.chain.go.eq_def (cur := .mk (.binary op' l r) sp)]
    simp [other]
  | case3 x tail other =>
    rw [Check.chain.go.eq_def,Check.chain.go.eq_def (cur := x)]
    split <;> first | rfl | exact False.elim (other _ _ _ _ rfl)

private def start (d : Nat) (op : BinaryOp) (want : Option Check.Ty) (x y : Expr) :
    Check.M (V × V) := do
  if (want.map Check.isSetOrSeq).getD false then
    let p ← Check.exprAt d x (want.map (Check.operandTy op))
    let q ← Check.exprAt d y (some (Check.operandTy op p.ty))
    pure (p,q)
  else Check.pairAt d x y

private def fold (d : Nat) (op : BinaryOp) (want : Option Check.Ty)
    (ls : Expr × List (Expr × Span)) : Check.M V := do
  let (p,q) ← start d op want ls.1 ls.2.head!.1
  let acc ← Check.binaryValuesAt d op p q ls.2.head!.2
  more d op want acc ls.2.tail

private theorem normalize :
    Check.typedChainAt (d+1) op l r want s = fold d op want (Check.chain op l r s) := by
  rw [Check.typedChainAt.eq_def]
  cases h : (want.map Check.isSetOrSeq).getD false <;>
    simp only [fold,start,more,operand,h,Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind]

private theorem peel
    (run : (Check.typedChainAt (d+1) op (.mk (.binary op x y) t) r want s).run b = .ok (v,z)) :
    ∃ a acc u pair, (Check.typedChainAt (d+1) op x y want t).run b = .ok (acc,a) ∧
      (operand d op want acc r).run a = .ok (pair,u) ∧
      (Check.binaryValuesAt d op pair.1 pair.2 s).run u = .ok (v,z) := by
  have same : (op == op) = true := by cases op <;> rfl
  have append : Check.chain op (.mk (.binary op x y) t) r s =
      ((Check.chain op x y t).1, (Check.chain op x y t).2 ++ [(r,s)]) := by
    unfold Check.chain
    rw [Check.chain.go.eq_def]
    simp only [same,↓reduceIte]
    exact extend x [(y,t)] op (r,s)
  have nonempty : (Check.chain op x y t).2 ≠ [] := by
    unfold Check.chain
    rw [show [(y,t)] = [] ++ [(y,t)] from rfl,extend]
    simp
  rw [normalize,append] at run
  rw [normalize]
  generalize eq : Check.chain op x y t = ls at nonempty run ⊢
  rcases ls with ⟨cur,_|⟨⟨h,sp⟩,tail⟩⟩
  · exact False.elim (nonempty rfl)
  dsimp only [fold,List.cons_append,List.tail_cons,List.head!] at run ⊢
  obtain ⟨⟨p,q⟩,a,first,rest⟩ := bindRun run
  obtain ⟨w,u,next,rest⟩ := bindRun rest
  obtain ⟨_,_,_,_,pre,last,finish⟩ :=
    pop (p := w) (op := op) (d := d) (want := want) (xs := tail) (r := r) (s := s) (b := u) rest
  refine ⟨_,_,_,_,?_,last,finish⟩
  rw [StateT.run_bind,first,okBind]
  dsimp only
  rw [StateT.run_bind,next,okBind]
  exact pre

private theorem earlier {full}
    (reg : Region c b z (.mk (.binary op (.mk (.binary op x y) t) r) s) full)
    (good : Index.Good (Index.extent b) want)
    (run : (Check.typedChainAt (d+1) op (.mk (.binary op x y) t) r want s).run b = .ok (v,z)) :
    ValueRecording c r ∧ ∃ a acc,
      (Check.typedChainAt (d+1) op x y want t).run b = .ok (acc,a) ∧
      Region c b a (.mk (.binary op x y) t) true := by
  obtain ⟨a,acc,u,pair,lhs,rhs,post⟩ := peel run
  have mid := reg.before post ((Pass.step d).binaryValuesAt _ _ _ _)
    (fun _ => (Slots.step d).binaryValuesAt _ _ _ _)
  have idx := (Index.step (d+1)).typedChainAt op x y want t good
  have ty : Index.Good (Index.extent a) acc.ty := (idx (Index.Extent.refl _) reg.valid lhs).2.2
  have first : Interval b a (.mk (.binary op x y) t) := by
    refine ⟨((Pass.step (d+1)).typedChainAt _ _ _ _ _).progress lhs,
      fun h => (idx (Index.Extent.refl _) h lhs).2.1,?_⟩
    intro k safe state
    have kids : Good k x ∧ Good k y := safe.decompose.2
    exact ((Slots.step (d+1)).typedChainAt _ _ _ _ _ kids.1 kids.2 state lhs).1
  unfold operand at rhs
  split at rhs
  · obtain ⟨_,_,check,done⟩ := bindRun rhs
    cases done
    have dest := Index.Good.some (Index.Good.operand (op := op) ty)
    obtain ⟨left,right⟩ := mid.split .binary first (interval check dest)
    exact ⟨right.checked check dest,_,_,lhs,left⟩
  · cases d with
    | zero => rw [Check.pairRhsAt] at rhs; contradiction
    | succ i =>
      rw [Check.pairRhsAt.eq_def] at rhs
      obtain ⟨_,_,inner,after⟩ := bindRun rhs
      have pre := mid.before after (Pass.Safe.pairCheckedV _ _ _) (fun _ => Slots.Safe.pairCheckedV _ _ _)
      have dest := Index.Good.some (Index.Good.siblingTy ty)
      obtain ⟨left,right⟩ := pre.split .binary first (intrinsicInterval inner dest)
      exact ⟨(right.intrinsic inner dest).1,_,_,lhs,left⟩

inductive Typed : BinaryOp → Prop where
  | sub : Typed .sub
  | union : Typed .union
  | intersect : Typed .intersect
  | concat : Typed .concat

private theorem first (kind : Typed op) (single : ∀ x y t, l ≠ .mk (.binary op x y) t) :
    Check.typedChainAt (d+1) op l r want s = Check.defaultBinaryAt (d+1) op l r want s := by
  have plain : Check.chain op l r s = (l,[(r,s)]) := by
    unfold Check.chain
    rw [Check.chain.go.eq_def]
    split
    · rename_i op' x y t
      split
      · rename_i same
        have hit : op' = op := by cases op' <;> cases op <;> first | rfl | contradiction
        subst op'
        exact False.elim (single x y t rfl)
      · rfl
    · rfl
  rw [normalize,plain,Check.defaultBinaryAt.eq_def]
  cases kind <;> cases h : (want.map Check.isSetOrSeq).getD false <;>
    simp only [fold,start,more,List.forIn_nil,List.head!,List.tail_cons,h,
      Bool.false_eq_true,Bool.true_and,↓reduceIte,bind_assoc,pure_bind,bind_pure]

private theorem checked (kind : Typed op)
    (body : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) want).run b = .ok (v,z)) :
    ∃ i, (Check.typedChainAt (i+1) op l r want s).run b = .ok (v,z) := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  cases d with
  | zero => rw [Check.binaryAt] at body; contradiction
  | succ d =>
    rw [Check.binaryAt.eq_def] at body
    have pick : (Check.typedChainAt d op l r want s).run b = .ok (v,z) ∨
        ((∀ x y t, l ≠ .mk (.binary op x y) t) ∧
          (Check.defaultBinaryAt d op l r want s).run b = .ok (v,z)) := by
      by_cases hit : ∃ x y t, l = .mk (.binary op x y) t
      · obtain ⟨_,_,_,rfl⟩ := hit
        cases kind <;> exact .inl body
      refine .inr ⟨fun x y t eq => hit ⟨x,y,t,eq⟩,?_⟩
      cases kind <;> dsimp only at body
      all_goals
        split at body
        · split at body
          · rename_i op' x y eq same
            obtain ⟨k,t⟩ := l
            change k = _ at eq
            subst k
            exfalso
            apply hit
            refine ⟨x,y,t,?_⟩
            cases op' <;> first | rfl | contradiction
          · exact body
        · exact body
    cases d with
    | zero =>
      rcases pick with h | ⟨_,h⟩
      · rw [Check.typedChainAt] at h; contradiction
      · rw [Check.defaultBinaryAt] at h; contradiction
    | succ i =>
      refine ⟨i,?_⟩
      rcases pick with h | ⟨single,h⟩
      · exact h
      · rw [first kind single]; exact h

/-- A flattened prefix has no independent recording. Follow the scanner
through that prefix until it reaches a checked operand. -/
theorem descend {full i n j leaf err} (kind : Typed op)
    (good : Index.Good (Index.extent b) want)
    (reg : Region c b z (.mk (.binary op l r) s) full)
    (run : (Check.typedChainAt (d+1) op l r want s).run b = .ok (v,z))
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ ValueRecording c y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  induction i using Nat.strongRecOn generalizing l r s full z v n with
  | ind i ih =>
    have ne : op ≠ .in_ := by cases kind <;> decide
    obtain ⟨k,rfl,steps⟩ := binaryStep ne path gap
    by_cases same : ∃ x y t, l = .mk (.binary op x y) t
    · obtain ⟨x,y,t,rfl⟩ := same
      obtain ⟨right,a,acc,pre,region⟩ := earlier reg good run
      rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
      · obtain ⟨_,_,_,lt,child,suffix⟩ := ih k (Nat.lt_succ_self _) region pre tail
        exact ⟨_,_,_,Nat.lt_succ_of_lt lt,child,suffix⟩
      · exact ⟨_,_,_,Nat.lt_succ_self _,right,tail⟩
    rw [first kind (fun x y t eq => same ⟨x,y,t,eq⟩)] at run
    obtain ⟨one,two⟩ := reg.defaultPair good run
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ⟨_,_,_,Nat.lt_succ_self _,one,tail⟩
    · exact ⟨_,_,_,Nat.lt_succ_self _,two,tail⟩

theorem throughChain {i n j leaf err} (kind : Typed op)
    (ok : ValueRecording c (.mk (.binary op l r) s))
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ ValueRecording c y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  obtain ⟨_,_,_,_,_,body,good,reg⟩ := Region.body ok
  obtain ⟨_,run⟩ := checked kind body
  exact descend kind good reg run path gap

end Operand.Chain

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
