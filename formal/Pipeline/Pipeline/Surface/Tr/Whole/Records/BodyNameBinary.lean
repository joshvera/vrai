import Pipeline.Surface.Tr.Whole.Records.BodyNameOperand

/-! F0019, #440. Reuse the replay pair order to protect names when
context is inferred from the right or an operand stops at exprInnerAt. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open StatementSlot
open Operand (Single Pair)
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z h t : St} {e x y l r : Expr} {sp s : Span} {kind : ExprKind}
  {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

variable {op : BinaryOp} {v' : V}

/-- Calls to needsContext, pairCheckedV and binaryValuesAt are safe
for both roles. Other frames may write resolutions. -/
structure Quiet (b z : St) : Prop where
  frame : Arguments.Frame b z
  names : ∀ {k : FocusAt true}, State k b → State k z

theorem quiet {α} [Support α] {p : Check.M α} {out}
    (progress : Pass.Safe p) (safe : ∀ {names} {k : FocusAt names}, Slots.Safe k p)
    (run : p.run b = .ok (out,z)) : Quiet b z :=
  ⟨Arguments.frame progress (fun {_} => safe) run,fun start => (safe start run).1⟩

theorem Quiet.trans (first : Quiet b a) (last : Quiet a z) : Quiet b z :=
  ⟨first.frame.trans last.frame,fun h => last.names (first.names h)⟩

theorem NameSlice.before (part : NameSlice b h e a u x) (post : Quiet h z) :
    NameSlice b z e a u x := by
  refine ⟨part.types.before post.frame,?_⟩
  intro pos site
  have outer := part.names site
  exact ⟨outer.cost,fun eq room start => post.names (outer.keep eq room start)⟩

theorem NamePiece.before (piece : NamePiece b h e x) (post : Quiet h z) :
    NamePiece b z e x := by
  obtain ⟨_,_,_,_,part,good,run⟩ := piece
  exact ⟨_,_,_,_,part.before post,good,run⟩

theorem NamePiece.after (piece : NamePiece h z e x) (pre : Quiet b h) :
    NamePiece b z e x := by
  obtain ⟨_,_,_,_,part,good,run⟩ := piece
  refine ⟨_,_,_,_,⟨part.types.after pre.frame,?_⟩,good,run⟩
  intro pos site
  have outer := part.names site
  exact ⟨outer.cost,fun eq room start => outer.keep eq room (pre.names start)⟩

theorem NamePiece.inner (part : NameSlice b z e a u x)
    (run : (Check.exprInnerAt d x w).run a = .ok (v,u)) (good : Index.Good (Index.extent a) w) :
    NamePiece b z e x := by
  cases d with
  | zero => rw [Check.exprInnerAt] at run; contradiction
  | succ => exact ⟨_,_,_,_,part,good,v,.inr run⟩

def Both (b z : St) (op : BinaryOp) (l r : Expr) (s : Span) :=
  NamePiece b z (.mk (.binary op l r) s) l ∧ NamePiece b z (.mk (.binary op l r) s) r

theorem Both.before (both : Both b h op l r s) (post : Quiet h z) : Both b z op l r s :=
  ⟨both.1.before post,both.2.before post⟩

theorem Both.pair (trace : Pieces.Order l r b z) (valid : Index.State (Index.extent b) b) :
    Both b z op l r s := by
  induction trace with
  | context probe _ ih =>
    have pre := quiet (Pass.Safe.needsContext _) (fun {_ _} => Slots.Safe.needsContext _) probe
    have mid := ih ((Index.Safe.needsContext _ (Index.Extent.refl _) valid probe).2.1)
    exact ⟨mid.1.after pre,mid.2.after pre⟩
  | checked _ post ih =>
    exact (ih valid).before (quiet (Pass.Safe.pairCheckedV _ _ _)
      (fun {_ _} => Slots.Safe.pairCheckedV _ _ _) post)
  | @reversed d b a z v p w rhs lhs dest =>
    have good : Index.Good (Index.extent a) w := by
      rcases dest with rfl | rfl
      · exact Index.Good.none
      exact Index.Good.some (((Index.step d).exprAt _ _ Index.Good.none
        (Index.Extent.refl _) valid rhs).2.2 : Index.Good (Index.extent a) v.ty)
    obtain ⟨one,two⟩ := NameSlice.reverse (.binary (op := op) (sp := s)) valid
      (.full rhs Index.Good.none) (.full lhs good)
    exact ⟨.full one lhs good,.full two rhs Index.Good.none⟩
  | @sibling d b a z v out lhs rhs =>
    have ty : Index.Good (Index.extent a) v.ty :=
      ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid lhs).2.2
    have dest := Index.Good.some (Index.Good.siblingTy ty)
    cases d with
    | zero => rw [Check.pairRhsAt] at rhs; contradiction
    | succ i =>
      rw [Check.pairRhsAt.eq_def] at rhs
      obtain ⟨_,_,inner,post⟩ := bindRun rhs
      refine Both.before ?_ (quiet (Pass.Safe.pairCheckedV _ _ _)
        (fun {_ _} => Slots.Safe.pairCheckedV _ _ _) post)
      obtain ⟨one,two⟩ := NameSlice.pair (.binary (op := op) (sp := s)) valid
        (.full lhs Index.Good.none) (.inner inner dest)
      exact ⟨.full one lhs Index.Good.none,.inner two inner dest⟩

theorem Both.ordinary (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (run : (Check.defaultBinaryAt d op l r w s).run b = .ok (v,z)) : Both b z op l r s := by
  cases d with
  | zero => rw [Check.defaultBinaryAt] at run; contradiction
  | succ i =>
    rw [Check.defaultBinaryAt.eq_def] at run
    dsimp only at run
    rcases Pieces.branch run with run | run
    · obtain ⟨base,mid,lhs,rest⟩ := bindRun run
      obtain ⟨_,_,rhs,rest⟩ := bindRun rest
      obtain ⟨_,_,done,post⟩ := bindRun rest
      cases done
      have left := Index.Good.optionMap (f := Check.operandTy op) good (fun _ h => Index.Good.operand h)
      have ty : Index.Good (Index.extent mid) base.ty :=
        ((Index.step i).exprAt _ _ left (Index.Extent.refl _) valid lhs).2.2
      have right := Index.Good.some (Index.Good.operand (op := op) ty)
      refine Both.before ?_ (quiet ((Pass.step i).binaryValuesAt _ _ _ _)
        (fun {_ _} => (Slots.step i).binaryValuesAt _ _ _ _) post)
      exact NamePiece.pair .binary valid lhs rhs left right
    · obtain ⟨_,_,check,post⟩ := bindRun run
      exact (Both.pair (Pieces.orderOf check) valid).before
        (quiet ((Pass.step i).binaryValuesAt _ _ _ _)
          (fun {_ _} => (Slots.step i).binaryValuesAt _ _ _ _) post)

theorem Both.peel {pos : Span} (valid : Index.State (Index.extent b) b)
    (good : Index.Good (Index.extent b) w)
    (run : (Check.typedChainAt (d+1) op (.mk (.binary op x y) pos) r w s).run b = .ok (v,z)) :
    let left := Expr.mk (.binary op x y) pos
    let whole := Expr.mk (.binary op left r) s
    NamePiece b z whole r ∧ ∃ a acc, (Check.typedChainAt (d+1) op x y w pos).run b = .ok (acc,a) ∧
      NameSlice b z whole b a left := by
  obtain ⟨a,acc,_,_,lhs,rhs,post⟩ := Operand.Chain.peel run
  have finish := quiet ((Pass.step d).binaryValuesAt _ _ _ _)
    (fun {_ _} => (Slots.step d).binaryValuesAt _ _ _ _) post
  have idx := (Index.step (d+1)).typedChainAt op x y w pos good
  have ty : Index.Good (Index.extent a) acc.ty := (idx (Index.Extent.refl _) valid lhs).2.2
  have safe : ∀ {names} {k : FocusAt names}, Good k (.mk (.binary op x y) pos : Expr) →
      State k b → State k a := by
    intro names k good h
    have kids : Good k x ∧ Good k y := good.decompose.2
    exact ((Slots.step (d+1)).typedChainAt _ _ _ _ _ kids.1 kids.2 h lhs).1
  have first : Sibling b a (.mk (.binary op x y) pos) :=
    ⟨⟨((Pass.step (d+1)).typedChainAt _ _ _ _ _).progress lhs,
      fun h => (idx (Index.Extent.refl _) h lhs).2.1,safe⟩,safe⟩
  unfold Operand.Chain.operand at rhs
  split at rhs
  · obtain ⟨_,_,check,done⟩ := bindRun rhs
    cases done
    have dest := Index.Good.some (Index.Good.operand (op := op) ty)
    obtain ⟨left,right⟩ := NameSlice.pair (.binary (op := op) (sp := s)) valid first (.full check dest)
    exact ⟨(NamePiece.full right check dest).before finish,_,_,lhs,left.before finish⟩
  cases d with
  | zero => rw [Check.pairRhsAt] at rhs; contradiction
  | succ i =>
    rw [Check.pairRhsAt.eq_def] at rhs
    obtain ⟨_,_,inner,after⟩ := bindRun rhs
    have tail := (quiet (Pass.Safe.pairCheckedV _ _ _)
      (fun {_ _} => Slots.Safe.pairCheckedV _ _ _) after).trans finish
    have dest := Index.Good.some (Index.Good.siblingTy ty)
    obtain ⟨left,right⟩ := NameSlice.pair (.binary (op := op) (sp := s)) valid first (.inner inner dest)
    exact ⟨(NamePiece.inner right inner dest).before tail,_,_,lhs,left.before tail⟩

theorem NamePiece.typed (pos : Position True op l r e) (kind : Operand.Chain.Typed op)
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (run : (Check.typedChainAt (d+1) op l r w s).run b = .ok (v,z)) :
    NamePiece b z (.mk (.binary op l r) s) e := by
  induction pos generalizing s v z with
  | first atomic =>
    rw [Operand.Chain.first kind (atomic trivial)] at run
    exact (Both.ordinary valid good run).1
  | @last l r =>
    by_cases nested : ∃ x y t, l = .mk (.binary op x y) t
    · obtain ⟨_,_,_,rfl⟩ := nested
      exact (Both.peel valid good run).1
    rw [Operand.Chain.first kind (fun x y t eq => nested ⟨x,y,t,eq⟩)] at run
    exact (Both.ordinary valid good run).2
  | prior _ _ ih =>
    obtain ⟨_,_,_,pre,part⟩ := Both.peel valid good run
    exact (ih pre).under part

theorem ChildVisit.direct (ordinary : Operand.Direct op l) :
    ChildVisit (.mk (.binary op l r) s) l ∧ ChildVisit (.mk (.binary op l r) s) r := by
  constructor <;> intro d b v w z valid good body <;> obtain ⟨_,run⟩ := ordinary.defaultRun body
  · exact (Both.ordinary valid good run).1
  · exact (Both.ordinary valid good run).2

theorem ChildVisit.typed (kind : Operand.Chain.Typed op) (pos : Position True op l r e) :
    ChildVisit (.mk (.binary op l r) s) e := by
  intro _ _ _ _ _ valid good body
  obtain ⟨_,run⟩ := Operand.Chain.checked kind body
  exact .typed pos kind valid good run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
