import Pipeline.Surface.Tr.Whole.Records.BodyNameSlice

/-! F0019, #440. Locate the resolution occurrence under index, range
and flattened binary operands. A flattened prefix consumes source
occurrences but need not have its own expression recording. -/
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

variable {op : BinaryOp} {flat : Prop} {i j n k : Nat} {leaf : Child} {err : BodyLimits.Problem}

theorem NamePiece.full (part : NameSlice b z e a u x)
    (run : (Check.exprAt d x w).run a = .ok (v,u)) (good : Index.Good (Index.extent a) w) :
    NamePiece b z e x := by
  obtain ⟨_,value⟩ := ValueRun.full run
  exact ⟨_,_,_,_,part,good,value⟩

theorem NamePiece.under (sub : NamePiece a u x y) (part : NameSlice b z e a u x) :
    NamePiece b z e y := by
  obtain ⟨_,_,_,_,inside,good,run⟩ := sub
  exact ⟨_,_,_,_,part.trans inside,good,run⟩

theorem NamePiece.pair {v' w'} (pair : Pair l r e) (valid : Index.State (Index.extent b) b)
    (first : (Check.exprAt d l w).run b = .ok (v,a))
    (last : (Check.exprAt d r w').run a = .ok (v',z))
    (good : Index.Good (Index.extent b) w) (want : Index.Good (Index.extent a) w') :
    NamePiece b z e l ∧ NamePiece b z e r := by
  obtain ⟨left,right⟩ := NameSlice.pair pair valid (.full first good) (.full last want)
  exact ⟨.full left first good,.full right last want⟩

theorem ChildVisit.index :
    ChildVisit (.mk (.index l r) s) l ∧ ChildVisit (.mk (.index l r) s) r := by
  have both : ∀ {d b v w z}, Index.State (Index.extent b) b →
      (Check.exprBodyAt (d+1) (.mk (.index l r) s) w).run b = .ok (v,z) →
      NamePiece b z (.mk (.index l r) s) l ∧ NamePiece b z (.mk (.index l r) s) r := by
    intro d b v w z valid body
    obtain ⟨_,_,_,_,base,dom,key⟩ := BodyExpr.indexRun body
    exact NamePiece.pair .index valid base key Index.Good.none (Operand.indexExpected valid base dom)
  exact ⟨fun valid _ body => (both valid body).1,fun valid _ body => (both valid body).2⟩

theorem ChildVisit.range {closed} :
    ChildVisit (.mk (.range l r closed) s) l ∧ ChildVisit (.mk (.range l r closed) s) r := by
  have both : ∀ {d b v w z}, Index.State (Index.extent b) b →
      (Check.exprBodyAt (d+1) (.mk (.range l r closed) s) w).run b = .ok (v,z) →
      NamePiece b z (.mk (.range l r closed) s) l ∧ NamePiece b z (.mk (.range l r closed) s) r := by
    intro d b v w z valid body
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    obtain ⟨_,_,first,rest⟩ := bindRun body
    obtain ⟨_,_,last,done⟩ := bindRun rest
    cases done
    exact NamePiece.pair .range valid first last
      (Index.Good.some (Index.Nominal.scalar (by trivial)))
      (Index.Good.some (Index.Nominal.scalar (by trivial)))
  exact ⟨fun valid _ body => (both valid body).1,fun valid _ body => (both valid body).2⟩

theorem Sibling.visits (tree : Operand.Visits op d k b e z) : Sibling b z e := by
  induction tree with
  | leaf run good => exact .full run good
  | branch _ right good first => exact .chain .binary first (.full right good)

/-- Reuse the replay position. This also covers a second visit in
which a different child type was inferred. -/
theorem NamePiece.spine (tree : Spine flat op d k b e z)
    (valid : Index.State (Index.extent b) b) (branch : k ≠ d)
    (eq : e = .mk (.binary op l r) s) (pos : Position flat op l r x) : NamePiece b z e x := by
  induction tree generalizing l r s with
  | atom => contradiction
  | @step k left right sp b a z w v join prev run good ih =>
    cases eq
    obtain ⟨lo,hi⟩ := NameSlice.pair (.binary (op := op) (sp := sp)) valid
      (.visits prev.visits) (.full run good)
    cases pos with
    | last => exact .full hi run good
    | first atomic =>
      by_cases single : k = d
      · subst k
        cases prev with
        | atom _ check want => exact .full lo check want
      obtain ⟨_,_,_,hit⟩ := prev.top single
      exact (atomic (join single) _ _ _ hit).elim
    | prior same inside =>
      have nested : k ≠ d := by
        cases prev with
        | atom stop => exact False.elim (stop same _ _ _ rfl)
        | step => omega
      exact (ih valid nested rfl inside).under lo

theorem ChildVisit.logical (kind : BodyExpr.Logical op) (pos : Position (op ≠ .implies) op l r x) :
    ChildVisit (.mk (.binary op l r) s) x := by
  intro d b v w z valid _ body
  obtain ⟨_,_,_,tree⟩ := BodyExpr.logicRun kind body
  exact .spine (.logical tree) valid (by omega) rfl pos

theorem ChildVisit.arithmetic (kind : BodyExpr.Arithmetic op) (same : BodyExpr.sameLeft op l = true)
    (pos : Position True op l r x) : ChildVisit (.mk (.binary op l r) s) x := by
  intro d b v w z valid _ body
  obtain ⟨_,_,either⟩ := BodyExpr.arithmeticRun kind body
  rcases either with ⟨no,_⟩ | ⟨_,_,_,tree⟩
  · exact (no same).elim
  exact .spine (.arithmetic tree) valid (by omega) rfl pos

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
