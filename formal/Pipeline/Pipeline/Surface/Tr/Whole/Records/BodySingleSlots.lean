import Pipeline.Surface.Tr.Whole.Records.BodyLogicalSlots
import Pipeline.Surface.Tr.Whole.Records.BodyExprProjection

/-! F0019, #440. A projection and an ordinary unary operation
check one operand. A negated integer literal has no scanner edge. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx Problem)
local notation "walk" => BodyLimits.Occurrence.visit

namespace Operand
variable {b z : St} {x : Expr} {sp : Span} {c : ScanCx} {kind : ExprKind}
  {d i n j : Nat} {p : Problem} {leaf : Child}

inductive Single : ExprKind → Expr → Prop where
  | component {x i pos} : Single (.component x i pos) x
  | unary {op x} : Single (.unary op x) x

/-- One source walk covers the operand, regardless of how many
times the checker evaluates the enclosing expression. -/
theorem Single.enclose {y : Expr} (form : Single kind x)
    (cost : ∀ m, Cost y.sp (walk m (.expr x)) 1) :
    (∀ m, Cost y.sp (walk m (.expr (.mk kind sp))) 1) ∧
    (∀ m, Room y.sp (walk m (.expr (.mk kind sp))) 1 → Room y.sp (walk (m-1) (.expr x)) 1) ∧
    Proper (.mk kind sp) y := by
  have walks : ∀ m, walk (m+1) (.expr (.mk kind sp)) =
      (do BodyLimits.Occurrence.add .expression sp; walk m (.expr x)) := by
    intro m
    cases form <;> rw [BodyLimits.Occurrence.visit] <;> rfl
  refine ⟨?_,?_,?_⟩
  · intro m
    cases m with
    | zero => intro _ _ bad; contradiction
    | succ m => rw [walks]; exact Cost.seq growsAdd (cost m)
  · intro m room
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [walks] at room
      exact (room.split growsAdd (cost m)).2
  · intro m room eq
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [walks] at room
      obtain ⟨before,_,hit,apart⟩ := (room.split growsAdd (cost m)).1.none growsAdd
      cases hit
      change sp = y.sp at eq
      rw [eq] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart

theorem Single.region (form : Single kind x) (reg : Region c b z (.mk kind sp) false) :
    Region c b z x true := by
  refine ⟨reg.registry,reg.ready,reg.valid,reg.home,reg.tables,?_⟩
  intro y u site _
  obtain ⟨cost,child,proper⟩ := form.enclose (sp := sp) (y := y) site.cost
  refine reg.keep ⟨site.later,cost,?_⟩ (fun _ => proper)
  intro mode m k h active room
  exact site.protect h active (child m room)

/-- Unary checking visits the operand through the exact body exit,
except when the fixed-width probe accepts a negated literal directly. -/
theorem Single.schedule {w v} (form : Single kind x)
    (body : (Check.exprBodyAt (d+1) (.mk kind sp) w).run b = .ok (v,z)) :
    (∃ a, (Check.exprAt d x none).run b = .ok (a,z)) ∨
    (z = b ∧ ∃ n, kind = .unary .neg (.mk (.int n) x.sp)) := by
  cases form with
  | component =>
    obtain ⟨_,_,run,_⟩ := BodyExpr.componentRun body
    exact .inl ⟨_,run⟩
  | @unary op x =>
    rw [Check.exprBodyAt.eq_def] at body
    cases op
    all_goals simp only [_root_.Surface.Expr.k,show (UnaryOp.neg == .neg) = true from rfl,
      show (UnaryOp.not == .neg) = false from rfl,Bool.false_eq_true,↓reduceIte] at body
    case' neg =>
      split at body
      case' h_1 n eq =>
        obtain ⟨_,_,probe,rest⟩ := bindRun body
        unfold Check.bvWant at probe
        split at probe
        · split at probe
          · cases probe
            cases rest
            obtain ⟨k,pos⟩ := x
            change k = .int n at eq
            subst k
            exact .inr ⟨rfl,n,rfl⟩
          · obtain ⟨_,_,_,bad⟩ := bindRun probe
            obtain ⟨_,_,failed,_⟩ := bindRun bad
            contradiction
        cases probe
        replace body := rest
    all_goals
      obtain ⟨a,u,run,rest⟩ := bindRun body
      split at rest
      · cases rest; exact .inl ⟨_,run⟩
      obtain ⟨_,_,meet,done⟩ := bindRun rest
      unfold Check.expectTy at meet
      split at meet
      · cases meet; cases done; exact .inl ⟨_,run⟩
      · obtain ⟨_,_,_,rest⟩ := bindRun meet
        obtain ⟨_,_,_,bad⟩ := bindRun rest
        contradiction

theorem Single.visit {w v} (form : Single kind x)
    (scan : ∀ n, kind ≠ .unary .neg (.mk (.int n) x.sp))
    (body : (Check.exprBodyAt (d+1) (.mk kind sp) w).run b = .ok (v,z)) :
    ∃ a, (Check.exprAt d x none).run b = .ok (a,z) := by
  rcases form.schedule body with run | ⟨_,n,eq⟩
  · exact run
  exact (scan n eq).elim

theorem Single.form (h : Single kind x) : ValueOperands.Form kind := by
  cases h <;> constructor

/-- A missing-record path must enter the operand. The scanner
handles a negated integer as a literal, so it cannot supply this edge. -/
theorem Single.child (form : Single kind x)
    (path : ChildPath i (.job c n (.value (.mk kind sp))) j leaf) (gap : Frontier p j leaf) :
    (∀ a, kind ≠ .unary .neg (.mk (.int a) x.sp)) ∧
      ∃ k f, i = k+1 ∧ ChildPath k (.job c f (.value x)) j leaf := by
  cases path with
  | here => exact False.elim (clear form.form gap)
  | down edge rest =>
    rename_i m child
    obtain ⟨rfl,h⟩ := edgeOf form.form edge
    have scan : ∀ n, kind ≠ .unary .neg (.mk (.int n) x.sp) := by
      intro n eq
      subst kind
      cases h
    refine ⟨scan,?_⟩
    suffices ∃ f, ChildPath m (.job c f (.value x)) j leaf by
      obtain ⟨_,tail⟩ := this
      exact ⟨_,_,rfl,tail⟩
    cases form with
    | component => cases h; exact expected rest gap
    | @unary op x =>
      cases op with
      | not => cases h; exact expected rest gap
      | neg =>
        simp only [ValueOperands.plan] at h
        split at h
        · cases h
        · cases h; exact ⟨_,rest⟩
        · cases h; exact expected rest gap

theorem Single.step (form : Single kind x) (ok : ValueRecording c (.mk kind sp))
    (path : ChildPath i (.job c n (.value (.mk kind sp))) j leaf) (gap : Frontier p j leaf) :
    ∃ k f, k < i ∧ ValueRecording c x ∧ ChildPath k (.job c f (.value x)) j leaf := by
  obtain ⟨scan,_,_,rfl,tail⟩ := form.child path gap
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := Region.body ok
  obtain ⟨_,run⟩ := form.visit scan body
  exact ⟨_,_,Nat.lt_succ_self _,(form.region reg).checked run Index.Good.none,tail⟩

end Operand

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
