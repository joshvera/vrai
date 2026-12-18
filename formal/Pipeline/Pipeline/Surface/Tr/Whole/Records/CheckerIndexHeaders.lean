import Pipeline.Surface.Tr.Whole.Records.CheckerDeclare
import Pipeline.Surface.Tr.Whole.Records.CheckerIndexStep

/-! F0019, #440. Bounds first installed during ordinary registration
retain their indexed writer through the enclosing signature insertion
and through all later units. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St)
open Pass (HeaderTypes HeaderWalk Unique CallFrame)
variable {s a t : St}

/-- Follow the same type visits as the callable coverage proof. The
receiver, when present, precedes the explicit parameter types. -/
theorem headerTypes (typed : HeaderTypes s t row) (valid : State (extent s) s) :
    extent s ≤ extent t ∧ State (extent t) t ∧ Good (extent t) row := by
  induction typed with
  | formula => exact ⟨Extent.refl _,valid,Good.formula⟩
  | @typed x y z o owner init ps rt f row own start params result shape =>
    have names : Safe (extent s) (o.mapM Check.namedType) := by checker_index
    obtain ⟨lo,mid,ty⟩ := names (Extent.refl _) valid own
    have args : Good (extent x) init := by
      rcases start with rfl | ⟨_,rfl,rfl⟩
      · exact Good.nil
      exact Good.cons (Good.unsome ty) Good.nil
    have inputs : Safe (extent x) (Pass.paramTypes (fun p => Check.withSelfTy owner (Check.ty p))
        f.params init) := by
      unfold Pass.paramTypes
      checker_index
    obtain ⟨le,after,vals⟩ := inputs (Extent.refl _) mid params
    have ret : Safe (extent y) (Check.withSelfTy owner (Check.ty f.ret)) := by checker_index
    obtain ⟨hi,last,good⟩ := ret (Extent.refl _) after result
    refine ⟨Extent.trans lo (Extent.trans le hi),last,?_⟩
    rcases shape with rfl | rfl
    · exact Good.makeFn (Bound.more hi vals) good
    exact Good.makeAction (Bound.more hi vals) good
  | fields _ query ih =>
    obtain ⟨lo,mid,good⟩ := ih
    obtain ⟨hi,last,_⟩ := Safe.structFields _ (Extent.refl _) mid query
    exact ⟨Extent.trans lo hi,last,Bound.more hi good⟩

/-- The ordinary key was absent when checking began. Selection
excludes it from the log of specializations, including any registered
by the header's own parameter and return types. -/
theorem headerFresh {j k} (v : Pass.Valid s j) (eq : Pass.key s j.1 j.2 = k)
    (fresh : s.callables.get? k = none) (pre : Pass.Progress true (Pass.putItem s k j) a)
    (distinct : Unique a) : a.callables.get? k = none := by
  have env : Pass.Env s a := ⟨pre.input,(pre.names rfl).1,(pre.names rfl).2⟩
  have miss : k ∉ a.callableOrder := by
    rw [← (env.keyEq _ _).trans eq]
    exact distinct.outside (env.valid.mpr v)
  exact (pre.outside k miss).1.trans fresh

/-- The first ordinary header that introduced this bound has not yet
installed its callable at a. The final state retains the callable as
well as the original recording scope and the pre-insertion index. -/
def HeaderBound (t : St) (k : String) (payload : Check.BoundPayload) : Prop :=
  ∃ a : St, ∃ name row, (∃ b : St, ∃ j, Pass.Valid b j ∧ Pass.key b j.1 j.2 = name ∧
      b.boundExprs.get? k = none ∧ HeaderTypes (Pass.putItem b name j) a row) ∧
    a.boundExprs.get? k = some payload ∧
    HeaderLog a ∧ FirstWrite a k payload (t.boundNames.get? k) ∧ a.callables.get? name = none ∧
    t.callables.get? name = some row ∧ TypeTrail a t ∧ CallFrame a t

structure HeaderInterval (s t : St) : Prop where
  growth : extent s ≤ extent t
  valid : State (extent t) t
  trail : Pass.Trail s t
  bounds : Pass.BoundFrame s t
  calls : Unique t → CallFrame s t
  writers : Unique t → ∀ k payload, s.boundExprs.get? k = none →
    t.boundExprs.get? k = some payload → HeaderBound t k payload

theorem HeaderInterval.trans (x : HeaderInterval s a) (y : HeaderInterval a t) :
    HeaderInterval s t := by
  refine ⟨Extent.trans x.growth y.growth,y.valid,x.trail.trans y.trail,
    x.bounds.trans y.bounds,fun d => (x.calls (y.trail.unique d)).trans (y.calls d),?_⟩
  intro d k payload absent hit
  cases old : a.boundExprs.get? k with
  | none => exact y.writers d _ _ old hit
  | some prior =>
    obtain ⟨same,info⟩ := y.bounds _ _ old
    cases Option.some.inj (hit.symm.trans same)
    obtain ⟨z,name,row,source,key,env,writer,fresh,sig,slots,calls⟩ :=
      x.writers (y.trail.unique d) _ _ absent old
    exact ⟨z,name,row,source,key,env,by rw [info]; exact writer,fresh,(y.calls d).read d.order sig,
      slots.trans (Extent.trail y.growth),calls.trans (y.calls d)⟩

theorem headerInterval (walk : HeaderWalk s t) (env : HeaderEnv s) (valid : State (extent s) s) :
    HeaderInterval s t := by
  induction walk with
  | metadata same =>
    unfold Pass.HeaderMeta at same
    rw [same]
    refine ⟨Extent.refl _,?_,⟨⟨rfl,rfl,rfl⟩,List.suffix_refl _⟩,
      .same rfl rfl,fun _ => .same rfl rfl,?_⟩
    · cases valid; constructor <;> assumption
    intro d k payload absent hit
    cases absent.symm.trans hit
  | append _ _ left right =>
    have first := left env valid
    exact first.trans (right (env.later first.trail.env) first.valid)
  | @install s z j k row v eq fresh types pre stage =>
    have start : State (extent s) (Pass.putItem s k j) := by
      cases valid; constructor <;> assumption
    obtain ⟨le,mid,good⟩ := headerTypes types start
    have ready : HeaderEnv z := env.later ⟨pre.input,(pre.names rfl).1,(pre.names rfl).2⟩
    have last : Pass.Trail z (Pass.putCall z k row) := ⟨⟨rfl,rfl,rfl⟩,List.suffix_refl _⟩
    have log : CallTrail z (Pass.putCall z k row) := by
      refine ⟨last.order,?_⟩
      intro h name value read
      have miss := headerFresh v eq fresh pre (last.unique ((ready.later last.env).unique h))
      have ne : k ≠ name := by intro eq; rw [← eq,miss] at read; contradiction
      simp only [Pass.putCall,Std.HashMap.get?_insert,beq_iff_eq,ne,↓reduceIte,read]
    refine ⟨le,?_,stage.trail,stage.bounds,fun d => ⟨stage.trail.order,fun _ => stage.calls d⟩,?_⟩
    · unfold Pass.putCall
      checker_index
    intro d key payload absent hit
    have miss := headerFresh v eq fresh pre (last.unique d)
    exact ⟨z,k,row,⟨s,j,v,eq,absent,types⟩,hit,ready.log (last.unique d),mid.entries _ _ hit,miss,
      by simp [Pass.putCall],⟨.refl _,.refl _,.same rfl rfl rfl⟩,
      log.frame ((ready.later last.env).log d)⟩

theorem ordinaryHeaders (env : HeaderEnv s) (valid : State (extent s) s)
    (run : Check.declareCallables.run s = .ok ((),t)) : HeaderInterval s t :=
  headerInterval (Pass.declareWalk run).2 env valid

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
