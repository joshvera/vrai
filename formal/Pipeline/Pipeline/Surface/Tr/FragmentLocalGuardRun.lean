import Pipeline.Surface.Tr.FragmentLocalGuardCheck

/-! # Experimental F0019 / #248, reading local and type marks at final translation -/

namespace Pipeline.Surface.Tr.Fragment.LocalGuards
open _root_.Surface _root_.Surface.Check Syntax Mixed LocalTail Scope TypedTLA CoveredBody
open CompareGuards (view context atFuel)

variable {s : Schema} {h : Header} {ss : List SStmt} {sp p : Span} {w : Writes}
  {last : St} {id : Nat} {c : SExpr}

namespace Leaves

theorem Guard.render (guard : Guard s h c w) (loc : Located p c)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {d : Nat} (room : bindings c + 51 ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h last) c = .ok ⟨.bool,t⟩ := by
  have visible := origin (view h) last
  rw [context has] at visible
  cases guard with
  | plain tree small input =>
    have run := group_translate tree plain scalar input loc
      (by rw [context has]; exact safe) (.inl (by rw [context has]; exact seen.1))
      (by simp [Names]) d (by omega)
    rw [context has] at run
    exact run
  | block b root _ ok =>
    obtain ⟨_,_,sub,_,inside⟩ := loc.suffix
    obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
    have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
    obtain ⟨t,run⟩ := ok.translateAt visible (by rw [state]; exact plain)
      (by rw [state]; exact scalar) (loc.span.trans sub) inside safe seen.tail k
      (by simp only [bindings] at room; omega)
    refine ⟨t,?_⟩
    have no : NamedLt.Plain (NamedLt.bound h last).st := by rw [state]; exact plain
    rw [tr,no.want]
    exact run

/-- Each sibling starts in the action context. Only the inner translation
extends it. Both the current guard and the suffix use the remaining fuel. -/
theorem Plan.render (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {k : Nat} (room : budget ss ≤ k) :
    ∃ t, atFuel h last ss sp k = .ok t := by
  unfold budget at room
  induction plan generalizing p k with
  | done =>
    exact CompareGuards.Plan.render .done loc has plain scalar safe seen.1 (by
      simp only [cost] at room
      simp [CompareGuards.budget]; omega)
  | @guard c _ _ u v head _ ih =>
    cases c
    obtain ⟨here,_,sub,_,later⟩ := SuffixAt.require loc
    rw [cost] at room
    obtain ⟨d,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    obtain ⟨x,guardTerm⟩ := head.render here has plain scalar safe seen.seq.1 (d := d) (by omega)
    obtain ⟨y,suffix⟩ := ih later (fun q i => safe q (sub.trans i)) seen.seq.2 (k := d+1) (by omega)
    refine ⟨(Alg.act .empty .int).req x y,?_⟩
    unfold atFuel at suffix ⊢
    rw [trBlockA.eq_def]
    simp only [BoolTree.atBool guardTerm,suffix]
    rfl

end Leaves

namespace Blend

theorem Guard.render (guard : Guard s h c w) (loc : Located p c)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {d : Nat} (room : bindings c + 51 ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h last) c = .ok ⟨.bool,t⟩ :=
  (Leaves.liftGuard guard).render loc has plain scalar safe seen room

/-- Each sibling starts in the action context. Only the inner translation
extends it. Both the current guard and the suffix use the remaining fuel. -/
theorem Plan.render (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {k : Nat} (room : budget ss ≤ k) :
    ∃ t, atFuel h last ss sp k = .ok t :=
  (Leaves.liftPlan plan).render loc has plain scalar safe seen room

end Blend

namespace Links

theorem Guard.render (guard : Guard s h c w) (loc : Located p c)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {d : Nat} (room : bindings c + 51 ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h last) c = .ok ⟨.bool,t⟩ :=
  (Blend.liftGuard guard).render loc has plain scalar safe seen room

/-- Each sibling starts in the action context. Only the inner translation
extends it. Both the current guard and the suffix use the remaining fuel. -/
theorem Plan.render (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {k : Nat} (room : budget ss ≤ k) :
    ∃ t, atFuel h last ss sp k = .ok t :=
  (Blend.liftPlan plan).render loc has plain scalar safe seen room

end Links

namespace Flags

theorem Guard.render (guard : Guard s h c w) (loc : Located p c)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {d : Nat} (room : bindings c + 51 ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h last) c = .ok ⟨.bool,t⟩ :=
  (Links.liftGuard guard).render loc has plain scalar safe seen room

/-- Each sibling starts in the action context. Only the inner translation
extends it. Both the current guard and the suffix use the remaining fuel. -/
theorem Plan.render (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {k : Nat} (room : budget ss ≤ k) :
    ∃ t, atFuel h last ss sp k = .ok t :=
  (Links.liftPlan plan).render loc has plain scalar safe seen room

end Flags

namespace Boolean

theorem Guard.render (guard : Guard s h c w) (loc : Located p c)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {d : Nat} (room : bindings c + 51 ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h last) c = .ok ⟨.bool,t⟩ :=
  (Flags.liftGuard guard).render loc has plain scalar safe seen room

/-- Each sibling starts in the action context. Only the inner translation
extends it. Both the current guard and the suffix use the remaining fuel. -/
theorem Plan.render (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {k : Nat} (room : budget ss ≤ k) :
    ∃ t, atFuel h last ss sp k = .ok t :=
  (Flags.liftPlan plan).render loc has plain scalar safe seen room

end Boolean

theorem Guard.render (guard : Guard s h c w) (loc : Located p c)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {d : Nat} (room : bindings c + 51 ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h last) c = .ok ⟨.bool,t⟩ :=
  (Boolean.liftGuard guard).render loc has plain scalar safe seen room

/-- Each sibling starts in the action context. Only the inner translation
extends it. Both the current guard and the suffix use the remaining fuel. -/
theorem Plan.render (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {k : Nat} (room : budget ss ≤ k) :
    ∃ t, atFuel h last ss sp k = .ok t :=
  (Boolean.liftPlan plan).render loc has plain scalar safe seen room

/-- Both ordinary and keyed reads are observed through the actual
translator context. The negative side includes binders and skipped roots. -/
def Recorded (s : Schema) (h : Header) (w : Writes) (last : St) :=
  ∃ id st hs,
    let mid := finishParams w.types w.names id h st
    let cx := NamedLt.bound h last
    LoopReady s id (h :: hs) st ∧ last.names.get? s.state = some (.def_ id) ∧
    (checkBody id h.2).run (enterBody id h st) =
      .ok ((),write id (headerKey h) (enterBody id h st) w.types w.names) ∧
    (∀ ds, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid) ∧
    Positions.BodyAt h mid last ∧ Fits h.2.span w ∧ Seen id cx w ∧
    (∀ q, Inside h.2.span q → (∀ z ∈ w.types, q ≠ z.1) → cx.tyAtRec cx.unit q = none) ∧
    ∀ q, Inside h.2.span q → (∀ z ∈ w.names, q ≠ z.1) → cx.resAtRec cx.unit q = none

theorem Recorded.renderLeaves (recorded : Recorded s h w last) (plan : Leaves.Plan s h sp ss w)
    {outer} (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t := by
  obtain ⟨j,st,hs,ready,name,_,_,body,range,seen,_⟩ := recorded
  cases name.symm.trans owner
  obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
  exact plan.render loc has plain scalar
    (fun q i => written_no_bv range.1 ready body plain scalar (sub.trans i)) seen room

theorem Recorded.renderBlend (recorded : Recorded s h w last) (plan : Blend.Plan s h sp ss w)
    {outer} (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t :=
  recorded.renderLeaves (Leaves.liftPlan plan) shape has plain scalar owner room

theorem Recorded.renderLinks (recorded : Recorded s h w last) (plan : Links.Plan s h sp ss w)
    {outer} (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t :=
  recorded.renderBlend (Blend.liftPlan plan) shape has plain scalar owner room

theorem Recorded.renderFlags (recorded : Recorded s h w last) (plan : Flags.Plan s h sp ss w)
    {outer} (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t :=
  recorded.renderLinks (Links.liftPlan plan) shape has plain scalar owner room

theorem Recorded.renderFormula (recorded : Recorded s h w last) (plan : Boolean.Plan s h sp ss w)
    {outer} (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t :=
  recorded.renderFlags (Flags.liftPlan plan) shape has plain scalar owner room

theorem Recorded.render (recorded : Recorded s h w last) (plan : Plan s h sp ss w)
    {outer} (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t :=
  recorded.renderFormula (Boolean.liftPlan plan) shape has plain scalar owner room

end Pipeline.Surface.Tr.Fragment.LocalGuards
