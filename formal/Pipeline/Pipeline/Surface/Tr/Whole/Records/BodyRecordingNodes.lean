import Pipeline.Surface.Tr.Whole.Records.BodyRecordingScope

/-! F0019, #440. The recording steps following an intrinsic expression.
The checker also calls exprInnerAt directly for probes and pairs. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St M V)
open Slots (Focus Good Address Mode)

variable {s t a b m z : St} {r : Address} {k : Focus} {policy : Policy}
  {d : Nat} {e : SExpr} {w : Option Check.Ty} {v x : V}

/-- The residual computation of exprInnerAt never installs a coercion.
Its only possible ordinary type write is an ordinary-mode stamp here. -/
def Stamp (sp : Span) (f : M V) : Prop :=
  ∀ ⦃s y t⦄, f.run s = .ok (y,t) →
    t.wantAt = s.wantAt ∧ t.monoWant = s.monoWant ∧
    (∀ {j}, Active j s → Active j t) ∧
    (t.tyAt = s.tyAt ∨ ((s.inMono || s.synthetic) = false ∧
      t.tyAt = s.tyAt.insert (s.cur,sp.lo,sp.hi) y.ty))

/-- The two consumers use different evidence for a bare stamp and
for the stamp followed by an expected-type check. -/
structure ValueRules (policy : Policy) (r : Address) : Prop where
  stamp : ∀ {sp f s mode}, Stamp sp f → Active ⟨r,mode⟩ s →
    (⟨r,mode⟩ : Focus).clear sp → policy.checked f s
  value : ∀ {a m e x w mode}, Mode.ofState a = mode → Mode.ofState m = mode →
    (⟨r,mode⟩ : Focus).clear e.sp → policy.value a m e x w

theorem typeValues {r : Address} (ordinary : r.owner = none) :
    ValueRules (typePolicy r.unit r.span) r := by
  constructor
  · intro sp f s mode writes live away y t run
    rcases (writes run).2.2.2 with same | ⟨off,set⟩
    · unfold ordinarySlot; rw [same]
    have apart : (s.cur,sp.lo,sp.hi) ≠ (r.unit,r.span.lo,r.span.hi) := by
      intro eq
      obtain ⟨unit,lo,hi⟩ := (Prod.mk.inj eq).imp_right Prod.mk.inj
      apply away _ (congr (congrArg Span.mk lo) hi)
      change (⟨r,mode⟩ : Focus).live
      rw [Slots.FocusAt.live,← live.mode,ordinary]
      exact ⟨unit,ite_eq_right (by change (s.inMono || s.synthetic) ≠ true; simp only [off]; decide)⟩
    simp only [ordinarySlot,set,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,
      beq_iff_eq,apart,↓reduceIte]
  · intro a m e x w mode h _ away
    exact ordinaryClear (k := ⟨r,mode⟩) ordinary h away

set_option maxHeartbeats 1500000 in
private theorem stamped (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (inner : (Check.exprInnerAt (d+1) e w).run b = .ok (v,m)) :
    ∃ f, f.run a = .ok (v,m) ∧ Stamp e.sp f := by
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at inner
  refine ⟨_,inner,?_⟩
  intro s y t run
  cases active : s.record <;> cases mono : s.inMono <;> cases syn : s.synthetic
  all_goals
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,active,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
      | split at run
      | cases run
    all_goals
      refine ⟨rfl,rfl,fun {_} h =>
        ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,by
          rw [← h.mode] <;> simp only [Mode.ofState,mono,syn]⟩,?_⟩
      first | exact .inl rfl | exact .inr ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
private theorem expectedActive (meet : (Check.expectedV e x w).run m = .ok (v,z))
    (h : Active k m) : Active k z := by
  cases w with
  | none => cases meet; exact h
  | some t =>
    have ok := (BodyExpr.expectedResult meet).1 t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at meet
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at meet
    split at meet <;> split at meet <;> (try split at meet)
    all_goals try solve | cases meet
    all_goals
      obtain ⟨_,_,read,final⟩ := bindRun meet
      cases read
      repeat' first | cases final | split at final
      all_goals exact ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩

private theorem clearBody (src : Good k e)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,a)) : k.clear e.sp := by
  apply src.span
  intro hole
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d => rw [Check.exprBodyAt.eq_def] at body; dsimp only at body; rw [hole] at body; contradiction

theorem Walks.exprInnerAt (rules : ValueRules policy k.key) (src : Good k e)
    (ih : Walks policy k (Check.exprBodyAt d e w)) :
    Walks policy k (Check.exprInnerAt (d+1) e w) := by
  intro b v m run h
  obtain ⟨a,body⟩ := BodyExpr.innerRun run
  obtain ⟨mid,pre⟩ := ih body h
  obtain ⟨f,stamp,writes⟩ := stamped body run
  exact ⟨(writes stamp).2.2.1 mid,
    .seq pre (.checked stamp (rules.stamp writes mid (clearBody src body)))⟩

/-- The intrinsic body and the two recording steps preserve the active
source registry even when the current occurrence owns the slot. The
caller may account for the entire visit or just its final write. -/
theorem Walks.exprAtBy (ih : Walks policy k (Check.exprBodyAt d e w))
    (finish : ∀ ⦃b x a v z m⦄, BodyExpr.Trace d b e w x a v z →
      (Check.exprInnerAt (d+1) e w).run b = .ok (x,m) →
      (Check.expectedV e x w).run m = .ok (v,z) →
      Active k a → Active k m → CommittedInterval policy b a →
      CommittedInterval policy b z) :
    Walks policy k (Check.exprAt (d+2) e w) := by
  intro b v z run h
  obtain ⟨j,x,a,eq,visit⟩ := BodyExpr.traceExpr run
  cases Nat.succ.inj (Nat.succ.inj eq)
  obtain ⟨mid,pre⟩ := ih visit.body h
  obtain ⟨m,inner,meet,_⟩ := visit.continuation
  obtain ⟨f,stamp,writes⟩ := stamped visit.body inner
  have recorded : Active k m := (writes stamp).2.2.1 mid
  exact ⟨expectedActive meet recorded,finish visit inner meet mid recorded pre⟩

theorem Walks.exprAtClear (rules : ValueRules policy k.key) (away : k.clear e.sp)
    (ih : Walks policy k (Check.exprBodyAt d e w)) :
    Walks policy k (Check.exprAt (d+2) e w) :=
  ih.exprAtBy fun ⦃_ _ _ _ _ _⦄ visit inner meet mid recorded pre =>
    .seq pre (.finish visit inner meet (rules.value mid.mode recorded.mode away))

theorem Walks.exprAt (rules : ValueRules policy k.key) (src : Good k e)
    (ih : Walks policy k (Check.exprBodyAt d e w)) :
    Walks policy k (Check.exprAt (d+2) e w) := by
  apply ih.exprAtBy
  intro _ _ _ _ _ _ visit inner meet mid recorded pre
  exact .seq pre (.finish visit inner meet
    (rules.value mid.mode recorded.mode (clearBody src visit.body)))

/-- The extra expected check in literal-set membership targets Int.
It cannot narrow a literal or record a destination, even if its span
is the protected address. No separation or policy premise is needed. -/
theorem Walks.expectedInt : Walks policy k (Check.expectedV e x (some (Check.probeTy .int))) := by
  intro m v z meet
  have ok := (BodyExpr.expectedResult meet).1 _ rfl
  have no : Check.narrowsToNat x.ty (Check.probeTy .int) = false := by
    unfold Check.narrowsToNat
    exact Bool.and_false _
  have same : Check.needsCoerce x.ty (Check.probeTy .int) = false := by
    rw [Check.needsCoerce,no] <;> simp [Check.probeTy]
    exact ite_self _
  have notNat : (Check.probeTy .int == Check.Ty.nat) = false := by decide
  simp only [Check.expectedV,ok,no,same,notNat,Bool.not_true,Bool.false_and,Bool.false_eq_true,
    ↓reduceIte,Check.expectTy,pure_bind] at meet
  repeat' first
    | simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at meet
    | split at meet
    | cases meet
  all_goals exact .refl _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
