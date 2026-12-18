import Pipeline.Surface.Tr.Whole.Records.BodyValueTail

/-! F0019, #440. Carry the selected recording through a value visit.
The protected occurrence may lie arbitrarily far below its root. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx RequestRoots directValue roots)

variable {d : Nat} {a b u z : St} {x y e : Expr} {xs : List Arm} {s : Span}
  {v sv : V} {want : Option Check.Ty} {c : ScanCx}

local notation "walk" => BodyLimits.Occurrence.visit

/-- Preserve one child slot across the exact checker interval [b,z]. -/
structure InsideValue (b z : St) (e y : Expr) (u : St) : Prop where
  /-- The nested snapshot precedes the actual exit. This carries every
  resolution at that snapshot forward, including earlier siblings. -/
  later : Pass.During u z
  cost : ∀ n, Cost y.sp (walk n (.expr e)) 1
  protect : ∀ {mode n}, let k := focus mode y.sp
    State k b → b.record = true → Room y.sp (walk n (.expr e)) 1 →
    State (save k u) z ∧ Recorded k y u

/-- The body depth is shared. A sibling probe ends at the intrinsic
write, while a full visit also applies expectedV. -/
def ValueRun (d : Nat) (b : St) (e : Expr) (want : Option Check.Ty) (z : St) : Prop :=
  ∃ v, (Check.exprAt (d+2) e want).run b = .ok (v,z) ∨
    (Check.exprInnerAt (d+1) e want).run b = .ok (v,z)

namespace ValueRun

theorem full (run : (Check.exprAt d e want).run b = .ok (v,z)) :
    ∃ i, ValueRun i b e want z := by
  obtain ⟨_,_,_,rfl,_⟩ := BodyExpr.traceExpr run
  exact ⟨_,_,.inl run⟩

theorem body (run : ValueRun d b e want z) :
    ∃ raw a, (Check.exprBodyAt d e want).run b = .ok (raw,a) ∧ Pass.During a z := by
  obtain ⟨v,run | run⟩ := run
  · exact expressionInterval run
  · rw [Check.exprInnerAt.eq_def] at run
    dsimp -zeta only at run
    obtain ⟨_,_,hit,rest⟩ := bindRun run
    exact ⟨_,_,hit,(Pass.Safe.progress (b := true) (by checker_effect) rest).during⟩

theorem finish {k : Focus} (run : ValueRun d b e want z)
    (body : (Check.exprBodyAt d e want).run b = .ok (v,a))
    (h : State k a) (clear : k.clear e.sp) : State k z := by
  obtain ⟨_,run | run⟩ := run
  · rw [Check.exprAt] at run
    obtain ⟨_,_,inner,last⟩ := bindRun run
    exact (Slots.Safe.expectedV _ _ _ clear (MatchSlot.wrapInner inner body h clear) last).1
  · exact MatchSlot.wrapInner run body h clear

end ValueRun

theorem InsideValue.intrinsic (run : (Check.exprInnerAt d e want).run b = .ok (v,z)) :
    InsideValue b z e e z := by
  refine ⟨.refl _,fun n => costRoot n e,?_⟩
  intro mode n k h active room
  have node : State (save k z) z := atIntrinsic h ⟨rfl,rfl⟩ rfl rfl room run
  exact ⟨node,node,d,want,b,v,active,.inr run⟩

namespace InsideValue

theorem here (run : (Check.exprAt d e want).run b = .ok (v,z)) :
    InsideValue b z e e z := by
  refine ⟨.refl _,fun n => costRoot n e,?_⟩
  intro mode n k h active room
  have node := snapshot h active room run
  exact ⟨node.atNode,node⟩

theorem scrutinee (run : ValueRun (d+1) b (.mk (.match_ x xs) s) want z)
    (first : (Check.exprAt d x none).run b = .ok (sv,a))
    (site : InsideValue b a x y u) : InsideValue b z (.mk (.match_ x xs) s) y u := by
  obtain ⟨_,_,checked,post⟩ := run.body
  refine ⟨site.later.trans ((MatchSlot.valueAfter checked first).trans post),
    fun _ => MatchSlot.costOf site.cost,?_⟩
  intro mode n k h active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    obtain ⟨localRoom,arms,clear⟩ := MatchSlot.separate (k := save k u) rfl site.cost room
    obtain ⟨saved,node⟩ := site.protect h active localRoom
    exact ⟨run.finish checked (MatchSlot.value checked first saved arms) clear,node⟩

theorem actionScrutinee {state}
    (first : (Check.exprAt d x none).run b = .ok (sv,a))
    (site : InsideValue b a x y u) : TailSlot.Inside (d+1) state true b (.mk (.match_ x xs) s) y u := by
  refine ⟨fun _ => MatchSlot.costOf site.cost,?_⟩
  intro mode n z out k h active room trace
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    cases trace with
    | action run =>
      obtain ⟨localRoom,arms,_⟩ := MatchSlot.separate (k := save k u) rfl site.cost room
      obtain ⟨saved,node⟩ := site.protect h active localRoom
      exact ⟨MatchSlot.action run first saved arms,node⟩

theorem returned {r act out} (trace : BodyStmt.Suffixes d r e z act out b [])
    (site : InsideValue b z e y u) : TailSlot.Inside d r act b e y u := by
  refine ⟨site.cost,?_⟩
  intro mode n t other k h active room last
  suffices z = t by subst t; exact site.protect h active room
  cases trace with
  | value run =>
    cases last with
    | value run' => rw [run] at run'; cases run'; rfl
  | action run =>
    cases last with
    | action run' => rw [run] at run'; cases run'; rfl

end InsideValue

/-- Everything needed to repeat the descent is inherited from the
committed check, including the budget for any later choice of span. -/
structure ValueRecording (c : ScanCx) (e : Expr) : Prop where
  registry : BodyStmt.Guard.Registry c.st
  ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = []
  visit : ∃ d b w z, ValueRun d b e w z ∧
    Index.State (Index.extent b) b ∧ Index.Good (Index.extent b) w ∧ b.cur = c.unit ∧
    Pass.During z c.st ∧
    ∀ {y u}, InsideValue b z e y u → Saved c u y.sp

theorem RecordedSuffix.valueRecording {g m} {f : FnItem} {rs : RequestRoots c.st} {act ss}
    (evidence : RecordedSuffix g m c f act ss e)
    (selected : roots c.st = .ok rs) (body : f.body = .mk ss e s)
    (plain : act = true → directValue e.k = true) : ValueRecording c e := by
  obtain ⟨_,_,_,_,trace,valid,ret,home,tables,reg,ready,keep⟩ := evidence.returned selected body
  obtain ⟨_,depth,val,run⟩ := TailSlot.result (d := checkDepth-2) plain trace
  obtain ⟨_,hit⟩ := ValueRun.full run
  exact ⟨reg,ready,_,_,_,_,hit,valid,Index.Good.some ret,home,tables,
    fun site => keep (site.returned trace)⟩

theorem RecordedSuffix.actionScrutinee {g m} {f : FnItem} {rs : RequestRoots c.st} {ss sp}
    (evidence : RecordedSuffix g m c f true ss (.mk (.match_ x xs) s))
    (selected : roots c.st = .ok rs) (body : f.body = .mk ss (.mk (.match_ x xs) s) sp) :
    ValueRecording c x := by
  obtain ⟨_,_,_,_,trace,valid,ret,home,tables,reg,ready,keep⟩ := evidence.returned selected body
  cases trace with
  | action run =>
    obtain ⟨_,_,first,_,_⟩ := ActionArms.checked (d := checkDepth-2) run valid ret home tables.toTables
    have after := (MatchSlot.actionAfter run first).trans tables
    obtain ⟨_,hit⟩ := ValueRun.full first
    exact ⟨reg,ready,_,_,_,_,hit,valid,Index.Good.none,home,after,
      fun site => keep (site.actionScrutinee first)⟩

/-- Local lookups need the entry and its own saved slot. They need
no guarantee for a child that might still have a site conflict. -/
structure RootRecording (c : ScanCx) (e : Expr) : Prop where
  registry : BodyStmt.Guard.Registry c.st
  visit : ∃ d b w z, ValueRun d b e w z ∧
    Index.State (Index.extent b) b ∧ Index.Good (Index.extent b) w ∧ b.cur = c.unit ∧
    Pass.During z c.st ∧ Saved c z e.sp

theorem ValueRecording.rootSlot (ok : ValueRecording c e) : RootRecording c e := by
  obtain ⟨_,_,_,_,run,valid,good,home,later,keep⟩ := ok.visit
  exact ⟨ok.registry,_,_,_,_,run,valid,good,home,later,
    keep (run.choose_spec.elim (fun h => .here h) (fun h => .intrinsic h))⟩

theorem ValueRun.checkedValue (run : ValueRun d b e want z) (saved : Saved c z e.sp) :
    CheckedValue c e := by
  obtain ⟨record,stable,_,_⟩ := saved
  obtain ⟨_,_,body,_⟩ := run.body
  refine ⟨⟨_,_,_,_,_,body⟩,?_⟩
  obtain ⟨_,run | run⟩ := run
  · have active := (((Pass.step _).exprAt _ _).run (b := true) run).record.symm.trans record
    obtain ⟨_,hit,_⟩ := BodyStmt.TypeWrite.agreement run active stable
    exact ⟨_,hit⟩
  obtain ⟨_,checked⟩ := BodyExpr.innerRun run
  exact ⟨_,stable.2.trans (BodyStmt.TypeWrite.inner checked run _ record stable.1)⟩

theorem RootRecording.checkedValue (ok : RootRecording c e) : CheckedValue c e := by
  obtain ⟨_,_,_,_,run,_,_,_,_,saved⟩ := ok.visit
  exact run.checkedValue saved

namespace ValueRecording
theorem checkedValue (ok : ValueRecording c e) : CheckedValue c e := ok.rootSlot.checkedValue

theorem scrutinee (ok : ValueRecording c (.mk (.match_ x xs) s)) :
    ValueRecording c x ∧ ∀ {p i n}, ¬ Frontier p i (.job c n (.value (.mk (.match_ x xs) s))) := by
  obtain ⟨d,_,_,_,run,valid,dest,home,tables,keep⟩ := ok.visit
  obtain ⟨_,_,expr,post⟩ := run.body
  cases d with
  | zero => rw [Check.exprBodyAt] at expr; contradiction
  | succ d =>
    constructor
    · obtain ⟨_,_,_,_,first,_,_⟩ := ValueArms.checked expr valid dest home (post.trans tables).toTables
      have after := (MatchSlot.valueAfter expr first).trans (post.trans tables)
      obtain ⟨_,hit⟩ := ValueRun.full first
      exact ⟨ok.registry,ok.ready,_,_,_,_,hit,valid,Index.Good.none,home,after,
        fun site => keep (site.scrutinee run first)⟩
    intro p i n bad
    obtain ⟨_,_,first,_,gap⟩ := ValueArms.scrutineeGap
      ok.registry ok.ready expr valid dest home (post.trans tables).toTables bad
    exact gap (MatchSlot.read first (keep ((InsideValue.here first).scrutinee run first)))

variable {p : BodyLimits.Problem} {i j n : Nat} {leaf : Child}

theorem arm {q body site} (ok : ValueRecording c (.mk (.match_ x xs) s))
    (hit : Arm.mk q body site ∈ xs) : ∃ d ty, BodyLimits.typed c x.sp = some ty ∧
      ValueArms.Visit c d ty q body := by
  obtain ⟨d,_,_,_,run,valid,dest,home,tables,keep⟩ := ok.visit
  obtain ⟨_,_,expr,post⟩ := run.body
  cases d with
  | zero => rw [Check.exprBodyAt] at expr; contradiction
  | succ d =>
    obtain ⟨_,_,_,_,first,_,_,_,_,visits⟩ := ValueArms.checked expr valid dest home (post.trans tables).toTables
    obtain ⟨idx,row⟩ := List.mem_iff_getElem?.mp hit
    exact ⟨_,_,MatchSlot.read first (keep ((InsideValue.here first).scrutinee run first)),
      visits idx q body site row⟩

/-- Only path, struct and compound lookups remain at a checked value
node. Match and collection lookups already have their checker slots. -/
theorem localGap (ok : ValueRecording c (.mk kind s))
    (gap : Frontier p i (.job c n (.value (.mk kind s)))) :
    (∃ pos, PathVisit.Form kind pos) ∨
    (∃ path args fields base, kind = .struct path args fields base) ∨ CompoundForm kind := by
  have stuck := gap
  cases gap with
  | path form => exact .inl ⟨_,form⟩
  | record => exact .inr (.inl ⟨_,_,_,_,rfl⟩)
  | compound form => exact .inr (.inr form)
  | nonValue form => exact False.elim (ok.checkedValue.isValue form)
  | emptyType => exact False.elim (ok.checkedValue.noLiteral stuck)
  | missing _ _ why =>
    cases why <;> exact False.elim (ok.scrutinee.2 stuck)

/-- Where can the path leave a chain of checked scrutinees? Either
the scanner selected a checked source arm, or it reached a different
constructor with its own recording. Keep both halves of the path. -/
inductive Exit (c : ScanCx) : Child → Prop where
  | arm {x : Expr} {xs : List Arm} {s : Span} {d n : Nat} (hit : Arm.mk q body site ∈ xs)
      (read : BodyLimits.typed c x.sp = some ty) (visit : ValueArms.Visit c d ty q body)
      (parent : ValueRecording c (.mk (.match_ x xs) s)) :
      Exit c (.expected c n body)
  | other {e : Expr} {n : Nat} (ok : ValueRecording c e) (different : ∀ x xs s, e ≠ .mk (.match_ x xs) s) :
      Exit c (.job c n (.value e))

theorem progress (ok : ValueRecording c e)
    (path : ChildPath i (.job c n (.value e)) j leaf) (gap : Frontier p j leaf) :
    ∃ k y, ChildPath i (.job c n (.value e)) k y ∧ Exit c y ∧ ChildPath k y j leaf := by
  induction i generalizing n e with
  | zero =>
    cases path with
    | here => cases gap
    | down edge => cases edge
  | succ i ih =>
    by_cases matchForm : ∃ x xs s, e = .mk (.match_ x xs) s
    · obtain ⟨x,xs,s,rfl⟩ := matchForm
      cases path with
      | here => exact False.elim (ok.scrutinee.2 gap)
      | down edge rest =>
        obtain ⟨depth,child⟩ := MatchSlot.source (act := false) edge
        cases depth
        rcases child with ⟨_,rfl⟩ | ⟨_,_,_,_,hit,rfl⟩
        · obtain ⟨_,_,front,whereTo,endPath⟩ := ih ok.scrutinee.1 rest
          exact ⟨_,_,.down edge front,whereTo,endPath⟩
        obtain ⟨_,_,read,visit⟩ := ok.arm hit
        exact ⟨_,_,.down edge .here,.arm hit read visit ok,rest⟩
    exact ⟨_,_,.here,.other ok (fun x xs s eq => matchForm ⟨x,xs,s,eq⟩),path⟩

end ValueRecording

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
