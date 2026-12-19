import Pipeline.Surface.Tr.Whole.Records.BodyBlockSlots

/-! F0019, #440. Preserve an arm body's own recording and all its
descendants through sibling inference, pattern scopes and coverage. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
namespace ValueArms
variable {c : ScanCx} {d : Nat} {xs ls rs : List Arm} {b a u z : St} {row : Arm}
    {t : Check.Ty} {want : Option Check.Ty} {x e : Expr} {s : Span} {v : V} {k : Focus}
    {order : List Nat}

theorem inferRun {rows : Inputs} {is : List Nat} {found}
    (run : (is.findM? (infer rows)).run b = .ok (found,z)) :
    z = b ∧ ∀ i, found = some i → i ∈ is := by
  induction is generalizing b with
  | nil => cases run; exact ⟨rfl,by intro _ bad; contradiction⟩
  | cons i is ih =>
    rw [List.findM?] at run
    obtain ⟨_,a,head,rest⟩ := bindRun run
    unfold infer at head
    cases eq : rows[i]!.1 with
    | mk q e sp =>
      rw [eq] at head
      obtain ⟨_,_,check,last⟩ := bindRun head
      cases last
      cases BodyExpr.contextState check
      split at rest
      · cases rest; exact ⟨rfl,by intro _ h; cases h; exact List.mem_cons_self⟩
      obtain ⟨eq,mem⟩ := ih rest
      exact ⟨eq,fun j h => List.mem_cons_of_mem _ (mem j h)⟩

theorem Schedule.unchanged (plan : Schedule xs b want z order) : z = b := by
  cases plan with
  | expected => rfl
  | unseeded run | seed run => exact (inferRun run).1

theorem Schedule.intervalAt (plan : Schedule xs b want z order) :
    Pass.Progress true b z ∧ ∀ {names : Bool} {k : FocusAt names}, State k b → State k z := by
  cases plan.unchanged
  exact ⟨.refl _,fun h => h⟩

theorem Schedule.interval (plan : Schedule xs b want z order) :
    Pass.Progress true b z ∧ ∀ {k : Focus}, State k b → State k z :=
  ⟨plan.intervalAt.1,fun h => plan.intervalAt.2 h⟩

theorem Schedule.keeps (plan : Schedule xs b want z order) (h : State k b) :
    State k z ∧ z.record = b.record :=
  ⟨plan.interval.2 h,plan.interval.1.record⟩

theorem Steps.progress (steps : Steps c d t b xs z) : Pass.Progress true b z := by
  induction steps with
  | nil => exact .refl _
  | cons head _ ih =>
    cases head with
    | arm enter pat body leave =>
      exact (Pass.Safe.enter.progress enter).trans
        ((((Pass.step d).patternAt _ _ _).progress pat).trans
          ((((Pass.step d).exprAt _ _).progress body).trans
            ((Pass.Safe.leave.progress leave).trans ih)))

theorem Steps.safeAt {names : Bool} {k : FocusAt names}
    (steps : Steps c d t b xs z) (ok : Good k xs) (h : State k b) : State k z := by
  induction steps with
  | nil => exact h
  | cons head _ ih =>
    cases head with
    | arm enter pat body leave =>
      have start := (Safe.enter h enter).1
      have ready := ((step d).patternAt _ _ _ start pat).1
      have held := ((step d).exprAt _ _ (ok _ List.mem_cons_self) ready body).1
      exact ih (fun _ hit => ok _ (List.mem_cons_of_mem _ hit)) (Safe.leave held leave).1

theorem Steps.safe (steps : Steps c d t b xs z) (ok : Good k xs) (h : State k b) : State k z :=
  steps.safeAt ok h

theorem Steps.select (steps : Steps c d t b (ls ++ row :: rs) z) :
    ∃ a u, Steps c d t b ls a ∧ Scoped c d t a row u ∧ Steps c d t u rs z := by
  induction ls generalizing b with
  | nil =>
    cases steps with
    | cons head tail => exact ⟨_,_,.nil,head,tail⟩
  | cons _ _ ih =>
    cases steps with
    | cons head tail =>
      obtain ⟨_,_,pre,hit,post⟩ := ih tail
      exact ⟨_,_,.cons head pre,hit,post⟩

theorem permuted (once : order.Nodup) (all : ∀ i, i ∈ order ↔ i < xs.length) :
    xs.Perm (order.map fun i => xs[i]!) := by
  have perm := (List.perm_ext_iff_of_nodup List.nodup_range once).mpr
    (fun i => List.mem_range.trans (all i).symm)
  have mapped := perm.map fun i => xs[i]!
  have source : ((List.range xs.length).map fun i => xs[i]!) = xs := by
    apply List.ext_getElem (by simp)
    intro i h lt
    simp [List.getElem?_eq_getElem lt]
  rwa [source] at mapped

local notation "walk" => BodyLimits.Occurrence.visit
variable {q : Pattern} {sp : Span} {y : Expr} {n : Nat}

private theorem armCost {names : Bool} (cost : ∀ n, ByRole.Cost sp (walk n (.expr e)) 1 (role names)) :
    ByRole.Cost sp (walk n (.arm (.mk q e s))) 1 (role names) := by
  cases n with
  | zero => intro _ _ bad; contradiction
  | succ n =>
    rw [BodyLimits.Occurrence.visit]
    exact ByRole.Cost.seq ByRole.growsVisit (cost n)

/-- The checker may visit a later arm first. Cut the source walk at
that arm only after transporting its index through the permutation. -/
theorem separateAt {names : Bool} {site} (perm : xs.Perm (ls ++ Arm.mk q e site :: rs))
    (cost : ∀ n, ByRole.Cost sp (walk n (.expr e)) 1 (role names)) :
    ByRole.Cost sp (walk n (.expr (.mk (.match_ x xs) s))) 1 (role names) ∧
    (ByRole.Room sp (walk n (.expr (.mk (.match_ x xs) s))) 1 (role names) →
      (names = false → s ≠ sp) ∧ (∃ m, ByRole.Room sp (walk m (.expr e)) 1 (role names)) ∧
      ∀ {k : FocusAt names}, k.key.span = sp → Good k x ∧ Good k ls ∧ Good k rs) := by
  cases n with
  | zero =>
    constructor
    · intro _ _ bad; contradiction
    rintro ⟨_,_,bad,_⟩
    contradiction
  | succ n =>
    have rot := perm.trans List.perm_middle
    have cut := Operand.focusByRole (role := role names) (f := fun a => walk n (.arm a)) rot
      (fun _ => ByRole.growsVisit) (armCost (names := names) cost)
    rw [BodyLimits.Occurrence.visit]
    refine ⟨ByRole.Cost.seq ByRole.growsAdd (ByRole.Cost.seq ByRole.growsVisit cut.1),?_⟩
    intro room
    obtain ⟨parent,rest⟩ := room.split ByRole.growsAdd (ByRole.Cost.seq ByRole.growsVisit cut.1)
    obtain ⟨scrut,arms⟩ := rest.split ByRole.growsVisit cut.1
    obtain ⟨here,away⟩ := cut.2 arms
    refine ⟨?_,?_,?_⟩
    · rintro rfl eq
      obtain ⟨before,_,hit,apart⟩ := parent.none ByRole.growsAdd
      cases hit
      change s = sp at eq
      rw [eq] at apart
      change (pin sp :: before).count (pin sp) = before.count (pin sp) at apart
      simp at apart
    · cases n with
      | zero => obtain ⟨_,_,bad,_⟩ := here; contradiction
      | succ n =>
        rw [BodyLimits.Occurrence.visit] at here
        exact ⟨n,(here.split ByRole.growsVisit (cost n)).2⟩
    · intro k same
      subst sp
      exact ⟨child.expr (d := n) fun _ => scrut.none ByRole.growsVisit,
        fun a h => child.arm (d := n) fun _ => away a (List.mem_append_left _ h),
        fun a h => child.arm (d := n) fun _ => away a (List.mem_append_right _ h)⟩

theorem separate {site} (perm : xs.Perm (ls ++ Arm.mk q e site :: rs))
    (cost : ∀ n, Cost sp (walk n (.expr e)) 1) :
    Cost sp (walk n (.expr (.mk (.match_ x xs) s))) 1 ∧
    (Room sp (walk n (.expr (.mk (.match_ x xs) s))) 1 →
      s ≠ sp ∧ (∃ m, Room sp (walk m (.expr e)) 1) ∧
      ∀ {k : Focus}, k.key.span = sp → Good k x ∧ Good k ls ∧ Good k rs) := by
  obtain ⟨charge,cut⟩ := separateAt (names := false) (s := s) (x := x) (n := n) perm cost
  exact ⟨charge,fun room => ⟨(cut room).1 rfl,(cut room).2⟩⟩

/-- Use the very visit selected by a state transition, even when a
second source arm contains an identical expression. -/
theorem scopedWindow {site mid atLoop before inside start stop after last sv p ty ps loc}
    (first : (Check.exprAt d x none).run b = .ok (sv,mid))
    (plan : Schedule xs mid want atLoop order)
    (perm : xs.Perm (ls ++ Arm.mk q e site :: rs))
    (pre : Steps c d sv.ty atLoop ls before)
    (enter : Check.enter.run before = .ok ((),inside))
    (pat : (Check.patternAt d q sv.ty none).run inside = .ok (p,start))
    (leave : Check.leave.run stop = .ok ((),after))
    (valid : Index.State (Index.extent start) start)
    (post : Steps c d sv.ty after rs last)
    (finish : (Check.exhaustive ty ps loc).run last = .ok ((),z)) :
    Conditions.Window b z (.expr (.mk (.match_ x xs) s)) start stop (.expr e) ∧
    Conditions.PartFrame true b z (.mk (.match_ x xs) s) start stop (.expr e) := by
  have later := (Pass.Safe.leave.progress (b := true) leave).trans post.progress
  have final := (Pass.Safe.exhaustive _ _ _).progress (b := true) finish
  have input := Operand.interval first Index.Good.none
  have entry := (Pass.Safe.enter.progress (b := true) enter).trans
    (((Pass.step d).patternAt _ _ _).progress pat)
  have prior := input.progress.trans (plan.interval.1.trans (pre.progress.trans entry))
  have protect : ∀ names, Conditions.PartFrame names b z (.mk (.match_ x xs) s)
      start stop (.expr e) := by
    intro names pos cost
    have cut := fun n => separateAt (names := names) (n := n) (x := x) (s := s) perm cost
    refine ⟨fun n => (cut n).1,?_⟩
    intro n room
    obtain ⟨clear,child,away⟩ := (cut n).2 room
    refine ⟨clear,child,?_⟩
    intro k same
    obtain ⟨good,left,right⟩ := away (k := k) same
    constructor
    · intro state
      have mid := plan.intervalAt.2 (((step d).exprAt _ _ good state first).1)
      have entering := (Safe.enter (pre.safeAt left mid) enter).1
      exact ((step d).patternAt _ _ _ entering pat).1
    intro held
    have after := post.safeAt right (Safe.leave held leave).1
    exact (Safe.exhaustive _ _ _ after finish).1
  refine ⟨⟨prior,(later.trans final).during,?_,valid,?_⟩,protect true⟩
  · intro k off state
    have start := input.safe (Or.inr (fun on => (off on).elim)) state
    have unused : Good k ls := by
      intro a _; cases a; exact Or.inr (fun on => (off on).elim)
    have entering := (Safe.enter (pre.safe unused (plan.interval.2 start)) enter).1
    exact ((step d).patternAt _ _ _ entering pat).1
  intro y cost
  obtain ⟨whole,cut⟩ := protect false (pos := y.sp) cost
  refine ⟨whole,?_,fun n room => (cut n room).2⟩
  intro parent eq
  cases eq
  exact fun n room => (cut n room).1 rfl
/-- Isolate this arm in one checker pass, retaining the state on
both sides of its body. A second pass can choose a different seed. -/
theorem enteredFramed {site}
    (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) want).run b = .ok (v,z))
    (initial : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) want)
    (unit : b.cur = c.unit) (tables : Pass.Tables z c.st)
    (hit : Arm.mk q e site ∈ xs) :
    ∃ a u d w v, Conditions.Window b z (.expr (.mk (.match_ x xs) s)) a u (.expr e) ∧
      (Check.exprAt d e w).run a = .ok (v,u) ∧ Index.Good (Index.extent a) w ∧
      Conditions.PartFrame true b z (.mk (.match_ x xs) s) a u (.expr e) := by
  obtain ⟨_,_,_,_,first,_,plan,once,all,⟨_,steps,_,_,_,finish⟩,_⟩ :=
    ordered run initial dest unit tables
  have perm := permuted once all
  obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp (perm.mem_iff.mp hit)
  rw [eq] at steps perm
  obtain ⟨_,_,pre,arm,post⟩ := steps.select
  cases arm with
  | @arm _ start stop _ _ _ _ _ _ _ enter pat body leave valid expected _ =>
    obtain ⟨window,protect⟩ := scopedWindow (s := s) first plan perm pre enter pat leave valid post finish
    exact ⟨_,_,_,_,_,window,body,expected,protect⟩

theorem entered {site}
    (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) want).run b = .ok (v,z))
    (initial : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) want)
    (unit : b.cur = c.unit) (tables : Pass.Tables z c.st)
    (hit : Arm.mk q e site ∈ xs) :
    Conditions.Entered b z (.expr (.mk (.match_ x xs) s)) e := by
  obtain ⟨_,_,_,_,_,part,body,good,_⟩ := enteredFramed run initial dest unit tables hit
  exact ⟨_,_,_,_,_,part,body,good⟩

/-- The selected body inherits the recording guarantee of the whole
match, including occurrences arbitrarily far below the arm root. -/
theorem recorded {site} (ok : ValueRecording c (.mk (.match_ x xs) s))
    (hit : Arm.mk q e site ∈ xs) : ValueRecording c e := by
  obtain ⟨d,b,w,_,z,run,dest,reg⟩ := Operand.Region.body ok
  exact (entered (c := c) run reg.valid dest reg.home reg.tables.toTables hit).fromBody reg

end ValueArms
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
