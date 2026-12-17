import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartTail

/-! F0019, #440. Trace a putative write to a value body with strictly
less fuel than its outer check. Constant types run in declaration scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
variable {r : Slot} {d : Nat}

theorem Safe.unit : Safe r Check.unit := by unfold Check.unit; check_apart
theorem Safe.q name : Safe r (Check.q name) := by unfold Check.q; check_apart
theorem Safe.lookup name : Safe r (Check.lookup name) := by unfold Check.lookup; check_apart
theorem Safe.usedCtor name : Safe r (Check.usedCtor name) := by unfold Check.usedCtor; check_apart
theorem Safe.usedCtorPath p : Safe r (Check.usedCtorPath p) := by unfold Check.usedCtorPath; check_apart

theorem Safe.needsContextAt (d e) : Safe r (Check.needsContextAt d e) := by
  induction d generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> check_apart

theorem Safe.needsContext e : Safe r (Check.needsContext e) := Safe.needsContextAt _ _

theorem Safe.scalarType? name : Safe r (Check.scalarType? name) := by
  unfold Check.scalarType?
  check_apart

theorem Safe.derivedField owner name : Safe r (Check.derivedField owner name) := by
  unfold Check.derivedField
  check_apart

theorem Safe.constTyAt (d key sp) : Safe r (Check.constTyAt d key sp) := by
  cases d with
  | zero => rw [Check.constTyAt.eq_def]; exact failure
  | succ d =>
    have home : ∀ i x, Safe r (Check.inDeclaration i [] (Check.tyAt d x)) :=
      fun _ _ => quiet (Calls.Setup.declaration ((Log.step d).tyAt _))
    rw [Check.constTyAt.eq_def]
    dsimp only
    check_apart

theorem Safe.pathExprAt (d p w) : Safe r (Check.pathExprAt d p w) := by
  have localName : ∀ sp name, Safe r (Check.noteRes sp (.local_ name)) :=
    fun _ _ => note (.inr (by intro h; contradiction))
  have constant : ∀ sp key, Safe r (Check.noteRes sp (.const key)) :=
    fun _ _ => note (.inr (by intro h; contradiction))
  have atom : ∀ sp t i, Safe r (Check.noteRes sp (.atom t i)) :=
    fun _ _ _ => note (.inr (by intro h; contradiction))
  have ctor : ∀ sp t i, Safe r (Check.noteRes sp (.ctor t i)) :=
    fun _ _ _ => note (.inr (by intro h; contradiction))
  cases d <;> rw [Check.pathExprAt.eq_def] <;> dsimp only <;> check_apart

theorem innerTables {s t m : St} {x want v raw}
    (body : (Check.exprBodyAt d x want).run s = .ok (raw,m))
    (inner : (Check.exprInnerAt (d+1) x want).run s = .ok (v,t)) :
    t.resAt = m.resAt ∧ t.monoRes = m.monoRes := by
  rw [Check.exprInnerAt,StateT.run_bind,body,BodyHistory.okBind] at inner
  cases mono : m.inMono <;> cases syn : m.synthetic <;> cases recFlag : m.record
  all_goals
    repeat' first
      | solve | cases inner <;> exact ⟨rfl,rfl⟩
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,recFlag,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at inner
      | split at inner

theorem inner {e w} (safe : Safe r (Check.exprBodyAt d e w)) :
    Safe r (Check.exprInnerAt (d+1) e w) := by
  intro s t v run hit
  have step := run
  rw [Check.exprInnerAt.eq_def] at step
  obtain ⟨_,_,check,_⟩ := bindRun step
  apply safe check
  unfold Slot.hit at hit
  rw [(innerTables check run).2] at hit
  exact hit

open BodyLimits.Occurrence Sites

theorem Safe.findM? {α : Type} {xs : List α} {f : α → M Bool}
    (h : ∀ x, Safe r (f x)) : Safe r (xs.findM? f) := by
  induction xs with
  | nil => exact ret
  | cons x xs ih =>
    rw [List.findM?]
    apply seq (h _)
    intro c
    cases c
    · exact ih
    · exact ret

theorem defaultClear (sp) : Clear sp (.expr default) := by
  refine ⟨1,[],[(.expression,0,0)],rfl,?_⟩
  simp [resolution]

theorem sameType {xs : List Expr} (values : Values r d)
    (items : ∀ x ∈ xs, Clear r.sp (.expr x)) (w) : Safe r (Check.sameTypeAt d xs w) := by
  cases d with
  | zero => rw [Check.sameTypeAt.eq_def]; exact failure
  | succ d =>
    have check : ∀ i : Nat, ∀ w, Safe r (Check.exprAt d xs[i]! w) := by
      intro i w
      apply values.prev.here
      rw [getElem!_def]
      cases h : xs[i]? with
      | none => exact defaultClear _
      | some x => exact items _ (List.mem_of_getElem? h)
    rw [Check.sameTypeAt.eq_def]
    dsimp only
    check_apart

private def pairSites (n : Nat) (p : Expr × Expr) : Collect := do
  visit n (.expr p.1)
  visit n (.expr p.2)

theorem mapParts {sp xs loc} (h : Clear sp (.expr (.mk (.map xs) loc))) :
    ∀ p ∈ xs, Clear sp (.expr p.1) ∧ Clear sp (.expr p.2) := by
  obtain ⟨n,h⟩ := h
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    rw [visit.eq_def] at h
    dsimp only at h
    rw [BodyHistory.Slots.loop (g := pairSites n) (by
      rintro ⟨x,y⟩; simp only [pairSites,bind_assoc])] at h
    have pair : ∀ p, Grows (resolution sp) (pairSites n p) := fun _ => AtLeast.seq node node
    have last : Grows (resolution sp) (pure ()) := by intro _ _ h; cases h; exact Nat.le_refl _
    have parts := ((h.split mark (AtLeast.seq (many pair) last)).2.split (many pair) last).1.each pair
    intro p m
    have one := parts p m
    unfold pairSites at one
    obtain ⟨a,b⟩ := one.split node node
    exact ⟨⟨n,a⟩,⟨n,b⟩⟩

def Remaining : ExprKind → Prop
  | .mapOf .. | .struct .. | .call .. | .method ..
  | .binary .. | .if_ .. | .match_ .. | .guardedMatch .. => True
  | _ => False

private theorem genericAt {args} (values : Values r d)
    (items : ∀ t ∈ args, Clear r.sp (.ty t)) (key pos) :
    Safe r (Check.instGenericAt d key args pos) := by
  apply generic
  intro x m j le
  obtain ⟨_,h⟩ := items x m
  exact ty (values.down le) h

set_option maxHeartbeats 1500000 in
theorem simple {e : Expr} {w} (values : Values r d)
    (room : Clear r.sp (.expr e)) (done : ¬ Remaining e.k) :
    Safe r (Check.exprBodyAt (d+1) e w) := by
  obtain ⟨kind,pos⟩ := e
  cases kind
  all_goals try exact False.elim (done trivial)
  case genericPath p ts mem =>
    obtain ⟨ne,items⟩ := genericParts room
    have instantiate := genericAt values items
    have write : ∀ res, Safe r (Check.noteRes p.span res) := fun _ => note (.inl ne)
    rw [Check.exprBodyAt.eq_def]
    dsimp only [Expr.k]
    check_apart
  case map xs =>
    have pairs := mapParts room
    rw [Check.exprBodyAt.eq_def]
    dsimp only [Expr.k]
    apply seq
    · apply eachStep
      rintro ⟨x,y⟩ mem c
      obtain ⟨a,b⟩ := pairs _ mem
      dsimp only
      apply seq (values.here x _ a)
      intro v
      exact seq (values.here y _ b) fun _ => ret
    · intro u
      check_apart
  case block b =>
    rw [Check.exprBodyAt.eq_def]
    exact valueBlock values (clearBlock room rfl)
  case any bs body =>
    cases bs <;> rw [Check.exprBodyAt.eq_def] <;> exact failure
  all_goals
    obtain ⟨n,h⟩ := room
    cases n
    · obtain ⟨_,_,bad,_⟩ := h; contradiction
    rw [visit.eq_def] at h
    try dsimp only at h
    rw [Check.exprBodyAt.eq_def]
    dsimp only [Expr.k]
  case set.succ xs n | seq.succ xs n =>
    have items := (h.split mark (many fun _ => node)).2.each (fun _ => node)
    have check := sameType (xs := xs) values (fun _ mem => ⟨n,items _ mem⟩)
    check_apart
  case tuple.succ xs n =>
    have items := (h.split mark (many fun _ => node)).2.each (fun _ => node)
    apply seq _ (fun _ => ret)
    apply listMap
    rintro ⟨x,w⟩ mem
    exact values.here x w ⟨n,items _ (List.of_mem_zip mem).1⟩
  case field.succ x f n =>
    obtain ⟨l,u⟩ := (h.split mark (AtLeast.seq node mark)).2.split node mark
    have write : ∀ res, Safe r (Check.noteRes f.span res) := fun _ => note (.inl (different u))
    apply seq (values.here x none ⟨n,l⟩)
    intro v
    check_apart
  case component.succ x i loc n | unary.succ op x n =>
    have child : ∀ w, Safe r (Check.exprAt d x w) := fun _ => values.here x _ ⟨n,(h.split mark node).2⟩
    check_apart
  case index.succ x y n | range.succ x y _ n =>
    obtain ⟨l,u⟩ := (h.split mark (AtLeast.seq node node)).2.split node node
    have left : ∀ w, Safe r (Check.exprAt d x w) := fun _ => values.here x _ ⟨n,l⟩
    have right : ∀ w, Safe r (Check.exprAt d y w) := fun _ => values.here y _ ⟨n,u⟩
    check_apart
  case quant.succ q bs b n =>
    obtain ⟨l,u⟩ := (h.split mark (AtLeast.seq (many fun _ => node) node)).2.split
      (many fun _ => node) node
    have domains : ∀ flag, Safe r (Check.bindersAt d bs flag) := fun _ =>
      binders values fun _ m => ⟨n,l.each (fun _ => node) _ m⟩
    have block : ∀ w, Safe r (Check.blockAt d b w) := fun _ => valueBlock values ⟨n,u⟩
    cases q <;> dsimp only <;> check_apart
  case setOf.succ x bs guard n | seqOf.succ x bs guard n =>
    have rest := (h.split mark (AtLeast.seq node
      (AtLeast.seq (many fun _ => node) (optional fun _ => node)))).2
    obtain ⟨l,tail⟩ := rest.split node (AtLeast.seq (many fun _ => node) (optional fun _ => node))
    obtain ⟨dom,filter⟩ := tail.split (many fun _ => node) (optional fun _ => node)
    have domains : ∀ flag, Safe r (Check.bindersAt d bs flag) := fun _ =>
      binders values fun _ m => ⟨n,dom.each (fun _ => node) _ m⟩
    have child : ∀ w, Safe r (Check.exprAt d x w) := fun _ => values.here x _ ⟨n,l⟩
    cases guard with
    | none => dsimp only; check_apart
    | some g =>
      have test := values.here g (some .bool) ⟨n,filter⟩
      dsimp only
      check_apart
  all_goals check_apart

def Bodies (r : Slot) (limit : Nat) :=
  ∀ d, d < limit → ∀ e w, Clear r.sp (.expr e) → Safe r (Check.exprBodyAt d e w)

def BodyWrite (r : Slot) : Prop :=
  ∃ x d w a raw b, Clear r.sp (.expr x) ∧ Values r d ∧ Bodies r (d+1) ∧ Remaining x.k ∧
    (Check.exprBodyAt (d+1) x w).run a = .ok (raw,b) ∧ ¬ r.hit a ∧ r.hit b

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
