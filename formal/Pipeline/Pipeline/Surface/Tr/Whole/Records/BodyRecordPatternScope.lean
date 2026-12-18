import Pipeline.Surface.Tr.Whole.Records.BodyRecordAlternatives
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueArms
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPathScope

/-! F0019, #440. A checked pattern can prepend locals only to the
current scope. Leaving the arm removes precisely that scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory (bindRun bindResult)
open BodyHistory.Pass (uncatch)

variable {α β : Type} {a z : St} {d : Nat}

private abbrev Locals := List (String × Check.Ty × Check.Opaque)

private def Binds (f : M α) : Prop :=
  ∀ {a x z} {sc : Locals} {rest}, f.run a = .ok (x,z) → a.body.scopes = sc :: rest →
    ∃ added : Locals, z.body = { a.body with scopes := (added ++ sc) :: rest } ∧
      z.within = a.within

private theorem Binds.keeps {f : M α} (keep : KeepsScope f) : Binds f := by
  intro a x z sc rest run start
  refine ⟨[],?_,(keep run).2⟩
  rw [(keep run).1,List.nil_append,← start]

private theorem Binds.bind {f : M α} {g : α → M β} (one : Binds f) (next : ∀ x, Binds (g x)) :
    Binds (f >>= g) := by
  intro a y z sc rest run start
  obtain ⟨x,m,first,second⟩ := bindRun run
  obtain ⟨xs,head,owner⟩ := one first start
  obtain ⟨ys,tail,within⟩ := next x second (sc := xs ++ sc) (rest := rest) (by rw [head])
  exact ⟨ys ++ xs,by rw [tail,head,List.append_assoc],within.trans owner⟩

private theorem Binds.ret {x : α} : Binds (Pure.pure x) :=
  Binds.keeps (by intro a x z h; cases h; exact ⟨rfl,rfl⟩)

private theorem Binds.map {f : α → M β} {xs : List α} (one : ∀ x, Binds (f x)) :
    Binds (xs.mapM f) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact Binds.ret
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact Binds.bind (one x) (fun _ => Binds.bind ih (fun _ => Binds.ret))

private theorem Binds.loop {f : α → β → M (ForInStep β)} {xs : List α} {init : β}
    (one : ∀ x y, Binds (f x y)) : Binds (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact Binds.keeps (by intro a x z h; cases h; exact ⟨rfl,rfl⟩)
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Binds.bind (one x init)
    intro step
    cases step with
    | done => exact Binds.keeps (by intro a x z h; cases h; exact ⟨rfl,rfl⟩)
    | yield => exact ih

private theorem Binds.scope {f : M α} (inside : Binds f) : KeepsScope (Check.scope f) := by
  intro a x z run
  simp only [Check.scope,Check.enter,Check.leave,StateT.run_bind,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,checked,last⟩ := bindResult run
  cases last
  have inner := uncatch checked (fun _ => ⟨_,rfl⟩)
  obtain ⟨added,body,owner⟩ := inside inner (sc := []) (rest := a.body.scopes) rfl
  exact ⟨by simp only [body,List.tail_cons],owner⟩

private theorem Binds.name {key t plain} : Binds (Check.bind key t plain) := by
  intro a x z sc rest run start
  cases run
  exact ⟨[(key,t,plain)],by simp only [start,List.cons_append,List.nil_append],rfl⟩

private theorem Binds.probe {p w} :
    Binds (tryCatch (Check.resolveCtorAt d p w) fun _ => Pure.pure none) := by
  apply Binds.keeps
  intro a x z run
  change tryCatch ((Check.resolveCtorAt d p w).run a) (fun _ => Except.ok (none,a)) = _ at run
  cases h : (Check.resolveCtorAt d p w).run a with
  | error _ => rw [h] at run; cases run; exact ⟨rfl,rfl⟩
  | ok result => rw [h] at run; cases run; exact resolverScope h

private theorem Binds.showQ {t} : Binds (Check.showQ t) := by
  unfold Check.showQ
  apply Binds.bind (Binds.keeps (showScope _))
  intro x
  exact Binds.keeps (by intro a x z h; cases h; exact ⟨rfl,rfl⟩)

private theorem Binds.get : Binds (MonadState.get : M St) :=
  Binds.keeps (by intro a x z h; cases h; exact ⟨rfl,rfl⟩)

private theorem Binds.defOf {i} : Binds (Check.defOf i) :=
  Binds.keeps (by intro a x z h; cases h; exact ⟨rfl,rfl⟩)

private theorem Binds.observe {s t role} :
    Binds (modify fun a : St => { a with patternRoles := a.observePattern s t role }) :=
  Binds.keeps (by intro a x z h; cases h; exact ⟨rfl,rfl⟩)

private theorem Binds.err {sp msg} : Binds (Check.err (α := α) sp msg) := by
  intro a v z sc rest h; contradiction

private theorem Binds.bad {sp msg} : Binds (Check.bad sp msg) := by
  intro a v z sc rest h; contradiction

private theorem Binds.cond {p : Prop} [Decidable p] {f g : M α}
    (left : Binds f) (right : Binds g) : Binds (if p then f else g) := by
  split <;> assumption

local macro "pattern_scope" : tactic => `(tactic|
  with_reducible repeat' first
    | exact Binds.ret
    | exact Binds.err
    | exact Binds.bad
    | apply Binds.cond
    | exact Binds.get
    | exact Binds.observe
    | exact Binds.defOf
    | exact Binds.name
    | exact Binds.probe
    | exact Binds.showQ
    | exact Binds.keeps (showScope _)
    | exact Binds.keeps scopeVariants
    | exact Binds.keeps qualifyScope
    | exact Binds.keeps resolverScope
    | apply Binds.map; intro pair; cases pair
    | apply Binds.loop; intro item acc; try cases item
    | refine Binds.bind ?_ (fun x => ?_)
    | refine Binds.keeps (Binds.scope ?_)
    | split)

set_option maxHeartbeats 1000000 in
private theorem Binds.struct {i fs p fields rest sp} :
    Binds (Check.structPattern i fs p fields rest sp) := by
  unfold Check.structPattern
  dsimp only
  pattern_scope

set_option maxHeartbeats 1600000 in
private theorem patternBinds (d : Nat) (p : Pattern) (t : Check.Ty) (bound) :
    Binds (Check.patternAt d p t bound) := by
  induction d generalizing p t bound with
  | zero => intro a v z sc rest run; rw [Check.patternAt] at run; contradiction
  | succ d ih =>
    obtain ⟨kind,s⟩ := p
    rw [Check.patternAt.eq_def]
    cases kind <;> dsimp only
    all_goals pattern_scope
    all_goals first
      | exact ih _ _ _
      | exact Binds.struct
      | unfold Check.bvWant; pattern_scope
      | unfold Check.expectTy; pattern_scope
      | unfold Check.structFields; pattern_scope

/-- The actual pattern result can extend the current locals only at
the front. In particular all shadowed names survive in their order. -/
theorem patternBindings {p t bound pat sc rest}
    (checked : (Check.patternAt d p t bound).run a = .ok (pat,z))
    (start : a.body.scopes = sc :: rest) :
    ∃ added, z.body = { a.body with scopes := (added ++ sc) :: rest } ∧
      z.within = a.within :=
  patternBinds d p t bound checked start

private theorem leaveAfterPattern {b m y : St} {p t bound pat}
    (enter : Check.enter.run b = .ok ((),a))
    (checked : (Check.patternAt d p t bound).run a = .ok (pat,m))
    (keep : y.body = m.body ∧ y.within = m.within)
    (leave : Check.leave.run y = .ok ((),z)) :
    z.body = b.body ∧ z.within = b.within := by
  cases enter
  obtain ⟨added,pattern,owner⟩ := patternBindings checked (sc := []) (rest := b.body.scopes) rfl
  cases leave
  exact ⟨by simp only [keep.1,pattern,List.tail_cons],keep.2.trans owner⟩

/-- A later alternative might populate a cache. It must still return
to the first alternative's exports, including for nested patterns. -/
theorem AlternativeRuns.scope {t names ps results}
    (runs : AlternativeRuns d t names a ps results z) :
    z.body = a.body ∧ z.within = a.within := by
  induction runs with
  | done => exact ⟨rfl,rfl⟩
  | cons enter check _ leave _ ih =>
    have back := leaveAfterPattern enter check ⟨rfl,rfl⟩ leave
    exact ⟨ih.1.trans back.1,ih.2.trans back.2⟩

/-- Temporary bindings disappear, even when later alternatives record new roles. -/
theorem AlternativeRuns.restore {t names ps results}
    (runs : AlternativeRuns d t names a ps results z) :
    z.body.scopes = a.body.scopes := by rw [runs.scope.1]

/-- Compare reads at the checked alternative with reads after the entire suffix.
Only the head requires the product lookup proof. -/
theorem AlternativeRuns.bodyReads {initial b : St} {c : Cx} {p t rest pat results}
    (empty : top initial = [])
    (runs : AlternativeRuns d t (exported initial b) b (p::rest) (pat::results) z)
    (sites : ∀ a, Check.enter.run b = .ok ((),a) → ProductSites c d a p t) :
    ∃ a u, Check.enter.run b = .ok ((),a) ∧
      (Check.patternAt d p t (some (exported initial b))).run a = .ok (pat,u) ∧
      u.body.scopes.tail = z.body.scopes ∧
      ∀ key, (BodyBindings.visible u key).map Prod.fst =
        (BodyBindings.visible z key).map Prod.fst := by
  obtain ⟨a,u,enter,check,_,_,back,agree⟩ := runs.product sites
  refine ⟨a,u,enter,check,back.trans runs.restore.symm,?_⟩
  unfold exported at agree
  simp only [empty,List.length_nil,Nat.sub_zero,List.take_length] at agree
  unfold BodyBindings.visible
  rw [runs.restore,← back]
  apply leaveLookup
  rw [back]
  exact agree

/-- Restore the caller through the actual sequence of pattern and
body checks, even when the first inferred arm is out of source order. -/
theorem ValueRuns.scope {xs t w order rows}
    (runs : ValueRuns d xs t a w order rows z)
    (bodies : ∀ {i : Nat} {p body pos}, xs[i]? = some (.mk p body pos) →
      ∀ target, KeepsScope (Check.exprAt d body target)) :
    z.body = a.body ∧ z.within = a.within := by
  induction runs with
  | done => exact ⟨rfl,rfl⟩
  | cons source enter check child leave _ ih =>
    have back := leaveAfterPattern enter check (bodies source _ child) leave
    exact ⟨ih.1.trans back.1,ih.2.trans back.2⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
