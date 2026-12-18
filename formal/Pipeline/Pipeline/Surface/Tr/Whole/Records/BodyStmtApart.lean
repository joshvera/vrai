import Pipeline.Surface.Tr.Whole.Records.BodyStmtSilent
import Pipeline.Surface.Tr.Whole.Records.BodyStmtSites
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutBounds

/-! F0019, #440. Trace a specialized function resolution backwards
through checker operations whose source omits its resolution key. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun bindResult)
open BodyLimits.Occurrence
open Calls

structure Slot where
  key : String
  unit : Nat
  sp : Span
  fn : String

def Slot.hit (r : Slot) (s : St) :=
  s.monoRes.get? (r.key,r.unit,r.sp.lo,r.sp.hi) = some (.fn r.fn)

variable {α β : Type} {r : Slot} {d n : Nat}

def Safe (r : Slot) (f : M α) :=
  ∀ ⦃s t a⦄, f.run s = .ok (a,t) → r.hit t → r.hit s

theorem quiet {f : M α} (q : Setup.Quiet f) : Safe r f := by
  intro s t a run hit
  unfold Slot.hit at hit
  rw [q run] at hit
  exact hit

theorem seq {x : M α} {f : α → M β}
    (h : Safe r x) (k : ∀ a, Safe r (f a)) : Safe r (x >>= f) := by
  intro s t b run hit
  obtain ⟨a,u,left,right⟩ := bindRun run
  exact h left (k a right hit)

theorem ret {a : α} : Safe r (pure a) := by intro s t a h; cases h; exact id
theorem getState : Safe r (get : M St) := by intro s t a h; cases h; exact id
theorem failure {e : Check.Diag} : Safe r (throw e : M α) := by intro s t a h; contradiction

theorem branch {p : Prop} [Decidable p] {f g : M α} (l : Safe r f) (h : Safe r g) :
    Safe r (if p then f else g) := by split <;> assumption

theorem listMap {xs : List α} {f : α → M β}
    (h : ∀ x ∈ xs, Safe r (f x)) : Safe r (xs.mapM f) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact ret
  | cons x xs ih =>
    rw [List.mapM_cons]
    obtain ⟨l,u⟩ := List.forall_mem_cons.mp h
    exact seq l fun _ => seq (ih u) fun _ => ret

theorem body {f : M α} {x} (h : Safe r f) : Safe r (Check.withBody x f) := by
  intro s t a run hit
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  exact h (s := {s with body := x}) (BodyHistory.Pass.uncatch good (fun _ => ⟨_,rfl⟩)) hit

def Clear (sp : Span) (x : Node) :=
  ∃ n, Sites.AtMost (Sites.resolution sp) (visit n x) 0

/-- Restrict recursive expression checks to the fuel already covered by
the induction. The occurrence walk has an independent depth. -/
def Values (r : Slot) (limit : Nat) :=
  ∀ d, d ≤ limit → ∀ e w, Clear r.sp (.expr e) → Safe r (Check.exprAt d e w)

theorem Values.down {m} (v : Values r d) (h : m ≤ d) : Values r m :=
  fun _ le => v _ (Nat.le_trans le h)

theorem Values.prev (v : Values r (d+1)) : Values r d := v.down (Nat.le_succ _)

theorem Values.here (v : Values r d) : ∀ e w, Clear r.sp (.expr e) → Safe r (Check.exprAt d e w) :=
  v _ (Nat.le_refl _)

theorem endpoint {x dec} (v : Values r d) (clear : Clear r.sp (.expr x)) :
    Safe r (Check.boundConstAt d x dec) := by
  intro s t key run hit
  cases d with
  | zero => rw [Check.boundConstAt.eq_def] at run; contradiction
  | succ d =>
    obtain ⟨_,z,name,check,write⟩ := BodyLayout.endpointWrite run
    apply body (v.prev.here _ _ clear) check
    unfold Check.recordBound at write
    dsimp only at write
    repeat' first | split at write | contradiction | (cases write; exact hit)

private theorem emptyTuple (d) : Safe r (Check.tyAt d default) := by
  cases d with
  | zero => rw [Check.tyAt.eq_def]; exact failure
  | succ d =>
    change Safe r (Check.tyAt (d+1) (.mk (.tuple []) _))
    rw [Check.tyAt.eq_def]
    exact seq ret fun _ => ret

theorem eachStep {xs : List α} {init : β} {f : α → β → M (ForInStep β)}
    (h : ∀ a ∈ xs, ∀ c, Safe r (f a c)) : Safe r (forIn xs init f) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret
  | cons a xs ih =>
    rw [List.forIn_cons]
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp h
    apply seq (first _)
    intro next; cases next
    · exact ret
    · exact ih rest

theorem attempt {f : M α} {g : Check.Diag → M α} (x : Safe r f)
    (y : ∀ d, Safe r (g d)) : Safe r (tryCatch f g) := by
  intro s t a run
  change tryCatch (f.run s) (fun d => (g d).run s) = _ at run
  cases eq : f.run s with
  | error d => rw [eq] at run; exact y d run
  | ok p => cases p; rw [eq] at run; cases run; exact x eq

theorem changeState {f : St → St} (keep : ∀ s, (f s).monoRes = s.monoRes) :
    Safe r (modify f : M Unit) := by
  intro s t a run hit
  cases run
  unfold Slot.hit at hit
  rw [keep] at hit
  exact hit

/- Follow only the outer checker operation. In particular, leave cache keys
and the names in diagnostics opaque when splitting checker branches. -/
open Lean Meta Elab Tactic in
private partial def safeCheck (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then
    let (_,g) ← g.intro1
    return ← safeCheck g
  unless t.isAppOf ``Safe do throwError "unexpected checker goal {t}"
  let mut e := t.appArg!.headBeta.consumeMData
  while e.isLet do e := (e.letBody!.instantiate1 e.letValue!).headBeta.consumeMData
  let g ← if e == t.appArg! then pure g else g.change (mkApp t.appFn! e)
  if (← matchMatcherApp? e).isSome then
    for m in ← Split.splitMatch g e do safeCheck m
    return
  if e.isAppOf ``List.mapM then
    if let some _ ← observing? (withReducible g.assumption) then return
  -- The conditional checker records types with a get followed by a set.
  -- Keep the read state in scope until the update has been checked.
  if e.isAppOf ``Bind.bind && e.appFn!.appArg!.isAppOf ``MonadState.get &&
      (e.appArg!.find? (·.isAppOf ``MonadStateOf.set)).isSome then
    let saved ← getGoals
    if let some _ ← observing? (do
      setGoals [g]
      evalTactic (← `(tactic| solve
        | intro s t a run hit
          obtain ⟨_,_,read,run⟩ := BodyHistory.bindRun run
          cases read
          repeat' first | solve | cases run; exact hit
                        | split at run))
      unless (← getGoals).isEmpty do throwError "state update"
      setGoals saved) then return
  if e.isAppOf ``modify then
    let [h] ← g.applyConst ``changeState | throwError "expected state update"
    let (_,h) ← h.intro1
    return ← h.refl
  let rule := match e.getAppFn.constName? with
    | some ``Bind.bind => ``seq
    | some ``Pure.pure => ``ret
    | some ``MonadState.get => ``getState
    | some ``ite => ``branch
    | some ``List.mapM => ``listMap
    | some ``ForIn.forIn => ``eachStep
    | some ``MonadExcept.tryCatch => ``attempt
    | some ``Check.showTy => ``Setup.displayQuiet
    | some ``Check.bad | some ``Check.err | some ``MonadExcept.throw => ``failure
    | some ``Check.scopedPath => ``Setup.scopePath
    | some ``Check.qualify => ``Setup.qualify
    | some ``Check.typeNamedAt => ``Setup.alias
    | some ``Check.namedTypeAt => ``Setup.named
    | some ``Check.resultTy => ``Setup.result
    | some ``Check.instTysAt => ``Setup.instantiate
    | some (.str _ name) => ``Safe ++ name.toName
    | _ => .anonymous
  if rule.isAnonymous || !(← getEnv).contains rule || (← Term.getDeclName?) == some rule then
    for x in ← getLCtx do
      if (← instantiateMVars x.type).getForallBody.isAppOf ``Safe then
        if x.kind == .auxDecl then continue
        if let some _ ← observing? (do
          -- Splitting a positional built-in exposes a concrete argument list.
          -- Solve list-shape equations before the parameters they determine.
          -- The checker and the local proof can elaborate the same
          -- match expression with different generated matcher names.
          let sub ← if e.isAppOf ``Check.exprAt then g.apply x.toExpr
            else withReducible (g.apply x.toExpr)
          for m in sub do
            unless ← m.isAssigned do
              if (← observing? m.refl).isNone then withReducible m.assumption
          pure ()) then return
    throwError "missing resolution rule for {e}\n{g}"
  if rule.getPrefix == (``Setup.result).getPrefix then
    let [m] ← g.applyConst ``quiet | throwError "expected one setup operation"
    let [] ← m.applyConst rule | throwError "unresolved setup"
    return
  for m in ← g.applyConst rule do safeCheck m

open Lean Elab Tactic in
elab "check_apart" : tactic => do
  safeCheck (← getMainGoal)
  replaceMainGoal []

theorem generic {key sp} {args : List TypeExpr}
    (items : ∀ t ∈ args, ∀ j ≤ d, Safe r (Check.tyAt j t)) :
    Safe r (Check.instGenericAt d key args sp) := by
  cases d with
  | zero => rw [Check.instGenericAt.eq_def]; exact failure
  | succ d =>
    have all : Safe r (args.mapM (Check.tyAt d)) := listMap fun x m => items x m _ (Nat.le_succ _)
    rw [Check.instGenericAt.eq_def]
    dsimp only
    check_apart

private theorem path {p sp} {args : List TypeExpr}
    (items : ∀ t ∈ args, ∀ j ≤ d, Safe r (Check.tyAt j t)) :
    Safe r (Check.tyAt (d+1) (.mk (.path p args) sp)) := by
  have head : Safe r (Check.tyAt d args.head!) := by
    cases args
    · exact emptyTuple _
    · exact items _ (.head _) _ (Nat.le_refl _)
  have index : ∀ i : Nat, Safe r (Check.tyAt d args[i]!) := by
    intro i
    rw [getElem!_def]
    cases h : args[i]? with
    | none => exact emptyTuple _
    | some t => exact items _ (List.mem_of_getElem? h) _ (Nat.le_refl _)
  have inst : ∀ key, Safe r (Check.instGenericAt d key args sp) := fun _ => generic items
  rw [Check.tyAt.eq_def]
  dsimp only
  check_apart

theorem ty {x} (values : Values r d)
    (room : Sites.AtMost (Sites.resolution r.sp) (visit n (.ty x)) 0) :
    Safe r (Check.tyAt d x) := by
  induction n generalizing d x with
  | zero => obtain ⟨_,_,h,_⟩ := room; contradiction
  | succ n ih =>
    cases d with
    | zero => rw [Check.tyAt.eq_def]; exact failure
    | succ d =>
      obtain ⟨kind,sp⟩ := x
      cases kind with
      | tuple ts =>
        rw [visit.eq_def] at room
        dsimp only at room
        rw [Check.tyAt.eq_def]
        exact seq (listMap fun x m => ih values.prev (room.each (fun _ => Sites.node) x m)) fun _ => ret
      | fnType => rw [Check.tyAt.eq_def]; exact failure
      | anyTrait =>
        rw [Check.tyAt.eq_def]
        dsimp only
        check_apart
      | range lo hi incl =>
        rw [visit.eq_def] at room
        dsimp only at room
        obtain ⟨l,h⟩ := room.split Sites.node Sites.node
        rw [Check.tyAt.eq_def]
        exact seq (endpoint values.prev ⟨_,l⟩) fun _ => seq (endpoint values.prev ⟨_,h⟩) fun _ => ret
      | path p ts =>
        rw [visit.eq_def] at room
        dsimp only at room
        exact path fun x m _ le => ih (values.prev.down le) (room.each (fun _ => Sites.node) x m)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
