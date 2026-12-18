import Pipeline.Surface.Tr.Whole.Records.CheckerExpr
import Pipeline.Surface.Tr.Whole.Records.BodyVisits

/-! F0019, #440. The checker effect for an expression includes two lexical
components outside Pass.Effect. A binder can change the innermost scope.
The surrounding expression must restore the body and recording context. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Lexical
open _root_.Surface
open _root_.Surface.Check (St M Diag)
open BodyHistory (bindRun bindResult)

variable {α β : Type} {b : Bool} {r s t : St} {f : M α} {k : α → M β}

/-- At a binding site, observe the body that leaving the current scope
would expose. All other calls preserve the complete body. -/
def view (binding : Bool) (body : Check.Body) : Check.Body :=
  if binding then { body with scopes := body.scopes.tail } else body

/-- Declaration checks can temporarily leave an instance or a
synthetic copy. The owner alone does not determine the write table. -/
def recording (s : St) := (s.within,s.inMono,s.synthetic)

def Same (binding : Bool) (s t : St) : Prop :=
  view binding t.body = view binding s.body ∧ recording t = recording s

theorem Same.trans {u} (a : Same b s t) (d : Same b t u) : Same b s u :=
  ⟨d.1.trans a.1,d.2.trans a.2⟩

/-- Keep a reference state through a sequence. This also covers a
`set` that starts from a snapshot obtained by an earlier `get`. -/
def Keeps (p : St → Prop) (f : M α) : Prop :=
  ∀ ⦃s⦄, p s → ∀ ⦃v t⦄, f.run s = .ok (v,t) → p t

abbrev From (b : Bool) (r : St) (f : M α) := Keeps (Same b r) f

def Safe (f : M α) := ∀ b r, From b r f

theorem Safe.run {a} (h : Safe f) (eq : f.run s = .ok (a,t)) :
    t.body = s.body ∧ t.within = s.within :=
  let same := h false s ⟨rfl,rfl⟩ eq
  ⟨same.1,congrArg Prod.fst same.2⟩

section
variable {p : St → Prop}

theorem seq (x : Keeps p f) (y : ∀ a, Keeps p (k a)) : Keeps p (f >>= k) := by
  intro s pre a t ok
  obtain ⟨v,z,hx,hy⟩ := bindRun ok
  exact y v (x pre hx) hy

theorem read {k : St → M α} (y : ∀ s, p s → Keeps p (k s)) :
    Keeps p (get >>= k) := by
  intro s pre v t ok
  exact y s pre pre ok

theorem ret {a : α} : Keeps p (pure a) := by
  intro s pre a t h; cases h; exact pre

theorem query : Keeps p (get : M St) := by
  intro s pre a t h; cases h; exact pre

theorem failure {d : Diag} : Keeps p (throw d : M α) := by
  intro s pre a t h; contradiction

theorem changeState {m : St → St} (h : ∀ s, p s → p (m s)) :
    Keeps p (modify m : M Unit) := by
  intro s pre a t eq; cases eq; exact h s pre

theorem replaceState {u : St} (h : p u) : Keeps p (set u : M Unit) := by
  intro s pre a t eq; cases eq; exact h

theorem either {c : Prop} [Decidable c] {g : M α} (x : Keeps p f) (y : Keeps p g) :
    Keeps p (if c then f else g) := by split <;> assumption

theorem dependent {c : Prop} [Decidable c] {f : c → M α} {g : ¬c → M α}
    (x : ∀ h, Keeps p (f h)) (y : ∀ h, Keeps p (g h)) :
    Keeps p (if h : c then f h else g h) := by split <;> solve_by_elim

theorem attempt {g : Diag → M α} (x : Keeps p f) (y : ∀ d, Keeps p (g d)) :
    Keeps p (tryCatch f g) := by
  intro s pre a t ok
  change tryCatch (f.run s) (fun d => (g d).run s) = _ at ok
  cases eq : f.run s with
  | error d => rw [eq] at ok; exact y d pre ok
  | ok p => cases p; rw [eq] at ok; cases ok; exact x pre eq

theorem loop {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ a c, Keeps p (step a c)) : Keeps p (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; apply ret
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply seq (h _ _)
    intro n; cases n
    · apply ret
    · apply ih

theorem rangeLoop {xs : Std.Legacy.Range} {init : β} {step : Nat → β → M (ForInStep β)}
    (h : ∀ a c, Keeps p (step a c)) : Keeps p (forIn xs init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop h

theorem listMap {xs : List α} {step : α → M β}
    (h : ∀ a ∈ xs, Keeps p (step a)) : Keeps p (xs.mapM step) := by
  induction xs with
  | nil => rw [List.mapM_nil]; apply ret
  | cons a xs ih =>
    rw [List.mapM_cons]
    obtain ⟨ha,hs⟩ := List.forall_mem_cons.mp h
    exact seq ha fun _ => seq (ih hs) fun _ => ret

theorem optMap {x : Option α} {step : α → M β}
    (h : ∀ a, Keeps p (step a)) : Keeps p (x.mapM step) := by
  cases x with
  | none => apply ret
  | some a => exact seq (h a) fun _ => ret

theorem allM {xs : List α} {step : α → M Bool}
    (h : ∀ a, Keeps p (step a)) : Keeps p (xs.allM step) := by
  induction xs with
  | nil => apply ret
  | cons a xs ih =>
    rw [List.allM_cons]
    exact seq (h a) fun _ => either ih ret

theorem findM {xs : List α} {step : α → M Bool}
    (h : ∀ a, Keeps p (step a)) : Keeps p (xs.findM? step) := by
  induction xs with
  | nil => apply ret
  | cons a xs ih =>
    rw [List.findM?]
    apply seq (h a)
    intro c; cases c
    · exact ih
    · apply ret

theorem arrayMap {α β : Type} {xs : Array α} {step : α → M β}
    (h : ∀ a, Keeps p (step a)) : Keeps p (xs.mapM step) := by
  rw [Array.mapM_eq_mapM_toList,← bind_pure_comp]
  exact seq (listMap fun a _ => h a) fun _ => ret

theorem arrayLoop {α β : Type} {xs : Array α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ a c, Keeps p (step a c)) : Keeps p (forIn xs init step) := by
  rw [← Array.forIn_toList]
  exact loop h

end

theorem Safe.bind {name ty plain} : From true r (Check.bind name ty plain) := by
  intro s pre a t ok
  cases ok
  apply pre.trans
  refine ⟨?_,rfl⟩
  unfold view
  cases h : s.body.scopes <;> simp [h]

theorem Safe.scope (inside : ∀ z, From true z f) : From b r (Check.scope f) := by
  intro s pre a t ok
  obtain ⟨start,stop,entered,body,left⟩ := BodyHistory.scopeRun ok
  cases entered
  cases left
  obtain ⟨outer,owner⟩ := inside _ ⟨rfl,rfl⟩ body
  exact pre.trans ⟨congrArg (view b) outer,owner⟩

theorem Safe.withBody {x} (inside : ∀ z, From true z f) : From b r (Check.withBody x f) := by
  intro s pre a t run
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,ok,last⟩ := bindResult run
  cases last
  have body := BodyHistory.Pass.uncatch ok (fun _ => ⟨_,rfl⟩)
  exact pre.trans ⟨rfl,(inside _ ⟨rfl,rfl⟩ body).2⟩

theorem Safe.inUnit {i} (inside : From b r f) : From b r (Check.inUnit i f) := by
  intro s pre a t run
  obtain ⟨u,body,rfl⟩ := BodyHistory.Pass.inUnitEffect run
  exact inside (s := {s with cur := i}) (t := u) pre body

/-- A declaration resets the body and recording context. Even a declaration reached through
a constant or an alias has no effect on its caller's lexical state. -/
theorem Safe.inDeclaration {i sub} : From b r (Check.inDeclaration i sub f) := by
  intro s pre a t run
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  obtain ⟨_,inside,rfl⟩ := BodyHistory.Pass.inUnitEffect (BodyHistory.Pass.uncatch good (fun _ => ⟨_,rfl⟩))
  simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at inside
  obtain ⟨⟨_,_⟩,step,endRun⟩ := bindResult inside
  cases endRun
  have h := BodyHistory.Pass.uncatch step (fun _ => ⟨_,rfl⟩)
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at h
  obtain ⟨⟨_,_⟩,bodyRun,endBody⟩ := bindResult h
  cases endBody
  have h := BodyHistory.Pass.uncatch bodyRun (fun _ => ⟨_,rfl⟩)
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at h
  obtain ⟨⟨_,_⟩,_,last⟩ := bindResult h
  cases last
  exact pre

/- Prove preservation through the monadic checker syntax. The rule
namespace chooses the checker-specific leaves and finish proves the
invariant at state updates. A shared do-continuation
is checked once at the same invariant. -/
open Lean Meta Elab Tactic in
partial def preserveProof (rules : Name) (finish : MVarId → TacticM Unit)
    (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then
    let (_,g) ← g.intro1
    return ← preserveProof rules finish g
  if t.isAppOf ``Same then
    if (← observing? g.assumption).isSome then return
    for m in ← g.applyConst ``And.intro do m.refl
    return
  if t.isAppOf ``Safe then
    let (_,g) ← g.introN 2
    return ← preserveProof rules finish g
  if t.isAppOf ``From then
    let some expanded ← unfoldDefinition? t true | throwError "cannot unfold {t}"
    return ← preserveProof rules finish (← g.change expanded)
  unless t.isAppOf ``Keeps do return ← finish g
  let mut e := t.appArg!
  repeat
    e := e.headBeta.consumeMData
    if e.isApp then
      let fn := e.getAppFn
      if fn.isMData then
        e := mkAppN fn.consumeMData e.getAppArgs
        continue
      if fn.isLambda then continue
      if fn.isLet then
        e := mkAppN (fn.letBody!.instantiate1 fn.letValue!) e.getAppArgs
        continue
    unless e.isLet do break
    -- Check the shared continuation of a do-block once, even when
    -- several successful branches of a match jump to it.
    if e.letName!.eraseMacroScopes == `__do_jp && e.letType!.isForall && e.letType!.getForallBody.isAppOf ``M then
      let ty ← forallTelescope e.letType! fun args _ => do
        let call := mkAppN e.letValue! args
        mkForallFVars args (← mkAppM ``Keeps #[t.getAppArgs[1]!, call])
      let p ← mkFreshExprMVar ty
      preserveProof rules finish p.mvarId!
      let proof ← mkAuxTheorem ty (← instantiateMVars p)
      return ← withLocalDeclD e.letName! e.letType! fun jp => do
        let prop ← forallTelescope e.letType! fun args _ => do
          mkForallFVars args (← mkAppM ``Keeps #[t.getAppArgs[1]!, mkAppN jp args])
        withLocalDeclD `cont prop fun rule => do
          let q ← mkFreshExprMVar (mkApp t.appFn! (e.letBody!.instantiate1 jp))
          preserveProof rules finish q.mvarId!
          let f ← mkLambdaFVars #[jp,rule] (← instantiateMVars q)
          g.assign (mkApp2 f e.letValue! proof)
    e := e.letBody!.instantiate1 e.letValue!
  let head := e.getAppFn.constName?.getD .anonymous
  let rule ← match head with
    | ``Bind.bind => pure <| if e.appFn!.appArg!.isAppOf ``MonadState.get then ``read else ``seq
    | ``Pure.pure => pure <| ``ret
    | ``MonadState.get => pure <| ``query
    | ``MonadStateOf.set => pure <| ``replaceState
    | ``modify => pure <| ``changeState
    | ``MonadExcept.throw | ``Check.err | ``Check.bad => pure <| ``failure
    | ``MonadExcept.tryCatch => pure <| ``attempt
    | ``ite => pure <| ``either
    | ``dite => pure <| ``dependent
    | ``ForIn.forIn => do
      let xs ← inferType e.appFn!.appFn!.appArg!
      pure <| if xs.isAppOf ``Array then ``arrayLoop
        else if xs.isConstOf ``Std.Legacy.Range then ``rangeLoop else ``loop
    | ``Array.mapM => pure ``arrayMap
    | ``List.mapM => pure <| ``listMap
    | ``Option.mapM => pure <| ``optMap
    | ``List.allM => pure <| ``allM
    | ``List.findM? => pure <| ``findM
    | _ => pure <| if head.isAnonymous then .anonymous else rules ++ head.getString!.toName
  let step := if head.isAnonymous then .anonymous else rules.getPrefix ++ `Step ++ head.getString!.toName
  let g ← if e == t.appArg! then pure g else g.change (mkApp t.appFn! e)
  let sub ← if (← matchMatcherApp? e).isSome then Split.splitMatch g e
    else if (← getEnv).contains rule && (← Term.getDeclName?) != some rule then g.applyConst rule
    else if !head.isAnonymous && (← getEnv).contains step then g.applyConst step
    else if isPrivateName head then do
      let some body ← unfoldDefinition? e true | throwError "cannot unfold {head}"
      pure [← g.change (mkApp t.appFn! body)]
    else do
      for d in (← getLCtx).decls.toList.reverse do
        if let some d := d then
          if d.userName == rule || d.kind == .auxDecl then continue
          let type ← instantiateMVars d.type
          if d.userName == `cont then
            if e.getAppFn == type.getForallBody.appArg!.getAppFn then
              let app := mkAppN d.toExpr e.getAppArgs
              unless ← isDefEq (← inferType app) t do throwError "continuation changed scope"
              g.assign app
              return
            continue
          if type.isForall || type.isAppOf ``Keeps || type.isAppOf ``From || type.isAppOf ``Safe then
            if let some gs ← observing? (g.apply d.toExpr) then
              for m in gs do preserveProof rules finish m
              return
      throwError "no effect rule for {head} in {e}\n{g}"
  for m in sub do preserveProof rules finish m

open Lean Elab Tactic in
elab "lexical_effect" : tactic => do
  let g ← getMainGoal
  preserveProof ``Safe (fun goal => goal.assumption) g
  replaceMainGoal []

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Lexical
