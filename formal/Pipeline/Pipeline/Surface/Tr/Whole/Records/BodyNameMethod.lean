import Pipeline.Surface.Tr.Whole.Records.BodyNameBinder

/-! F0019, #440. Stored fields leave their name vacant.
A method either records a function selected from the
callable table or leaves its own resolution slot empty. The latter
case includes builtins with checked argument expressions. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (Collect add)
open Operand Arguments
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z : St} {e x : Expr} {sp s loc : Span} {kind : ExprKind}
  {args : List Arg} {name : Option Ident} {f : Ident} {p : _root_.Surface.Path}
  {ts : List TypeExpr} {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

open BodyLimits (roots RequestRoots)
variable {rs : RequestRoots c.st} {g : Graph} {model : String}

namespace MethodName

private theorem viaSelf {r : V} {key : String}
    (run : (Check.selfCallAt d r f key args s).run b = .ok (some v,z))
    (later : Pass.CallFrame z c.st) (selected : roots c.st = .ok rs) :
    DispatchWrite c f.span z := by
  cases d with
  | zero => rw [Check.selfCallAt] at run; contradiction
  | succ d =>
    rw [Check.selfCallAt] at run
    obtain ⟨_,_,read,rest⟩ := bindRun run
    cases read
    split at rest
    case h_2 => cases rest
    rename_i lookup
    split at rest
    case isTrue => cases rest
    obtain ⟨_,_,params,extra⟩ := bindRun rest
    obtain ⟨_,_,add,tail⟩ := bindRun extra
    obtain ⟨_,_,note,done⟩ := bindRun tail
    cases done
    have after := ((Pass.step d).callArgsAt _ _ _ _).progress (b := true) params
    have refs := (Pass.Safe.addRef _).progress (b := true) add
    have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
    exact ⟨_,_,note,.functionAt lookup (after.toEffect.calls.trans
      (refs.toEffect.calls.trans (wrote.toEffect.calls.trans later))) selected⟩

private def Outcome (c : ScanCx) (f : Ident) (args : List Arg) (p : Check.M V) : Prop :=
  ∀ ⦃b v z⦄, p.run b = .ok (v,z) → Pass.CallFrame z c.st →
    DispatchWrite c f.span z ∨ ∀ {k : FocusAt true}, Good k args → State k b → State k z

private theorem safe {p : Check.M V} (h : ∀ {ρ} {k : FocusAt ρ}, Good k args → Slots.Safe k p) :
    Outcome c f args p :=
  fun _ _ _ run _ => .inr fun good state => (h good state run).1

private theorem branch {p : Prop} [Decidable p] {l r : Check.M V}
    (hl : Outcome c f args l) (hr : Outcome c f args r) :
    Outcome c f args (if p then l else r) := by split <;> assumption

private theorem read {q : St → Check.M V} (h : ∀ a, Outcome c f args (q a)) :
    Outcome c f args (get >>= q) := by
  intro b v z run later
  obtain ⟨_,_,eq,rest⟩ := bindRun run
  cases eq
  exact h _ rest later

private theorem fallback {r : V} {name : String} {fail : Check.M V}
    (selected : roots c.st = .ok rs)
    (bad : ∀ u v z, fail.run u ≠ .ok (v,z)) :
    Outcome c f args (do
      if let some k ← Check.pureMethodAt d r.ty name then
        if let some v ← Check.selfCallAt d r f k args s then return v
      fail) := by
  intro b v z run later
  obtain ⟨_,_,_,rest⟩ := bindRun run
  split at rest
  case h_2 => exact (bad _ _ _ rest).elim
  obtain ⟨_,_,check,done⟩ := bindRun rest
  split at done
  case h_2 => exact (bad _ _ _ done).elim
  cases done
  exact .inl (viaSelf check later selected)


private theorem before {p : Check.M Unit} {q : Unit → Check.M V}
    (pre : ∀ {k : FocusAt true}, Good k args → Slots.Safe k p) (h : Outcome c f args (q ())) :
    Outcome c f args (p >>= q) := by
  intro b v z run later
  obtain ⟨⟨⟩,_,ok,rest⟩ := bindRun run
  exact (h rest later).imp_right fun keep _ good state => keep good (pre good state ok).1

-- Follow only branches that can select a user method. Reuse slot
-- preservation for entire builtin subtrees, including static reachable.
open Lean Meta Elab Tactic in
local elab "method_name_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  unless t.isAppOf ``Outcome do throwError "expected method outcome"
  let e := t.appArg!.consumeMData.headBeta.consumeMData
  unless (e.find? (·.isConstOf ``Check.selfCallAt)).isSome do
    throwError "builtin subtree"
  if (← matchMatcherApp? e).isSome then
    return ← replaceMainGoal (← Split.splitMatch g e)
  if e.isAppOf ``ite then return ← replaceMainGoal (← g.applyConst ``branch)
  unless e.isAppOf ``Bind.bind do throwError "unexpected {e.getAppFn}"
  let x := e.appFn!.appArg!.headBeta
  match x.getAppFn.constName?.getD .anonymous with
  | ``MonadState.get => evalTactic (← `(tactic| (apply read; intro st)))
  | ``Check.err => evalTactic (← `(tactic|
      (intro _ _ _ h; obtain ⟨_,_,bad,_⟩ := bindRun h; contradiction)))
  | ``Check.showQ => evalTactic (← `(tactic|
      (intro _ _ _ h; obtain ⟨_,_,_,rest⟩ := bindRun h
       obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction)))
  | ``Check.expectTy => evalTactic (← `(tactic| apply before (fun _ => Slots.Safe.expectTy _ _ _)))
  | ``Check.positional => evalTactic (← `(tactic| apply before (Slots.Safe.positional _)))
  | ``Check.pureMethodAt => evalTactic (← `(tactic|
      (apply fallback
       · assumption
       intro _ _ _ h
       obtain ⟨_,_,_,bad⟩ := bindRun h
       first | contradiction | (obtain ⟨_,_,bad,_⟩ := bindRun bad; contradiction))))
  | _ => throwError "unexpected {x.getAppFn}"

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem classify
    (run : (Check.methodExprAt (d+1) x f args s).run b = .ok (v,z))
    (later : Pass.CallFrame z c.st) (selected : roots c.st = .ok rs) :
    DispatchWrite c f.span z ∨ ∀ {k : FocusAt true}, Good k x → Good k args → State k b → State k z := by
  rw [Check.methodExprAt.eq_def] at run
  dsimp only at run
  obtain ⟨r,a,recv,rest⟩ := bindRun run
  obtain ⟨dn,u,owner,tail⟩ := bindRun rest
  clear run rest
  split at tail
  · split at tail
    all_goals try (obtain ⟨_,_,ens,tail⟩ := bindRun tail; change (Check.ensureMonoAt _ _).run _ = _ at ens)
    all_goals
      obtain ⟨_,_,_,next⟩ := bindRun tail
      obtain ⟨_,_,get,found⟩ := bindRun next
      cases get
      split at found
      · rename_i lookup
        rename_i ps result
        by_cases head : (ps.head? == some r.ty) = true
        · rw [ite_eq_left head] at found
          obtain ⟨_,_,params,extra⟩ := bindRun found
          obtain ⟨_,_,add,more⟩ := bindRun extra
          obtain ⟨_,_,note,more⟩ := bindRun more
          obtain ⟨_,_,final,done⟩ := bindRun more
          cases final
          cases done
          have after := ((Pass.step d).callArgsAt _ _ _ _).progress (b := true) params
          have refs := (Pass.Safe.addRef _).progress (b := true) add
          have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
          exact .inl ⟨_,_,note,.functionAt lookup (after.toEffect.calls.trans
            (refs.toEffect.calls.trans (wrote.toEffect.calls.trans later))) selected⟩
        rw [ite_eq_right head] at found
        obtain ⟨_,_,_,bad⟩ := bindRun found
        obtain ⟨_,_,bad,_⟩ := bindRun bad; contradiction
      · obtain ⟨_,_,bad,_⟩ := bindRun found; contradiction
      · obtain ⟨_,_,_,sub⟩ := bindRun found
        split at sub
        case h_2 => obtain ⟨_,_,_,bad⟩ := bindRun sub; obtain ⟨_,_,bad,_⟩ := bindRun bad; contradiction
        obtain ⟨_,_,call,done⟩ := bindRun sub
        split at done
        case h_2 => obtain ⟨_,_,_,bad⟩ := bindRun done; obtain ⟨_,_,bad,_⟩ := bindRun bad; contradiction
        cases done
        exact .inl (viaSelf call later selected)
  have _ih := Slots.step d
  suffices ∀ {p : Check.M V}, p.run u = .ok (v,z) → Outcome c f args p →
      DispatchWrite c f.span z ∨ ∀ {k : FocusAt true}, Good k x → Good k args → State k b → State k z from by
    refine this tail ?_
    clear tail
    repeat' method_name_step
    all_goals try
      apply safe
      intro ρ k good
      have h : Good k args := good
      checker_slots
    -- reachable visits its single argument directly.
    all_goals
      subst_vars
      apply safe
      intro ρ k good
      rename_i id start
      have h : Good k start := good (.mk id start) List.mem_cons_self
      checker_slots
  intro p ok h
  rcases h ok later with write | safe
  · exact .inl write
  exact .inr fun good argsOK state => safe argsOK
    (_ih.defKey?At _ (_ih.exprAt _ _ good state recv).1 owner).1

end MethodName


private theorem nameCost (t : Span) : ByRole.Cost t (add .resolution t) 1 .resolution := by
  intro a b r
  cases r
  change a.count (ByRole.pin t .resolution) + 1 ≤
    (ByRole.pin t .resolution :: a).count (ByRole.pin t .resolution)
  simp

theorem methodVacant (run : ValueRun d b (.mk (.method x f args) s) w z)
    (body : (Check.exprBodyAt d (.mk (.method x f args) s) w).run b = .ok (v,a))
    (safe : ∀ {k : FocusAt true}, Good k x → Good k args → State k b → State k a) :
    Vacant (.mk (.method x f args) s) f.span b z := by
  have grow (m) : ByRole.Grows f.span
      (args.forM fun (.mk _ e) => walk m (.expr e)) .resolution :=
    ByRole.growsList (by rintro ⟨_,_⟩; exact ByRole.growsVisit)
  constructor
  · intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit]
      exact ByRole.Cost.seq ByRole.growsAdd
        (ByRole.Cost.seq ByRole.growsVisit ((nameCost _).seq (grow m)))
  intro k n eq room state
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [BodyLimits.Occurrence.visit] at room
    have right := (nameCost _).seq (grow m)
    obtain ⟨recv,rest⟩ := (room.split ByRole.growsAdd
      (ByRole.Cost.seq ByRole.growsVisit right)).2.split ByRole.growsVisit right
    have left : child k (walk m (.expr x)) := by
      intro _; rw [eq]; exact recv.none ByRole.growsVisit
    have items : child k (args.forM fun (.mk _ e) => walk m (.expr e)) := by
      intro _; rw [eq]; exact (rest.split (nameCost _) (grow m)).2.none (grow m)
    refine finishName run body (safe left.expr ?_ state)
    rintro ⟨id,e⟩ mem
    exact (items.each (by rintro ⟨_,_⟩; exact ByRole.growsVisit) (.mk id e) mem).expr

theorem Framed.noMethod {n err}
    (seen : Framed c (.mk (.method x f args) s))
    (hc : Check.checkModel g model true = .ok c.st) (selected : roots c.st = .ok rs)
    (lookup : CompoundLookup c n (.method x f args) s err) : False := by
  obtain ⟨loc,_,issue⟩ := lookup.missing
  have gap := Requirements.methodGap issue
  have clean := (Requirements.methodReady issue).1
  obtain ⟨d,b,w,z,run,_,_,home,later,save,frame⟩ := seen.visit
  have site := run.choose_spec.elim (fun h => InsideValue.here h) (fun h => InsideValue.intrinsic h)
  obtain ⟨v,a,body,after⟩ := run.body
  have check := body
  cases d with
  | zero => rw [Check.exprBodyAt] at check; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at check
    dsimp only [Expr.k] at check
    cases d with
    | zero => rw [Check.methodExprAt] at check; contradiction
    | succ d =>
      rcases MethodName.classify check (after.trans later).calls selected with write | safe
      · obtain ⟨_,read,target⟩ := run.dispatch body home later (save site) clean write
        exact target.excludes read hc selected gap
      have empty := frame (methodVacant run body safe)
      rcases gap.unresolved hc selected with ⟨_,read,_⟩ | ⟨_,_,read,_⟩ <;>
        rw [empty] at read <;> contradiction


theorem fieldVacant (run : ValueRun d b (.mk (.field x f) s) w z)
    (body : (Check.exprBodyAt d (.mk (.field x f) s) w).run b = .ok (v,a))
    (safe : ∀ {k : FocusAt true}, Good k x → State k b → State k a) :
    Vacant (.mk (.field x f) s) f.span b z := by
  constructor
  · intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit]
      exact ByRole.Cost.seq ByRole.growsAdd (ByRole.Cost.seq ByRole.growsVisit (nameCost _))
  intro k n eq room state
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [BodyLimits.Occurrence.visit] at room
    have rest := (room.split ByRole.growsAdd (ByRole.Cost.seq ByRole.growsVisit (nameCost _))).2
    have left : child k (walk m (.expr x)) := by
      intro _; rw [eq]; exact (rest.split ByRole.growsVisit (nameCost _)).1.none ByRole.growsVisit
    exact finishName run body (safe left.expr state)

theorem fieldName (run : ValueRun d b (.mk (.field x f) s) w z)
    (body : (Check.exprBodyAt d (.mk (.field x f) s) w).run b = .ok (v,a)) :
    Vacant (.mk (.field x f) s) f.span b z ∨
      ∃ u owner key t, (owner,f.text,key,t) ∈ u.derived ∧
        (Check.noteRes f.span (.fn key)).run u = .ok ((),a) := by
  have check := body
  cases d with
  | zero => rw [Check.exprBodyAt] at check; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at check
    dsimp only [Expr.k] at check
    obtain ⟨_,_,recv,more⟩ := bindRun check
    obtain ⟨_,_,fields,rest⟩ := bindRun more
    split at rest
    case h_2 => obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    split at rest
    · obtain ⟨_,_,read,done⟩ := bindRun rest
      cases read
      cases done
      exact .inl (fieldVacant run body (fun good state =>
        (Slots.Safe.structFields _ ((Slots.step d).exprAt _ _ good state recv).1 fields).1))
    obtain ⟨_,_,get,more⟩ := bindRun rest
    split at more
    case h_2 => obtain ⟨_,_,_,bad⟩ := bindRun more; contradiction
    obtain ⟨_,_,note,done⟩ := bindRun more
    cases done
    exact .inr ⟨_,_,_,_,Pass.derivedFieldRow get,note⟩

/-- Stored fields write no name. A missing signature at a field access
therefore requires a specific derived getter read after the receiver. -/
theorem Framed.fieldGetter {n err}
    (seen : Framed c (.mk (.field x f) s))
    (hc : Check.checkModel g model true = .ok c.st) (selected : roots c.st = .ok rs)
    (lookup : CompoundLookup c n (.field x f) s err) :
    ∃ u owner key t, Pass.During u c.st ∧ (owner,f.text,key,t) ∈ u.derived ∧
      ¬ ∃ ps, c.st.callables.get? key = some (.fn ps t) := by
  obtain ⟨loc,_,issue⟩ := lookup.missing
  have gap := Requirements.fieldGap issue
  have clean := (Requirements.fieldReady issue).1
  obtain ⟨d,b,w,z,run,_,_,home,later,save,frame⟩ := seen.visit
  have site := run.choose_spec.elim (fun h => InsideValue.here h) (fun h => InsideValue.intrinsic h)
  obtain ⟨v,a,body,after⟩ := run.body
  rcases fieldName run body with vacant | ⟨_,_,_,_,row,note⟩
  · have empty := frame vacant
    rcases gap.unresolved hc selected with ⟨_,read,_⟩ | ⟨_,_,read,_⟩ <;>
      rw [empty] at read <;> contradiction
  have keep := ((Pass.Safe.noteRes _ _).progress (b := true) note).during.trans (after.trans later)
  refine ⟨_,_,_,_,keep,row,?_⟩
  rintro ⟨ps,read⟩
  obtain ⟨_,recorded,target⟩ := run.dispatch body home later (save site) clean
    ⟨_,_,note,.function read⟩
  exact target.excludes recorded hc selected gap
theorem Framed.noField {n err}
    (seen : Framed c (.mk (.field x f) s))
    (hc : Check.checkModel g model true = .ok c.st) (selected : roots c.st = .ok rs)
    (lookup : CompoundLookup c n (.field x f) s err) : False := by
  obtain ⟨_,_,_,_,later,row,missing⟩ := seen.fieldGetter hc selected lookup
  obtain ⟨hist⟩ := checkedHistory hc
  exact missing (later.getter hist (BodyLimits.roots_distinctDeclarations selected) row)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
