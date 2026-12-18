import Pipeline.Surface.Tr.Whole.Records.BodyRecordAbsence

/-! F0019, #440. Model checks can read and write name resolutions while
instantiating types and checking closures in a fresh body. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open BodyHistory BodyHistory.Slots
open BodyLayout.NamedDispatch.HeaderName.Lookup (Guard)
open BodyExpr.Lexical (Keeps)

variable {watch : ModelWatch}

variable {k : FocusAt true} {params : List Param} {body : SExpr}

private theorem captures (e : SExpr) : Slots.Safe k (Check.captures e) := by
  unfold Check.captures
  checker_slots

/-- The lifted predicate or view sees syntax at the enclosing formula's
unit. Its captures are read from the actual enclosing checker body. -/
theorem formulaFunction (state ret what) (args : Good k params) (src : Good k body) :
    Slots.Safe k (Check.liftFn params body state ret what) := by
  have readCaptures := @captures k
  unfold Check.liftFn
  generalize Check.captures = read at readCaptures ⊢
  checker_slots

/-- A fairness closure invokes the action checker. Its branch can
contain further probes and record checks under the lifted scope. -/
theorem formulaAction (state) (args : Good k params) (src : Good k body) :
    Slots.Safe k (Check.liftAction params body state) := by
  have readCaptures := @captures k
  unfold Check.liftAction
  generalize Check.captures = read at readCaptures ⊢
  checker_slots

open _root_.Surface.Check (St M)
variable {u j : Nat} {sp : Span} {s t : St} {α : Type} {work : M α} {x : α}

/-- Each recursive formula check runs at its own declaration unit,
leaving the watched address and the registered bodies unchanged. -/
theorem ModelInputs.switch (h : ModelInputs watch u sp s j) (unit : Nat) :
    ModelInputs watch u sp {s with cur := unit} unit :=
  ⟨h.initial.atUnit unit,⟨h.log.ledger,h.log.signatures,h.log.previous⟩,h.formulas⟩

theorem ModelInputs.inUnit {unit} (h : ModelInputs watch u sp s j)
    (run : (Check.inUnit unit work).run s = .ok (x,t))
    (inside : ∀ z, work.run {s with cur := unit} = .ok (x,z) →
      z.callableOrder = t.callableOrder → ModelInputs watch u sp {s with cur := unit} unit → ModelInputs watch u sp z unit) :
    ModelInputs watch u sp t j := by
  obtain ⟨z,body,rfl⟩ := Pass.inUnitEffect run
  have out := (inside z body rfl (h.switch unit)).switch j
  have cur : s.cur = j := h.initial.cur
  rw [cur]
  exact out

/-- Read the tail at the unit returned by this lookup, including a
formula reached from an imported spec or another formula. -/
theorem ModelInputs.formula {name f b unit} {check : SExpr → M α}
    (h : ModelInputs watch u sp s j)
    (found : s.callables.get? name = some (.formula f b unit))
    (run : (Check.inUnit unit (check (Check.blockTail f.body))).run s = .ok (x,t))
    (recurse : ∀ e, Good ((ordinaryName u sp).home unit) e →
      ∀ z, (check e).run {s with cur := unit} = .ok (x,z) →
      z.callableOrder = t.callableOrder → ModelInputs watch u sp {s with cur := unit} unit → ModelInputs watch u sp z unit) :
    ModelInputs watch u sp t j :=
  h.inUnit run (recurse _ (Good.blockTail (h.formulas _ _ _ _ found)))

private theorem qualifyRead {p : Path} {key}
    (run : (Check.qualify p).run s = .ok (key,t)) : t = s := by
  simp only [Check.qualify,Check.scopedPath,StateT.run_bind,StateT.run_get,
    StateT.run_pure,pure_bind] at run
  repeat' first
    | split at run
    | rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    | (cases run; rfl)

theorem ModelInputs.note {pos r} (h : ModelInputs watch u sp s j)
    (free : ((ordinaryName u sp).home j).named pos)
    (run : (Check.noteRes pos r).run s = .ok ((),t)) : ModelInputs watch u sp t j := by
  have safe := h.initial.applyStep run (Slots.Safe.noteRes _ _ free) (Guard.noteRes _ _ free)
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  repeat' first | split at run |
    (cases run; exact ⟨safe,⟨h.log.ledger,h.log.signatures,h.log.previous⟩,h.formulas⟩)

/-- A path in a fairness expression records its own name before
looking up the registered body. Recurse at the body's actual unit. -/
theorem fairnessPath {n ty d p loc} (h : ModelInputs watch u sp s j)
    (src : Good ((ordinaryName u sp).home j) (Expr.mk (.path p) loc))
    (run : (Check.fairnessInAt (n+1) (.mk (.path p) loc) ty d).run s = .ok ((),t))
    (ih : ∀ unit e, Good ((ordinaryName u sp).home unit) e →
      ∀ a z, (Check.fairnessInAt n e ty (d+1)).run a = .ok ((),z) →
      z.callableOrder = t.callableOrder → ModelInputs watch u sp a unit → ModelInputs watch u sp z unit) :
    ModelInputs watch u sp t j := by
  rw [Check.fairnessInAt.eq_def] at run
  dsimp only at run
  split at run
  · contradiction
  obtain ⟨key,a,read,rest⟩ := bindRun run
  cases qualifyRead read
  obtain ⟨⟨⟩,b,write,next⟩ := bindRun rest
  have after := h.note (Good.takeExprKind_path src.ofExpr) write
  rw [StateT.run_bind,StateT.run_get,pure_bind] at next
  split at next
  · rename_i item unit found
    exact after.formula (check := fun e => Check.fairnessInAt n e ty (d+1)) found next
      (fun e good => ih unit e good _)
  contradiction

open BodyHistory.Pass in
private theorem formulaEffects (n : Nat) : Pass.Formula n := by
  induction n with
  | zero => constructor <;> intros <;> first
      | (rw [Check.fairnessInAt.eq_def]; dsimp only; checker_effect)
      | (rw [Check.temporalAt.eq_def]; dsimp only; checker_effect)
      | (rw [Check.fairAt.eq_def]; dsimp only; checker_effect)
  | succ n ih =>
    constructor
    · intros; rw [Check.fairnessInAt.eq_def]; dsimp only; checker_effect
    · intros; rw [Check.temporalAt.eq_def]; dsimp only; checker_effect
    · intros; rw [Check.fairAt.eq_def]; dsimp only; checker_effect

def FairnessStep (watch : ModelWatch) (u : Nat) (sp : Span) (n : Nat) : Prop :=
  ∀ ⦃j e ty d s t⦄, Good ((ordinaryName u sp).home j) e →
    (Check.fairnessInAt n e ty d).run s = .ok ((),t) →
    t.callableOrder.Nodup → ModelInputs watch u sp s j → ModelInputs watch u sp t j

private def fairnessItems (n : Nat) (items : List SExpr) (ty : Check.Ty) (d : Nat) : M PUnit :=
  forIn items PUnit.unit fun e _ => do
    Check.fairnessInAt n e ty d
    pure (.yield PUnit.unit)

private theorem fairnessLoop {n ty d items} (ih : FairnessStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) items)
    (run : (fairnessItems n items ty d).run s = .ok (PUnit.unit,t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  unfold fairnessItems at run
  induction items generalizing s with
  | nil => rw [List.forIn_nil] at run; cases run; exact h
  | cons e es next =>
    rw [List.forIn_cons] at run
    obtain ⟨v,a,first,rest⟩ := bindRun run
    obtain ⟨⟨⟩,b,check,done⟩ := bindRun first
    cases done
    have order : Pass.Safe (fairnessItems n es ty d) := by
      have step := formulaEffects n
      unfold fairnessItems
      checker_effect
    have before := (order.run (b := true) rest).order.sublist.nodup nd
    exact next (fun x m => src x (.tail _ m)) rest (ih (src e (.head _)) check before h)

theorem fairnessSequence {n ty d items loc} (ih : FairnessStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) (Expr.mk (.seq items) loc))
    (run : (Check.fairnessInAt (n+1) (.mk (.seq items) loc) ty d).run s = .ok ((),t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  rw [Check.fairnessInAt.eq_def] at run
  dsimp only at run
  split at run
  · contradiction
  obtain ⟨⟨⟩,_,loop,last⟩ := bindRun run
  cases last
  exact fairnessLoop (ty := ty) (d := d) ih (Good.takeExprKind_seq src.ofExpr) loop nd h

theorem fairnessQuantified {n ty d bs stmts tail bsp loc} (ih : FairnessStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j)
      (Expr.mk (.quant .all bs (.mk stmts tail bsp)) loc))
    (run : (Check.fairnessInAt (n+1) (.mk (.quant .all bs (.mk stmts tail bsp)) loc)
      ty d).run s = .ok ((),t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  rw [Check.fairnessInAt.eq_def] at run
  dsimp only at run
  split at run
  · contradiction
  split at run <;> try contradiction
  rename_i bs' ss' tail' bsp' eq
  cases eq
  split at run
  case isFalse =>
    obtain ⟨_,_,bad,_⟩ := bindRun run
    contradiction
  obtain ⟨_,a,names,body⟩ := bindRun run
  obtain ⟨args,block⟩ := Good.takeExprKind_quant src.ofExpr
  have before := (((formulaEffects n).fairnessInAt _ _ _).run (b := true) body).order.sublist.nodup nd
  have next := h.step names before (Pass.Safe.names _ _) (Slots.Safe.names _ _ args) (Guard.names _ _)
  exact ih block.unwrapBlock.2 body nd next

private theorem guardAfter (run : work.run s = .ok (x,t)) (pre : Guard u sp j s)
    (held : Keeps (Guard u sp j) work) : Guard u sp j t :=
  held pre run

private theorem finishFormula (run : work.run s = .ok (x,t)) [Support α]
    (h : ModelInputs watch u sp s j) (eff : Pass.Progress true s t) (nd : t.callableOrder.Nodup)
    (safe : Slots.Safe ((ordinaryName u sp).home j) work)
    (guarded : Guard u sp j s → Guard u sp j t) : ModelInputs watch u sp t j :=
  h.progress eff nd (by
    cases watch
    · exact (safe h.initial run).1
    · exact guarded h.initial)

-- The fairness argument loop and both settings loops collect syntax without writing state.
private theorem readSettings {β : Type} {xs : List α} {init out : β}
    {step : α → β → M (ForInStep β)}
    (run : (forIn xs init step).run s = .ok (out,t)) (P : β → Prop) (start : P init)
    (one : ∀ e ∈ xs, ∀ a y z, P a → (step e a).run s = .ok (y,z) →
      z = s ∧ (match y with | .done v | .yield v => P v)) : t = s ∧ P out := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil] at run; cases run; exact ⟨rfl,start⟩
  | cons e es ih =>
    rw [List.forIn_cons] at run
    obtain ⟨y,z,first,rest⟩ := bindRun run
    obtain ⟨rfl,good⟩ := one e (.head _) init y z start first
    cases y with
    | done => cases rest; exact ⟨rfl,good⟩
    | yield => exact ih rest good (fun x mem => one x (.tail _ mem))

set_option maxHeartbeats 1500000 in
theorem fairnessCall {n ty d p pos args loc} (ih : FairnessStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) (Expr.mk (.call (.mk (.path p) pos) args) loc))
    (run : (Check.fairnessInAt (n+1) (.mk (.call (.mk (.path p) pos) args) loc)
      ty d).run s = .ok ((),t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  have eff : Pass.Progress true s t := ((formulaEffects (n+1)).fairnessInAt _ _ _).progress run
  rw [Check.fairnessInAt.eq_def] at run
  dsimp only at run
  split at run
  · contradiction
  split at run <;> try contradiction
  rename_i p' pos' args' eq
  cases eq
  have inputs := src.ofExpr.takeExprKind_call.2
  split at run
  case h_3 =>
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    obtain ⟨_,_,read,rest⟩ := bindRun run
    cases qualifyRead read
    split at rest
    · rename_i f unit found
      split at rest
      · exact h.formula (check := fun e => Check.fairnessInAt n e ty (d+1)) found rest
          (fun _ good _ body eq => ih good body (eq.symm ▸ nd))
      contradiction
    contradiction
  all_goals
    apply finishFormula run h eff nd
    case guarded =>
      -- The action path comes from the loop's positional argument,
      -- not from the enclosing weakly_fair or strongly_fair name.
      intro pre
      obtain ⟨_,_,loop,rest⟩ := bindRun run
      have collected := readSettings loop (Good ((ordinaryName u sp).home j))
        ⟨Good.none,Good.none⟩ (by
          rintro ⟨name,v⟩ mem ⟨a,b⟩ y z ⟨ha,hb⟩ one
          have value := (inputs _ mem).takeArg_mk
          dsimp only at one
          repeat' first | split at one | contradiction
          all_goals cases one
          all_goals first | exact ⟨rfl,Good.some value,hb⟩ | exact ⟨rfl,ha,Good.some value⟩)
      obtain ⟨rfl,ha,_⟩ := collected
      split at rest
      · rename_i a eq
        rw [eq] at ha
        have action := ha.unsome.ofExpr
        split at rest
        · rename_i path hit
          rw [hit] at action
          have free := action.takeExprKind_path
          exact guardAfter rest pre (by guard_effect)
        all_goals exact guardAfter rest pre (by guard_effect)
      contradiction
    have action := @formulaAction ((ordinaryName u sp).home j)
    have view := @formulaFunction ((ordinaryName u sp).home j)
    generalize Check.liftAction = act at action ⊢
    generalize Check.liftFn = fn at view ⊢
    checker_slots

/-- Induct on the formula budget. The outer checker split eliminates every
unsupported spelling before we need any recursive hypothesis. -/
theorem modelFairness (u sp n) : FairnessStep watch u sp n := by
  induction n with
  | zero =>
    intro j e ty d s t src run
    rw [Check.fairnessInAt.eq_def] at run
    contradiction
  | succ n ih =>
    rintro j ⟨kind,loc⟩ ty d s t src run nd h
    have shape := run
    rw [Check.fairnessInAt.eq_def] at shape
    dsimp only at shape
    split at shape
    · contradiction
    split at shape <;> try contradiction
    · rename_i items eq
      cases eq
      exact fairnessSequence ih src run nd h
    · rename_i bs stmts tail bsp eq
      cases eq
      exact fairnessQuantified ih src run nd h
    · rename_i p eq
      cases eq
      exact fairnessPath h src run (fun _ _ good _ _ body eq => ih good body (eq.symm ▸ nd))
    · rename_i p pos args eq
      cases eq
      exact fairnessCall ih src run nd h

/-- Fairness as a temporal subformula invokes the same checker at one
smaller budget. The returned tag is forced by its successful run. -/
theorem modelFair {n e ty d result}
    (src : Good ((ordinaryName u sp).home j) e)
    (run : (Check.fairAt n e ty d).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) :
    result = .fair ∧ ModelInputs watch u sp t j := by
  cases n with
  | zero => rw [Check.fairAt.eq_def] at run; contradiction
  | succ n =>
    rw [Check.fairAt.eq_def] at run
    dsimp only at run
    obtain ⟨⟨⟩,_,check,last⟩ := bindRun run
    cases last
    exact ⟨rfl,modelFairness u sp n src check nd h⟩

def TemporalStep (watch : ModelWatch) (u : Nat) (sp : Span) (n : Nat) : Prop :=
  ∀ ⦃j e ty d around changes s result t⦄, Good ((ordinaryName u sp).home j) e →
    (Check.temporalAt n e ty d around changes).run s = .ok (result,t) →
    t.callableOrder.Nodup → ModelInputs watch u sp s j → ModelInputs watch u sp t j

/-- A temporal path can name a predicate directly, a temporal formula
or a fairness formula. Only the temporal lookup needs the induction. -/
theorem temporalPath {n ty d around changes p loc result} (ih : TemporalStep watch u sp n)
    (run : (Check.temporalAt (n+1) (.mk (.path p) loc) ty d around changes).run s =
      .ok (result,t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  rw [Check.temporalAt.eq_def] at run
  simp only [Expr.k] at run
  split at run
  · contradiction
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨_,_,read,rest⟩ := bindRun run
  cases qualifyRead read
  split at rest
  · repeat' first | split at rest | contradiction | (cases rest; exact h)
  · rename_i f unit found
    exact h.formula (check := fun e => Check.temporalAt n e ty (d+1) around changes) found rest
      (fun _ good _ body eq => ih good body (eq.symm ▸ nd))
  · rename_i f unit found
    exact h.formula (check := fun e => Check.fairAt n e ty (d+1)) found rest
      (fun _ good _ body eq start => (modelFair good body (eq.symm ▸ nd) start).2)
  contradiction

theorem temporalClosure {n ty d around changes ps body loc result}
    (src : Good ((ordinaryName u sp).home j) (Expr.mk (.closure ps body) loc))
    (run : (Check.temporalAt (n+1) (.mk (.closure ps body) loc) ty d around changes).run s =
      .ok (result,t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  have eff : Pass.Progress true s t :=
    ((formulaEffects (n+1)).temporalAt _ _ _ _ _).progress run
  rw [Check.temporalAt.eq_def] at run
  simp only [Expr.k] at run
  split at run
  · contradiction
  obtain ⟨params,expr⟩ := src.ofExpr.takeExprKind_closure
  apply finishFormula run h eff nd
  case guarded =>
    intro pre
    exact guardAfter run pre (by guard_effect)
  have read := @captures ((ordinaryName u sp).home j)
  have lift := @formulaFunction ((ordinaryName u sp).home j)
  generalize Check.captures = gather at read ⊢
  generalize Check.liftFn = fn at lift ⊢
  checker_slots

theorem temporalNot {n ty d around changes e loc result} (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) (Expr.mk (.unary .not e) loc))
    (run : (Check.temporalAt (n+1) (.mk (.unary .not e) loc) ty d around changes).run s =
      .ok (result,t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  rw [Check.temporalAt.eq_def] at run
  simp only [Expr.k] at run
  split at run
  · contradiction
  obtain ⟨_,_,inner,rest⟩ := bindRun run
  split at rest <;> cases rest <;> exact ih src.ofExpr.takeExprKind_unary inner nd h

theorem temporalBlock {n ty d around changes e bsp loc result} (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) (Expr.mk (.block (.mk [] e bsp)) loc))
    (run : (Check.temporalAt (n+1) (.mk (.block (.mk [] e bsp)) loc) ty d around changes).run s =
      .ok (result,t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  rw [Check.temporalAt.eq_def] at run
  simp only [Expr.k] at run
  split at run
  · contradiction
  exact ih src.ofExpr.takeExprKind_block.unwrapBlock.2 run nd h

private theorem stateFormula (k : FocusAt true) (p loc) :
    Slots.Safe k (Check.stateFormula p loc) := by
  unfold Check.stateFormula
  generalize checkDepth = n
  induction n generalizing p with
  | zero => rw [Check.stateFormulaAt.eq_def]; dsimp only; checker_slots
  | succ n ih =>
    rw [Check.stateFormulaAt.eq_def]
    dsimp only
    generalize Check.stateFormulaAt n = check at ih ⊢
    checker_slots

theorem temporalWithin {n ty d around changes bound stmts e bsp loc result}
    (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) (Expr.mk (.within bound (.mk stmts e bsp)) loc))
    (run : (Check.temporalAt (n+1) (.mk (.within bound (.mk stmts e bsp)) loc)
      ty d around changes).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  rw [Check.temporalAt.eq_def] at run
  simp only [Expr.k] at run
  split at run
  · contradiction
  split at run
  case isFalse =>
    obtain ⟨_,_,bad,_⟩ := bindRun run
    contradiction
  obtain ⟨p,_,inner,rest⟩ := bindRun run
  obtain ⟨⟨⟩,_,validate,last⟩ := bindRun rest
  cases last
  have eff := Pass.Safe.stateFormula p e.sp
  have before := (eff.run (b := true) validate).order.sublist.nodup nd
  have next := ih src.ofExpr.takeExprKind_within.unwrapBlock.2 inner before h
  exact next.step validate nd eff (stateFormula _ _ _) (Guard.stateFormula _ _)

private theorem historyPredicate (k : FocusAt true) (p loc) :
    Slots.Safe k (Check.historyPredicate p loc) := by
  unfold Check.historyPredicate
  generalize checkDepth = n
  induction n generalizing p with
  | zero => rw [Check.historyPredicateAt.eq_def]; dsimp only; checker_slots
  | succ n ih =>
    rw [Check.historyPredicateAt.eq_def]
    dsimp only
    generalize Check.historyPredicateAt n = check at ih ⊢
    checker_slots

private theorem suffixOrder (run : work.run s = .ok (x,t)) (nd : t.callableOrder.Nodup)
    (safe : Pass.Safe work) : s.callableOrder.Nodup :=
  (safe.run (b := true) run).order.sublist.nodup nd

/-- Both operand checks precede the choice of branch-time, history or
ordinary Boolean validation. Pass their actual states to that suffix. -/
theorem temporalBinary {n ty d around changes op l r loc result} (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) (Expr.mk (.binary op l r) loc))
    (run : (Check.temporalAt (n+1) (.mk (.binary op l r) loc) ty d around changes).run s =
      .ok (result,t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  rw [Check.temporalAt.eq_def] at run
  simp only [Expr.k] at run
  split at run
  · contradiction
  split at run
  · contradiction
  obtain ⟨_,_,left,rest⟩ := bindRun run
  obtain ⟨_,_,right,last⟩ := bindRun rest
  obtain ⟨lhs,rhs⟩ := src.ofExpr.takeExprKind_binary
  have before := suffixOrder last nd (by checker_effect)
  have first := suffixOrder right before ((formulaEffects n).temporalAt _ _ _ _ _)
  have after := ih rhs right before (ih lhs left first h)
  refine after.step last nd (by checker_effect) ?_ (by guard_effect)
  have state := stateFormula ((ordinaryName u sp).home j)
  have past := historyPredicate ((ordinaryName u sp).home j)
  generalize Check.stateFormula = validate at state ⊢
  generalize Check.historyPredicate = history at past ⊢
  checker_slots

theorem temporalQuantified {n ty d around changes qu bs stmts tail bsp loc result}
    (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j)
      (Expr.mk (.quant qu bs (.mk stmts tail bsp)) loc))
    (run : (Check.temporalAt (n+1) (.mk (.quant qu bs (.mk stmts tail bsp)) loc)
      ty d around changes).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) (h : ModelInputs watch u sp s j) : ModelInputs watch u sp t j := by
  rw [Check.temporalAt.eq_def] at run
  simp only [Expr.k] at run
  split at run
  · contradiction
  split at run
  · contradiction
  split at run
  case isFalse =>
    obtain ⟨_,_,bad,_⟩ := bindRun run
    contradiction
  obtain ⟨_,_,enter,body,leave⟩ := BodyHistory.scopeRun run
  obtain ⟨_,_,names,rest⟩ := bindRun body
  obtain ⟨_,_,inner,last⟩ := bindRun rest
  split at last
  · contradiction
  cases last
  obtain ⟨args,block⟩ := src.ofExpr.takeExprKind_quant
  have inside := suffixOrder leave nd Pass.Safe.leave
  have bound := suffixOrder inner inside ((formulaEffects n).temporalAt _ _ _ _ _)
  have start := suffixOrder names bound (Pass.Safe.names _ _)
  have entered := h.step enter start Pass.Safe.enter Slots.Safe.enter Guard.enter
  have next := entered.step names bound (Pass.Safe.names _ _) (Slots.Safe.names _ _ args) (Guard.names _ _)
  have checked := ih block.unwrapBlock.2 inner inside next
  exact checked.step leave nd Pass.Safe.leave Slots.Safe.leave Guard.leave

/-- The temporal induction delegates path calls to a separate case.
Their recursive checks can use the preceding budget for any expression. -/
def TemporalCalls (watch : ModelWatch) (u : Nat) (sp : Span) : Prop :=
  ∀ n, TemporalStep watch u sp n →
    ∀ ⦃j p pos args loc ty d around changes s result t⦄,
      Good ((ordinaryName u sp).home j) (Expr.mk (.call (.mk (.path p) pos) args) loc) →
      (Check.temporalAt (n+1) (.mk (.call (.mk (.path p) pos) args) loc)
        ty d around changes).run s = .ok (result,t) →
      t.callableOrder.Nodup → ModelInputs watch u sp s j → ModelInputs watch u sp t j

set_option maxHeartbeats 1000000 in
theorem temporalInduction (calls : TemporalCalls watch u sp) (n : Nat) : TemporalStep watch u sp n := by
  induction n with
  | zero =>
    intro j e ty d around changes s result t src run
    rw [Check.temporalAt.eq_def] at run
    contradiction
  | succ n ih =>
    rintro j ⟨kind,loc⟩ ty d around changes s result t src run nd h
    have shape := run
    rw [Check.temporalAt.eq_def] at shape
    split at shape
    case h_2 impossible => exact (impossible n rfl).elim
    rename_i fuel eq
    cases eq
    split at shape
    · rename_i _ _ _ _ eq
      cases eq
      exact temporalWithin ih src run nd h
    · rename_i callee args eq
      cases eq
      cases callee
      split at shape
      · rename_i p path
        cases path
        exact calls n ih src run nd h
      split at shape <;> contradiction
    · rename_i _ eq
      cases eq
      exact temporalNot ih src run nd h
    · rename_i _ _ _ eq
      cases eq
      exact temporalBinary ih src run nd h
    · rename_i _ _ _ _ _ eq
      cases eq
      exact temporalQuantified ih src run nd h
    · split at shape <;> contradiction
    · rename_i _ _ eq
      cases eq
      exact temporalBlock ih src run nd h
    · rename_i _ _ eq
      cases eq
      exact temporalClosure src run nd h
    · rename_i _ eq
      cases eq
      exact temporalPath ih run nd h
    · split at shape <;> contradiction

/-- Call continuations supply the registration bound needed by every
earlier argument. Keep their effect with the watched-name proof. -/
structure ModelCheck (watch : ModelWatch) (u : Nat) (sp : Span) (j : Nat) (work : M α) : Prop where
  effect : Pass.Safe work
  preserve : ∀ ⦃s x t⦄, work.run s = .ok (x,t) → t.callableOrder.Nodup →
    ModelInputs watch u sp s j → ModelInputs watch u sp t j

theorem ModelCheck.bind {β : Type} {k : α → M β} (a : ModelCheck watch u sp j work)
    (b : ∀ x, ModelCheck watch u sp j (k x)) : ModelCheck watch u sp j (work >>= k) := by
  refine ⟨fun bit r => Pass.seq (a.effect bit r) (fun x => (b x).effect bit r),?_⟩
  intro s x t run nd h
  obtain ⟨v,_,first,rest⟩ := bindRun run
  exact (b v).preserve rest nd (a.preserve first (suffixOrder rest nd (b v).effect) h)

private theorem modelPure (x : α) : ModelCheck watch u sp j (pure x) := by
  refine ⟨fun _ _ => Pass.ret,?_⟩
  intro s x t run nd h
  cases run
  exact h

private theorem modelError {diag : Check.Diag} : ModelCheck watch u sp j (throw diag : M α) := by
  refine ⟨fun _ _ => Pass.failure,?_⟩
  intro s x t run
  contradiction

private theorem modelValidation [Support α] (eff : Pass.Safe work)
    (safe : Slots.Safe ((ordinaryName u sp).home j) work)
    (guarded : Keeps (Guard u sp j) work) : ModelCheck watch u sp j work :=
  ⟨eff,fun _ _ _ run nd h => h.step run nd eff safe guarded⟩

theorem temporalArgument {n e} (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) e) (ty d changes) :
    ModelCheck watch u sp j (Check.temporalAt n e ty d true changes) :=
  ⟨(formulaEffects n).temporalAt _ _ _ _ _,fun _ _ _ => ih src⟩

theorem temporalHistory {n e} (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) e) (ty d changes) :
    ModelCheck watch u sp j (do
      Check.historyPredicate (← Check.temporalAt n e ty d true changes) e.sp) := by
  apply ModelCheck.bind (temporalArgument ih src _ _ _)
  intro p
  exact modelValidation (Pass.Safe.historyPredicate _ _) (historyPredicate _ _ _) (Guard.historyPredicate _ _)

theorem temporalBranch {n e} (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) e) (ty d changes) :
    ModelCheck watch u sp j (do
      Check.stateFormula (← Check.temporalAt n e ty d true changes) e.sp
      pure Check.T.branch) := by
  apply ModelCheck.bind (temporalArgument ih src _ _ _)
  intro p
  apply ModelCheck.bind (modelValidation (Pass.Safe.stateFormula p e.sp) (stateFormula _ _ _) (Guard.stateFormula _ _))
  intro _
  exact modelPure _

theorem ModelCheck.members {β : Type} {xs : List α} {init : β}
    {step : α → β → M (ForInStep β)} (body : ∀ i ∈ xs, ∀ a, ModelCheck watch u sp j (step i a)) :
    ModelCheck watch u sp j (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact modelPure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply ModelCheck.bind (body x (.head _) init)
    intro next
    cases next
    · exact modelPure _
    · exact ih (fun i mem => body i (.tail _ mem))

theorem temporalHistoryArgs {n} {args : List Arg} (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) args) (ty d changes) :
    ModelCheck watch u sp j (do
      for i in List.range args.length do
        Check.historyPredicate (← Check.temporalAt n args[i]!.value ty d true changes)
          args[i]!.value.sp
      pure Check.T.past) := by
  apply ModelCheck.bind
  · apply ModelCheck.members
    intro i _ _
    have arg := Good.argValue (Good.bang (i := i) src Good.hole)
    rw [← bind_assoc]
    apply ModelCheck.bind (temporalHistory ih arg ty d changes)
    intro _
    exact modelPure _
  intro _
  exact modelPure _

/-- The fallback of operator dispatch looks up the qualified name again.
Its registered kind determines which checker runs in the declared unit. -/
theorem temporalRegistered {n} (ih : TemporalStep watch u sp n)
    (p : Path) (args : List Arg) (ty d around changes pos msg) :
    ModelCheck watch u sp j (do
      match (← get).callables.get? (← Check.qualify p) with
      | some (.formula item false unit) =>
        if args.isEmpty then
          Check.inUnit unit (Check.temporalAt n (Check.blockTail item.body) ty (d+1) around changes)
        else Check.err pos msg
      | some (.formula item true unit) =>
        if args.isEmpty then
          Check.inUnit unit (Check.fairAt n (Check.blockTail item.body) ty (d+1))
        else Check.err pos msg
      | _ => Check.err pos msg) := by
  constructor
  · have recs := formulaEffects n
    checker_effect
  intro s result t run nd h
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨_,_,read,rest⟩ := bindRun run
  cases qualifyRead read
  split at rest
  · rename_i f unit found
    split at rest
    · exact h.formula (check := fun e => Check.temporalAt n e ty (d+1) around changes) found rest
        (fun _ good _ body eq => ih good body (eq.symm ▸ nd))
    contradiction
  · rename_i f unit found
    split at rest
    · exact h.formula (check := fun e => Check.fairAt n e ty (d+1)) found rest
        (fun _ good _ body eq start => (modelFair good body (eq.symm ▸ nd) start).2)
    contradiction
  contradiction

private theorem modelErr {pos msg} : ModelCheck watch u sp j (Check.err pos msg : M α) :=
  modelError

/-- The probability checker extracts exactly the unnamed argument of
eventually. Only that expression is checked recursively, without a bound. -/
theorem temporalProbability {n} {args : List Arg} (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j) args) (ty d pos) :
    ModelCheck watch u sp j (do
      let [.mk _ a] := args | Check.err pos "a probability property takes one `eventually(P)` argument"
      let goal ← match a.k with
        | .call (.mk (.path ep) _) eargs =>
          if ep.segments.length == 1 && Check.pathText ep == "eventually" then
            match eargs with
            | [.mk none v] => pure v
            | _ => Check.err a.sp "eventually(P) takes one state predicate"
          else Check.err a.sp "a probability property needs `eventually(P)`"
        | _ => Check.err a.sp "a probability property needs `eventually(P)`"
      match ← Check.temporalAt n goal ty d true none with
      | .state true => pure Check.T.prob
      | _ => Check.err goal.sp "probability reachability needs a closed predicate of one state") := by
  split
  case h_2 => exact modelErr
  have outer := (src _ (.head _)).takeArg_mk.ofExpr
  split
  · rename_i ep loc eargs eq
    rw [eq] at outer
    have children := outer.takeExprKind_call.2
    split
    · split
      · have inner := (children _ (.head _)).takeArg_mk
        rw [pure_bind]
        apply ModelCheck.bind (temporalArgument ih inner _ _ _)
        intro result
        split
        · exact modelPure _
        exact modelErr
      · exact modelError
    · exact modelError
  · exact modelError

private theorem modelPositional {args : List Arg}
    (src : Good ((ordinaryName u sp).home j) args) :
    ModelCheck watch u sp j (Check.positional args) := by
  apply modelValidation (Pass.Safe.positional _)
  · unfold Check.positional
    checker_slots
  · guard_effect

private theorem modelGet : ModelCheck watch u sp j get :=
  ⟨fun _ _ => Pass.query,by intro _ _ _ run nd h; cases run; exact h⟩

private theorem modelQualify (p : Path) : ModelCheck watch u sp j (Check.qualify p) :=
  ⟨Pass.Safe.qualify p,by intro _ _ _ run nd h; cases qualifyRead run; exact h⟩

private theorem modelBranching (name changes pos) :
    ModelCheck watch u sp j (Check.branchingOp name changes pos) := by
  apply modelValidation (Pass.Safe.branchingOp _ _ _)
  · unfold Check.branchingOp
    checker_slots
  · guard_effect

private theorem modelFairCall {e : SExpr} (src : Good ((ordinaryName u sp).home j) e)
    (n ty d) : ModelCheck watch u sp j (Check.fairAt n e ty d) :=
  ⟨(formulaEffects n).fairAt _ _ _,fun _ _ _ run nd h => (modelFair src run nd h).2⟩

private theorem modelIf {c : Prop} [Decidable c] {yes no : M α}
    (a : ModelCheck watch u sp j yes) (b : ModelCheck watch u sp j no) :
    ModelCheck watch u sp j (if c then yes else no) := by split <;> assumption

set_option maxHeartbeats 2000000 in
theorem temporalCall {n p pos args loc} (ih : TemporalStep watch u sp n)
    (src : Good ((ordinaryName u sp).home j)
      (Expr.mk (.call (.mk (.path p) pos) args) loc)) (ty d around changes) :
    ModelCheck watch u sp j (Check.temporalAt (n+1) (.mk (.call (.mk (.path p) pos) args) loc)
      ty d around changes) := by
  have inputs := src.ofExpr.takeExprKind_call.2
  have arg (i : Nat) := Good.argValue (Good.bang (i := i) inputs Good.hole)
  rw [Check.temporalAt.eq_def]
  split
  case h_2 impossible => exact (impossible n rfl).elim
  rename_i fuel eq
  cases eq
  by_cases depth : d > 32
  · rw [ite_eq_left depth]
    exact modelError
  rw [ite_eq_right depth]
  apply ModelCheck.bind (modelPositional inputs)
  intro _
  apply ModelCheck.bind modelGet
  intro _
  apply ModelCheck.bind (modelQualify p)
  intro _
  apply modelIf
  · apply modelIf
    · exact modelError
    exact temporalProbability ih inputs ty d loc
  split
  · apply modelIf
    · exact modelError
    apply modelIf <;> apply modelIf
    all_goals first | exact modelError | exact temporalHistoryArgs ih inputs ty d changes
  apply ModelCheck.bind (modelBranching _ _ _)
  intro _
  apply modelIf
  · apply modelIf
    · exact modelError
    exact temporalBranch ih (arg 0) ty d changes
  split
  · apply ModelCheck.bind (temporalArgument ih (arg 0) ty d changes)
    intro _
    split <;> exact modelPure _
  · apply ModelCheck.bind (temporalArgument ih (arg 0) ty d changes)
    intro _
    split
    · exact modelError
    exact modelPure _
  · apply ModelCheck.bind (temporalArgument ih (arg 0) ty d changes)
    intro l
    apply ModelCheck.bind (temporalArgument ih (arg 1) ty d changes)
    intro r
    split
    · apply ModelCheck.bind (modelValidation (Pass.Safe.stateFormula l _) (stateFormula _ _ _) (Guard.stateFormula _ _))
      intro _
      apply ModelCheck.bind (modelValidation (Pass.Safe.stateFormula r _) (stateFormula _ _ _) (Guard.stateFormula _ _))
      intro _
      exact modelPure _
    split
    · exact modelError
    exact modelPure _
  all_goals first
    | exact modelErr
    | exact modelFairCall src n ty d
    | exact temporalRegistered ih p args ty d around changes _ _

/-- Temporal checking preserves the watched resolution and registered
formula support at every budget, including recursive calls across units. -/
theorem modelTemporal (u sp n) : TemporalStep watch u sp n := by
  apply temporalInduction _ n
  intro m ih j p pos args loc ty d around changes s result t src run
  exact (temporalCall ih src ty d around changes).preserve run

private theorem changeBody (h : ModelInputs watch u sp s j) (b : Check.Body) :
    ModelInputs watch u sp {s with body := b} j := by
  refine ⟨?_,⟨h.log.ledger,h.log.signatures,h.log.previous⟩,h.formulas⟩
  cases watch
  · apply State.plain (show State _ _ from h.initial) <;> rfl
  · exact h.initial

/-- The formula body is temporary. Its registrations and resolution
table survive restoration of the surrounding checker body. -/
theorem ModelCheck.withBody (b : Check.Body) (inner : ModelCheck watch u sp j work) :
    ModelCheck watch u sp j (Check.withBody b work) := by
  refine ⟨fun bit r => Pass.Safe.withBody (inner.effect bit r),?_⟩
  intro s x t run nd h
  obtain ⟨_,body,rfl⟩ := Guard.restoreBody run
  exact changeBody (inner.preserve body nd (changeBody h b)) s.body

theorem modelFairnessBody {e : SExpr} (src : Good ((ordinaryName u sp).home j) e) (ty) :
    ModelCheck watch u sp j (Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)) :=
  ModelCheck.withBody _ ⟨(formulaEffects checkDepth).fairnessInAt _ _ _,
    by rintro _ ⟨⟩ _ run nd h; exact modelFairness u sp checkDepth src run nd h⟩

/-- A named property must resolve to a formula. Other properties are
checked inline using the model's current property count for the label. -/
def propertyAt (e : SExpr) (ty : Check.Ty) (count : Nat) : M (String × Check.T) :=
  Check.withBody (Check.freshBody .formula) do
      match e.k with
      | .path p => match (← get).callables.get? (← Check.qualify p) with
        | some (.formula item fairness unit) =>
          let f ← Check.inUnit unit (if fairness then Check.fair (Check.blockTail item.body) ty 0
            else Check.temporal (Check.blockTail item.body) ty 0 false none)
          pure (Check.pathText p, f)
        | some (.fn ..) => Check.err e.sp s!"{Check.pathText p} is a predicate; a property is a fn to `Temporal` or `Fairness`"
        | _ => Check.err e.sp s!"{Check.pathText p} isn't a function to `Temporal` or `Fairness`"
      | _ => pure (s!"property {count + 1}", ← Check.temporal e ty 0 false none)

theorem modelProperty {e : SExpr} (src : Good ((ordinaryName u sp).home j) e)
    (ty) (count : Nat) : ModelCheck watch u sp j (propertyAt e ty count) := by
  unfold propertyAt
  apply ModelCheck.withBody
  split
  · constructor
    · checker_effect
    intro s x t run nd h
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    obtain ⟨_,_,read,rest⟩ := bindRun run
    cases qualifyRead read
    split at rest <;> try contradiction
    rename_i item fairness unit found
    obtain ⟨_,_,inside,last⟩ := bindRun rest
    cases last
    cases fairness
    · exact h.formula (check := fun a => Check.temporal a ty 0 false none) found inside
        (fun _ good _ body eq => modelTemporal u sp checkDepth good body (eq.symm ▸ nd))
    exact h.formula (check := fun a => Check.fair a ty 0) found inside
      (fun _ good _ body eq start => (modelFair (n := checkDepth) good body (eq.symm ▸ nd) start).2)
  · apply ModelCheck.bind (work := Check.temporal e ty 0 false none)
    · exact ⟨Pass.Safe.temporal _ _ _ _ _,fun _ _ _ run => modelTemporal u sp checkDepth src run⟩
    intro _
    exact modelPure _

private theorem fairnessItemsGood {settings : List (String × SExpr)}
    (src : Good ((ordinaryName u sp).home j) settings) :
    Good ((ordinaryName u sp).home j) (((settings.lookup "fairness").map Check.listOf).getD []) :=
  Good.getD (Good.optionMap (Good.lookup src) (fun _ good => Good.listOf good)) Good.nil

private theorem fairnessLoopCheck {settings : List (String × SExpr)}
    (src : Good ((ordinaryName u sp).home j) settings) (ty) :
    ModelCheck watch u sp j (forIn ((settings.lookup "fairness").map Check.listOf |>.getD [])
      PUnit.unit fun e _ => do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)
        pure (.yield PUnit.unit)) := by
  apply ModelCheck.members
  intro e mem _
  apply ModelCheck.bind (modelFairnessBody (fairnessItemsGood src e mem) ty)
  intro _
  exact modelPure _

theorem modelFairnessList {settings : List (String × SExpr)}
    (src : Good ((ordinaryName u sp).home j) settings) (ty) :
    ModelCheck watch u sp j (do
      for e in ((settings.lookup "fairness").map Check.listOf).getD [] do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)) := by
  apply ModelCheck.bind (fairnessLoopCheck src ty)
  intro _
  exact modelPure _

theorem refinementFairnessList {settings : List (String × SExpr)}
    (src : Good ((ordinaryName u sp).home j) settings) (ty) :
    ModelCheck watch u sp j (do
      let mut n := 0
      for e in ((settings.lookup "fairness").map Check.listOf).getD [] do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)
        n := n + 1
      pure n) := by
  apply ModelCheck.bind
  · apply ModelCheck.members
    intro e mem _
    apply ModelCheck.bind (modelFairnessBody (fairnessItemsGood src e mem) ty)
    intro _
    exact modelPure _
  intro _
  exact modelPure _

def propertyLoop (v : SExpr) (ty : Check.Ty) (info : Check.ModelInfo) :=
  forIn (Check.listOf v) info fun e info => do
    let (name, formula) ← propertyAt e ty info.properties.length
    if formula.subformulas.tail.any (fun | .prob => true | _ => false) then
      Check.err e.sp "a probability assertion must be the whole property"
    match formula with
    | .branch | .always .past => pure ()
    | _ =>
      if formula.subformulas.any Check.T.isPast then
        Check.err e.sp "past-time predicates need a whole property of the form always(history)"
    pure (.yield {info with properties := info.properties ++ [name]})

theorem modelProperties {v : SExpr} (src : Good ((ordinaryName u sp).home j) v) (ty info) :
    ModelCheck watch u sp j (propertyLoop v ty info) := by
  unfold propertyLoop
  apply ModelCheck.members
  intro e mem acc
  apply ModelCheck.bind (modelProperty (Good.listOf src e mem) ty acc.properties.length)
  rintro ⟨name,formula⟩
  apply modelIf
  · exact modelError
  split
  all_goals repeat' first | exact modelError | exact modelPure _ | apply modelIf

theorem ModelCheck.inUnit {unit} (inner : ModelCheck watch u sp unit work) :
    ModelCheck watch u sp j (Check.inUnit unit work) := by
  refine ⟨fun bit _ => Pass.underUnit (inner.effect bit _),?_⟩
  intro s x t run nd h
  exact h.inUnit run (fun _ body eq => inner.preserve body (eq.symm ▸ nd))

theorem modelSpecFairness {unit} {settings : List (String × SExpr)}
    (src : Good ((ordinaryName u sp).home unit) settings) (ty) :
    ModelCheck watch u sp j (Check.inUnit unit do
      for e in ((settings.lookup "fairness").map Check.listOf).getD [] do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)) :=
  (modelFairnessList src ty).inUnit

/-- Qualification reads the caller's imports. The selected spec carries
its own unit for checking every expression taken from its entries. -/
theorem modelFindSpec {p item unit} (h : ModelInputs watch u sp s j)
    (run : (Check.findSpec p).run s = .ok ((item,unit),t)) :
    t = s ∧ Good ((ordinaryName u sp).home unit) item := by
  rw [Check.findSpec,StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨key,_,read,rest⟩ := bindRun run
  cases qualifyRead read
  split at rest
  · rename_i row found
    cases rest
    exact ⟨rfl,h.initial.specs key _ found⟩
  contradiction

theorem modelSpecSettings {item : SpecItem} {unit settings}
    (src : Good ((ordinaryName u sp).home unit) item)
    (run : (Check.specSettings item unit).run s = .ok (settings,t)) :
    t = s ∧ Good ((ordinaryName u sp).home unit) settings := by
  rw [Check.specSettings,StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨_,_,loop,last⟩ := bindRun run
  cases last
  refine readSettings loop (Good ((ordinaryName u sp).home unit)) Good.nil ?_
  intro e mem acc y z good one
  have input := src.specEntries e mem
  cases e <;> dsimp only at one <;> try (cases one; exact ⟨rfl,good⟩)
  split at one
  · contradiction
  split at one
  · contradiction
  cases one
  exact ⟨rfl,Good.append good (Good.cons ⟨trivial,input⟩ Good.nil)⟩

private theorem checkContinuation (run : work.run s = .ok (x,t))
    (h : ModelInputs watch u sp s j) (nd : t.callableOrder.Nodup)
    (checked : ModelCheck watch u sp j work) : ModelInputs watch u sp t j :=
  checked.preserve run nd h

-- Updating refinement, state type or expectation metadata leaves the
-- registration, source and recording fields definitionally unchanged.
local macro "model_update" : tactic => `(tactic| (
  apply modelValidation
  · intro bit base
    apply Pass.changeState
    intro b
    exact ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,rfl,
      .same rfl rfl,id,(fun _ => .same rfl rfl rfl rfl rfl rfl rfl),
      .same rfl rfl,.same rfl rfl rfl,rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl,fun _ => .same rfl⟩
  · apply Slots.modifyState
    intro b held
    apply held.plain <;> rfl
  · guard_effect))

/-- Both the behavior and the counted fairness loop run in the spec's unit.
The refinement map is qualified in the caller's unit, including when
the checker saves the refinement for translation. -/
theorem modelRefinement (r : Refinement) (ty) :
    ModelCheck watch u sp j (Check.refinement r ty) := by
  refine ⟨Pass.Safe.refinement _ _,?_⟩
  intro s x t run nd h
  unfold Check.refinement at run
  obtain ⟨⟨item,unit⟩,_,find,rest⟩ := bindRun run
  obtain ⟨rfl,src⟩ := modelFindSpec h find
  obtain ⟨settings,_,read,tail⟩ := bindRun rest
  obtain ⟨rfl,values⟩ := modelSpecSettings src read
  apply checkContinuation tail h nd
  apply ModelCheck.bind (ModelCheck.inUnit (modelValidation (Pass.Safe.behavior _ _ _)
    (modelBehavior "spec" item.name values) (Guard.behavior values _ _)))
  rintro ⟨ik,nk,high⟩
  apply ModelCheck.bind modelGet
  intro current
  apply modelIf
  case' a =>
    apply ModelCheck.bind (modelQualify r.map)
    intro key
    apply ModelCheck.bind
    · model_update
    intro _
  all_goals
    apply ModelCheck.bind (ModelCheck.inUnit (refinementFairnessList values high))
    intro nf
    constructor
    · checker_effect
    intro start result finish last _ before
    rw [StateT.run_bind,StateT.run_get,pure_bind] at last
    obtain ⟨_,_,path,done⟩ := bindRun last
    cases qualifyRead path
    dsimp only at done
    repeat' first | split at done | (cases done; exact before)
                  | (obtain ⟨_,_,_,bad⟩ := bindRun done; contradiction)

def refinementLoop (rs : List Refinement) (ty : Check.Ty) (info : Check.ModelInfo) :=
  forIn rs info fun r acc => do
    let (props, steps) ← Check.refinement r ty
    pure (.yield { acc with
      properties := acc.properties ++ props
      stepProperties := acc.stepProperties ++ [steps] })

theorem modelRefinements (rs ty info) : ModelCheck watch u sp j (refinementLoop rs ty info) := by
  unfold refinementLoop
  apply ModelCheck.members
  intro r _ acc
  apply ModelCheck.bind (modelRefinement r ty)
  rintro ⟨props,steps⟩
  exact modelPure _

theorem modelFinish (rs ty info) (settings : List (String × SExpr)) (noSt) :
    ModelCheck watch u sp j (do
      let out ← refinementLoop rs ty info
      if let some v := settings.lookup "expect" then
        let x ← Check.expectSetting v out noSt
        modify fun s => { s with expect := x }
      pure out) := by
  apply ModelCheck.bind (modelRefinements rs ty info)
  intro out
  split
  · apply ModelCheck.bind (modelValidation (Pass.Safe.expectSetting _ _ _) (modelExpectation _ _ _) (Guard.expectSetting _ _ _))
    intro x
    apply ModelCheck.bind
    · model_update
    intro _
    exact modelPure _
  exact modelPure _

abbrev SpecChoice := Option (Slots.Entries × Nat × SpecItem)

/-- Property checking uses the model unit. Only the selected spec's
fairness list moves to its declared unit before refinement processing. -/
def modelSuffix (settings : Slots.Entries) (choice : SpecChoice) (rs : List Refinement)
    (ty : Check.Ty) (noSt : Bool) (initial : Check.ModelInfo) : M Check.ModelInfo := do
  let mut info := initial
  if let some v := settings.lookup "properties" then
    info ← propertyLoop v ty info
  match choice with
  | some (ss, unit, _) => Check.inUnit unit do
      for e in ((ss.lookup "fairness").map Check.listOf).getD [] do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)
  | none =>
    for e in ((settings.lookup "fairness").map Check.listOf).getD [] do
      Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)
  info ← refinementLoop rs ty info
  if let some v := settings.lookup "expect" then
    let x ← Check.expectSetting v info noSt
    modify fun s => { s with expect := x }
  pure info

theorem modelChecks {settings : Slots.Entries} {choice : SpecChoice}
    (src : Good ((ordinaryName u sp).home j) settings)
    (selected : Good ((ordinaryName u sp).home j) choice) (rs ty noSt info) :
    ModelCheck watch u sp j (modelSuffix settings choice rs ty noSt info) := by
  unfold modelSuffix
  dsimp only
  split
  case' h_1 v found =>
    apply ModelCheck.bind (modelProperties (Good.lookup src v found) ty info)
    intro next
  all_goals
    split
    · rename_i ss unit item
      have values : Good ((ordinaryName u sp).home unit) ss := selected.unsome.1
      apply ModelCheck.bind (modelSpecFairness values ty)
      intro _
      exact modelFinish rs ty _ settings noSt
    · apply ModelCheck.bind (fairnessLoopCheck src ty)
      intro _
      exact modelFinish rs ty _ settings noSt

/-- Recover the selected spec at the continuation of lowerModel. The
conflict checks and both spec reads leave the starting state unchanged. -/
theorem modelSelectSpec {settings : Slots.Entries} {spec : Option Path}
    {next : SpecChoice → M α} (h : ModelInputs watch u sp s j)
    (run : (match spec with
      | some p => do
        for key in ["init", "next", "fairness"] do
          if let some e := settings.lookup key then
            Check.err e.sp s!"the model's spec, {Check.pathText p}, gives its {key}"
        let (item, unit) ← Check.findSpec p
        let choice ← pure (some (← Check.specSettings item unit, unit, item))
        next choice
      | none => do
        let choice ← pure none
        next choice : M α).run s = .ok (x,t)) :
    ∃ choice, Good ((ordinaryName u sp).home j) choice ∧ (next choice).run s = .ok (x,t) := by
  split at run
  · obtain ⟨⟨⟩,_,loop,tail⟩ := bindRun run
    obtain ⟨rfl,_⟩ := readSettings loop (fun _ => True) trivial (by
      intro key _ _ _ _ _ one
      split at one
      · contradiction
      cases one
      exact ⟨rfl,trivial⟩)
    obtain ⟨⟨item,unit⟩,_,find,rest⟩ := bindRun tail
    obtain ⟨rfl,src⟩ := modelFindSpec h find
    obtain ⟨ss,_,read,last⟩ := bindRun rest
    obtain ⟨rfl,values⟩ := modelSpecSettings src read
    rw [pure_bind] at last
    exact ⟨some (ss,unit,item),Good.some ⟨values,src⟩,last⟩
  · rw [pure_bind] at run
    exact ⟨none,Good.none,run⟩

abbrev ModelEntries := Check.ModelInfo × Slots.Entries × Option Path × List Refinement

open Check (err settingKeys) in
def modelEntryLoop (resolver : SExpr → M (List Check.Contract)) (entries : List ModelEntry) :
    M ModelEntries :=
  forIn entries (({} : Check.ModelInfo), [], none, []) fun e acc => do
    let (info,settings,spec,refinements) := acc
    match e with
    | .set k v _ =>
      if k.text == "contracts" then
        unless false do err k.span "`contracts` requires --contract-feasibility"
        let info := { info with contracts := ← resolver v }
        return .yield (info,settings,spec,refinements)
      if !settingKeys.contains k.text then
        err k.span s!"a model has no setting {k.text}; it has {", ".intercalate settingKeys}, spec and refines"
      if (settings.lookup k.text).isSome then err k.span s!"{k.text} is set twice"
      return .yield (info,settings ++ [(k.text,v)],spec,refinements)
    | .spec p sp =>
      if spec.isSome then err sp "spec is set twice"
      return .yield (info,settings,some p,refinements)
    | .refines rs sp =>
      if !refinements.isEmpty then err sp "refines is set twice"
      return .yield (info,settings,spec,rs)
    | _ => return .yield acc

/-- With experimental checks disabled, the loop rejects contracts before
the private resolver runs. All accepted settings come from the model. -/
theorem modelEntries {resolver out} (h : ModelInputs watch u sp s)
    (run : (modelEntryLoop resolver s.model.entries).run s = .ok (out,t)) :
    t = s ∧ Good ((ordinaryName u sp).home 0) out.2.1 := by
  unfold modelEntryLoop at run
  refine readSettings run (fun acc => Good ((ordinaryName u sp).home 0) acc.2.1) Good.nil ?_
  intro e mem acc y z good one
  have entry := h.initial.settingsSource.settings e mem
  cases e <;> dsimp only at one
  all_goals repeat' first | split at one | contradiction
  all_goals cases one
  all_goals first | exact ⟨rfl,good⟩ | exact ⟨rfl,Good.append good (Good.cons ⟨trivial,entry⟩ Good.nil)⟩

/-- The selected spec owns both behavior actions. With no spec, the
checker uses the model's actions or its assumptions-only branch. -/
theorem modelBehaviorChoice {settings : Slots.Entries} {choice : SpecChoice}
    {rs : List Refinement} {name : Ident} {noSt : Bool}
    {next : String × String × Check.Ty → M α}
    (src : Good ((ordinaryName u sp).home j) settings)
    (selected : Good ((ordinaryName u sp).home j) choice)
    (after : ∀ x, ModelCheck watch u sp j (next x)) :
    ModelCheck watch u sp j (match choice with
      | some (ss,unit,item) => Check.inUnit unit (Check.behavior ss "spec" item.name) >>= next
      | none => if noSt then Check.noStates settings rs >>= next
        else Check.behavior settings "model" name >>= next) := by
  rcases choice with _ | ⟨ss,unit,item⟩
  · apply modelIf
    · exact ModelCheck.bind (modelValidation (Pass.Safe.noStates _ _) (modelNoStates _ _) (Guard.noStates _ _)) after
    exact ModelCheck.bind (modelValidation (Pass.Safe.behavior _ _ _) (modelBehavior _ _ src) (Guard.behavior src _ _)) after
  have values : Good ((ordinaryName u sp).home unit) ss := selected.unsome.1
  exact ModelCheck.bind (ModelCheck.inUnit (modelValidation (Pass.Safe.behavior _ _ _)
    (modelBehavior "spec" item.name values) (Guard.behavior values _ _))) after

theorem modelStateType (ty : Check.Ty) :
    ModelCheck watch u sp j (modify fun s => {s with stateTy := some ty}) := by
  model_update

private theorem checkCallable {e : SExpr} (src : Good ((ordinaryName u sp).home j) e)
    (key) : ModelCheck watch u sp j (Check.callable e key) :=
  modelValidation (Pass.Safe.callable _ _) (modelCallable _ src) (Guard.callable src _)

private theorem checkActions {e : SExpr} (src : Good ((ordinaryName u sp).home j) e)
    (key init next ty) : ModelCheck watch u sp j (Check.actionsOf e key init next ty) :=
  modelValidation (Pass.Safe.actionsOf _ _ _ _ _) (modelActions _ _ _ _ src) (Guard.actionsOf src _ _ _ _)

/-- This single collector covers the five predicate settings, including
the two-state checks for step properties and step constraints. -/
def predicateSettings (settings : Slots.Entries) (ty : Check.Ty) (key : String)
    (states : Nat) : M (List String) := do
    let some v := settings.lookup key | return []
    let mut ids : List String := []
    for e in Check.listOf v do
      let (name, c) ← Check.callable e key
      let sig := if states == 1 then "fn(self) -> Bool" else "fn(self, next: State) -> Bool"
      let msg := s!"{name} must be {sig} to be one of the {key}"
      match c with
      | .fn ps _ =>
        if ps.length == states && ps.all (· == ty) then ids := ids ++ [name]
        else Check.err e.sp msg
      | _ => Check.err e.sp msg
    return ids

theorem modelPredicates {settings : Slots.Entries}
    (src : Good ((ordinaryName u sp).home j) settings) (ty key states) :
    ModelCheck watch u sp j (predicateSettings settings ty key states) := by
  unfold predicateSettings
  split
  · rename_i v hit
    apply ModelCheck.bind
    · apply ModelCheck.members
      intro e mem ids
      have good := Good.listOf (Good.lookup src v hit) e mem
      apply ModelCheck.bind (checkCallable good key)
      rintro ⟨_,_⟩
      repeat' first | exact modelPure _ | exact modelError | split
    intro _
    exact modelPure _
  exact modelPure _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Follow the same checker continuations as induct-expr's modelLowering,
retaining the watched resolution along with the formula registration log. -/
theorem modelLowering (u sp) : ModelCheck watch u sp 0 (Check.lowerModel false) := by
  refine ⟨Pass.Safe.lowerModel false,?_⟩
  intro s info t run nd h
  unfold Check.lowerModel at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨result,_,loop,rest⟩ := bindRun run
  clear run
  obtain ⟨rfl,model⟩ := modelEntries h loop
  obtain ⟨choice,spec,after⟩ := modelSelectSpec h rest
  clear rest loop
  apply checkContinuation after h nd
  clear after
  apply modelBehaviorChoice model spec
  rintro ⟨init,next,ty⟩
  apply ModelCheck.bind (modelStateType ty)
  intro _
  extract_lets hidden inputs predicates fairness terminal checks assumptions shape log enabled actions
  have properties : ∀ i, ModelCheck watch u sp 0 (terminal () i) := by
    intro i
    unfold terminal
    extract_lets props
    have saved : ∀ x, ModelCheck watch u sp 0 (props x) := by
      intro x
      unfold props fairness
      exact modelChecks model spec _ ty _ _
    split
    · rename_i v hit
      dsimp only
      apply modelIf
      · exact modelError
      apply ModelCheck.bind (checkCallable (Good.lookup model v hit) "terminal")
      rintro ⟨_,_⟩
      repeat' first | exact saved () | exact modelError | split
    exact saved ()
  have pred : ∀ key n, ModelCheck watch u sp 0 (predicates key n) := by
    intro key n
    exact modelPredicates model ty key n
  have collect : ∀ i, ModelCheck watch u sp 0 (checks () i) := by
    intro i
    unfold checks
    iterate 5
      apply ModelCheck.bind (pred _ _)
      intro _
    extract_lets deadlock symmetry
    have flag : ModelCheck watch u sp 0 (deadlock ()) := by
      unfold deadlock
      repeat' first | exact properties _ | exact modelError | split
    have atoms : ModelCheck watch u sp 0 (symmetry ()) := by
      unfold symmetry
      split
      · apply ModelCheck.bind
        · apply ModelCheck.members
          intro e _ _
          split
          · apply ModelCheck.bind modelGet
            intro _
            apply ModelCheck.bind (modelQualify _)
            intro _
            split
            · apply ModelCheck.bind
              · unfold Check.defOf
                apply ModelCheck.bind modelGet
                intro _
                exact modelPure _
              intro _
              split
              · exact modelPure _
              exact modelError
            exact modelError
          exact modelError
        intro _
        exact flag
      exact flag
    split
    · rename_i v hit
      apply ModelCheck.bind (checkCallable (Good.lookup model v hit) "view")
      rintro ⟨_,_⟩
      repeat' first | exact atoms | exact modelError | split
    exact atoms
  have assume : ModelCheck watch u sp 0 (assumptions ()) := by
    unfold assumptions
    split
    · rename_i v hit
      apply ModelCheck.bind _ collect
      apply ModelCheck.members
      intro e mem _
      apply ModelCheck.bind (checkCallable (Good.listOf (Good.lookup model v hit) e mem) _)
      rintro ⟨_,_⟩
      repeat' first | exact modelPure _ | exact modelError | split
    exact collect _
  have logs : ModelCheck watch u sp 0 (log ()) := by
    unfold log
    split
    · rename_i v hit
      split
      · apply ModelCheck.bind (checkCallable (Good.lookup model v hit) "log")
        rintro ⟨_,_⟩
        repeat' first | exact assume | exact modelError | split
      exact modelError
    exact assume
  have io : ∀ xs, ModelCheck watch u sp 0 (actions () xs) := by
    intro xs
    unfold actions
    extract_lets env
    have environment : ∀ flag, ModelCheck watch u sp 0 (env () flag) := by
      intro flag
      unfold env
      split
      · rename_i v hit
        apply modelIf
        · exact modelError
        apply ModelCheck.bind (checkActions (Good.lookup model v hit) _ _ _ _)
        intro _
        split
        · exact modelError
        exact logs
      exact logs
    split
    · rename_i v hit
      apply ModelCheck.bind (checkActions (Good.lookup model v hit) _ _ _ _)
      intro _
      split
      · exact modelError
      exact environment enabled
    exact environment inputs
  split
  · rename_i v hit
    exact ModelCheck.bind (checkActions (Good.lookup model v hit) _ _ _ _) io
  exact io hidden

open BodyLimits.Occurrence

variable {g : Graph} {model : String} {st : St} {w : History g model st}
  {rs : BodyLimits.RequestRoots st} {v : BodyHistory.Visit} {q : BodyHistory.Block}

/-- The late drain and final checker output supply distinctness at the
model exit. No order or registration assumption is needed from a caller. -/
theorem modelExit (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (h : ModelInputs watch u sp p.defined j) : watch.Holds u sp j p.lowered := by
  have nd := (Pass.logs p).2.1.unique
    (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
  exact ((modelLowering (watch := watch) u sp).inUnit.preserve p.model nd.order h).initial

/-- After the whole recorded run, only the selected direct block's own
preservation proof is needed. Queued visits require no ordinary proof. -/
theorem ordinaryAbsent (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution)
    (keep : v ∈ p.direct → ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
      State (ordinaryAt v q (home v.job) sp) q.start →
      State (ordinaryAt v q (home v.job) sp) z) :
    st.resAt.get? (home v.job,sp.lo,sp.hi) = none :=
  afterModel p (modelExit p selected (modelInputs p selected mem hit cost keep))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
