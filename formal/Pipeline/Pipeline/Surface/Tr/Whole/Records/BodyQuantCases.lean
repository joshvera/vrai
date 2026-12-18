import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage
import Pipeline.Surface.Tr.Whole.Records.BodyQuantCalls
import Pipeline.Surface.Tr.Whole.Records.BodyQuantParent
import Pipeline.Surface.Tr.Whole.Records.BodyQuantEntries
import Pipeline.Surface.Tr.Whole.Records.BodyQuantProbe
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRhsSlots

/-! F0019, #440. Connect quantified and collection values to the
remaining branches of the shared reached expression induction. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots Scanned)
variable {st : St} {rs : RequestRoots st}

open BodyExpr (ExprReached Descent Pending Ready)

section Recording
open BodyLayout (InsideValue)
variable {c : Cx} {e : SExpr} {b z : St} {d n : Nat} {w : Option Check.Ty}

theorem statementDepth {tail step xs Γ}
    (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) : d = checkDepth-1 := by
  induction path <;> first | rfl | assumption

/-- A statement value is checked at one of the first two levels.
Only recursive expression edges can lead to a lower depth. -/
def PendingWrite (d : Nat) : Prop := d < checkDepth-2

/-- Keep exactly the statement witnesses used to protect a value
and its descendants. A nested path can change the target scope. -/
private inductive StatementVisit (rs : RequestRoots st) (c : Cx) :
    Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | root {g m step r b d u x w fuel}
      (checked : Check.checkModel g m true = .ok st)
      (entry : BodyEntry.Entry rs step r b c (.graph g m))
      (pos : BodyExpr.RootSite rs r b step d u x w fuel) :
      StatementVisit rs c d u x w fuel
  | predicate {i b x n Γ} (site : BodyStmt.StmtReached rs false i b [] x n Γ c) :
      StatementVisit rs c i b x (some .bool) n
  | returned {i b z x n Γ} (site : BodyStmt.StmtReached rs true (i+1) b [] x (n+1) Γ c)
      (ordinary : BodyExpr.Ordinary x) (probe : (Check.actionCallAt i x).run b = .ok (none,z)) :
      StatementVisit rs c i z x (some rs.state) n
  | guard {i b x s ss tail n Γ}
      (site : BodyStmt.StmtReached rs true (i+1) b (.require x s :: ss) tail (n+1) Γ c) :
      StatementVisit rs c i b x (some .bool) n
  | guardLet {i b p x s ss tail n Γ}
      (site : BodyStmt.StmtReached rs true (i+1) b (.requireLet p x s :: ss) tail n Γ c) :
      StatementVisit rs c i b x none n

set_option maxHeartbeats 1000000 in
private theorem visitPosition {actual}
    (path : BodyExpr.VisitPath rs c actual d b e w n) :
    d ≤ checkDepth-1 ∧ (actual = true → PendingWrite d ∨ StatementVisit rs c d b e w n) := by
  unfold PendingWrite
  induction path
  case root checked entry pos =>
    exact ⟨by cases pos <;> omega,fun _ => .inr (.root checked entry pos)⟩
  case predicate site =>
    exact ⟨Nat.le_of_eq (statementDepth site.path),fun _ => .inr (.predicate site)⟩
  case guard site =>
    exact ⟨by have := statementDepth site.path; omega,fun _ => .inr (.guard site)⟩
  case guardLet site =>
    exact ⟨by have := statementDepth site.path; omega,fun _ => .inr (.guardLet site)⟩
  case returned site ordinary miss =>
    exact ⟨by have := statementDepth site.path; omega,fun _ => .inr (.returned site ordinary miss)⟩
  case arithLeft left ih | logicLeft left ih =>
    cases left <;> refine ⟨by omega,fun eq => .inl ?_⟩ <;> have := eq_of_beq eq <;> omega
  all_goals
    first
      | exact ⟨by omega,fun _ => .inl (by omega)⟩
      | case typedPrefix => exact ⟨by omega,nofun⟩
      | case argument =>
          rename_i pos _ _ _ _
          cases pos <;> exact ⟨by omega,fun _ => .inl (by omega)⟩
      | case heldField =>
          rename_i pos _ _ _
          have bound {c sp i b kind w n j a x t m}
              (slot : BodyExpr.Slot c sp i b kind w n j a x t m) : j + 3 ≤ i := by
            cases slot <;> omega
          have := bound pos
          exact ⟨by omega,fun _ => .inl (by omega)⟩
      | rename_i order _
        cases order <;> exact ⟨by omega,fun _ => .inl (by omega)⟩

/-- The shallow portion of the value induction already carries
the actual full check, including a returned action's probe. -/
theorem statementBoundary (path : BodyExpr.ValuePath rs c d b e w n)
    (shallow : ¬ PendingWrite d) : BodyExpr.Boundary rs c d b e w := by
  exact ((path.location.2 rfl).resolve_right (by unfold PendingWrite at shallow; omega)).1

/-- At action depth the reached value belongs either to a guard or
to an ordinary return after a missed probe. Retain the pre-probe state
and the suffix fuel even when both sites expect the same type. -/
theorem actionValuePath (path : BodyExpr.ValuePath rs c d b e w n)
    (depth : d = checkDepth-2) (want : w ≠ none) :
    (w = some .bool ∧ ∃ tail s rest Δ,
      BodyStmt.StmtPath rs tail true (d+1) b (.require e s :: rest) (n+1) Δ c) ∨
    (w = some rs.state ∧ BodyExpr.Ordinary e ∧ ∃ a Δ,
      BodyStmt.StmtPath rs e true (d+1) a [] (n+1) Δ c ∧
        (Check.actionCallAt d e).run a = .ok (none,b)) := by
  have levels : checkDepth-1 ≠ checkDepth-2 := by decide
  have shallow : ¬ PendingWrite d := by unfold PendingWrite; omega
  cases ((visitPosition path).2 rfl).resolve_left shallow with
  | root checked entry pos =>
    obtain ⟨history⟩ := BodyHistory.checkedHistory checked
    have replay := BodyStmt.stateEntry history
      (BodyHistory.recordingStartOfStable (w := history) (BodyHistory.resolvedInputStability history)) entry
    cases pos with
    | predicate => exact (levels depth).elim
    | firstLet => contradiction
    | returned body form miss => exact .inr ⟨rfl,form,_,fun _ => none,.root replay body,miss⟩
    | guard body => exact .inl ⟨rfl,_,_,_,fun _ => none,.root replay body⟩
  | predicate site => exact (levels ((statementDepth site.path).symm.trans depth)).elim
  | returned site form miss => exact .inr ⟨rfl,form,_,_,site.path,miss⟩
  | guard site => exact .inl ⟨rfl,_,_,_,_,site.path⟩
  | guardLet => contradiction

/-- At action depth a Boolean expectation identifies a guard. The
selected action returns the model state, and predicate tails and
nested expression visits have different checker depths. Keep the
actual translator fuel of both root and suffix guards. -/
theorem guardPath (state : rs.state ≠ .bool) (path : BodyExpr.ValuePath rs c d b e w n)
    (depth : d = checkDepth-2) (want : w = some .bool) :
    ∃ tail s rest Δ, BodyStmt.StmtPath rs tail true (d+1) b (.require e s :: rest) (n+1) Δ c := by
  rcases actionValuePath path depth (by simp [want]) with guard | returned
  · exact guard.2
  exact (state (Option.some.inj (returned.1.symm.trans want))).elim

/-- At predicate depth, the Boolean expectation rules out the first
let. Recover the exact value suffix, including the fuel after earlier
bindings. No model-state assumption is needed at this depth. -/
theorem predicatePath (path : BodyExpr.ValuePath rs c d b e w n)
    (depth : d = checkDepth-1) (want : w = some .bool) :
    ∃ Δ, BodyStmt.StmtPath rs e false d b [] n Δ c := by
  have levels : checkDepth-2 ≠ checkDepth-1 := by decide
  have later : d+1 ≠ checkDepth-1 := by omega
  have shallow : ¬ PendingWrite d := by unfold PendingWrite; omega
  cases ((visitPosition path).2 rfl).resolve_left shallow with
  | root checked entry pos =>
    cases pos with
    | firstLet => contradiction
    | returned | guard => exact (levels depth).elim
    | predicate body =>
      obtain ⟨history⟩ := BodyHistory.checkedHistory checked
      have replay := BodyStmt.stateEntry history
        (BodyHistory.recordingStartOfStable (w := history) (BodyHistory.resolvedInputStability history)) entry
      exact ⟨fun _ => none,.root replay body⟩
  | predicate site => exact ⟨_,site.path⟩
  | returned site _ _ | guard site => exact (later (statementDepth site.path)).elim
  | guardLet => contradiction

private theorem rootSlot {g : Graph} {model : String} {r : BodyLimits.Root}
    {ss tail s}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (entry : BodyEntry.Entry rs false r b c (.graph g model))
    (body : r.fn.body = .mk ss tail s)
    (slot : BodyStmt.SlotInSuffix e z .bool tail false (checkDepth-1) b ss) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  have replay := BodyStmt.stateEntry history
    (BodyHistory.recordingStartOfStable (w := history) (BodyHistory.resolvedInputStability history)) entry
  have path := BodyStmt.StmtPath.root (Γ := fun _ => none) replay body
  obtain ⟨_,_,_,_,req,pick,visit,occ,ctx⟩ := path.slot history selected slot
  have keep := (BodyHistory.committedExpressionSlot history selected scan req pick visit occ).2
  change BodyStmt.TypeWrite.Survives (BodyStmt.caller c) z e.sp
  rw [ctx]
  exact keep

section Statements
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyStmt (Suffixes StmtPath)
variable {xs : List SStmt} {tail : SExpr} {ret : Check.Ty}

/-- Syntactic cases whose checks leave both coercion tables unchanged.
This makes no assumption about the destinations already recorded. -/
inductive LiteralCheck : SExpr → Prop where
  | tree {x} (literal : LiteralTree (fun _ => True) x) : LiteralCheck x
  | bitVec {text sp} : LiteralCheck (.mk (.bitVec text) sp)
  | member {l r sp}
      (probe : LiteralTree (fun _ => True) l ∨ ∃ text pos, l = .mk (.bitVec text) pos)
      (domain : LiteralTree (fun _ => True) r) :
      LiteralCheck (.mk (.binary .in_ l r) sp)

theorem LiteralCheck.tables {v : Check.V} (h : LiteralCheck e)
    (run : (Check.exprAt d e w).run b = .ok (v,z)) :
    z.wantAt = b.wantAt ∧ z.monoWant = b.monoWant := by
  cases h with
  | tree literal => exact literal.tables run
  | bitVec => exact checkedProbeTables (plain := fun _ => True) (.inr ⟨_,_,rfl⟩) run
  | member probe domain =>
    obtain ⟨j,_,_,_,visit⟩ := BodyExpr.traceExpr run
    have body := visit.body
    match j with
    | 0 => rw [Check.exprBodyAt] at body; contradiction
    | 1 =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [_root_.Surface.Expr.k,Check.binaryAt] at body
      contradiction
    | _+2 => exact membershipTables visit probe domain

def LiteralLet : SStmt → Prop
  | .let_ _ none rhs _ => LiteralCheck rhs
  | _ => False

private theorem bindingTables (writes : List BodyBindings.Write) (s : St) :
    (writes.foldl BodyBindings.push s).wantAt = s.wantAt ∧
      (writes.foldl BodyBindings.push s).monoWant = s.monoWant := by
  induction writes generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons w _ ih => exact ih (BodyBindings.push s w)

/-- In a value suffix the checker pushes the pattern's actual writes
after each unannotated RHS. They change scopes only, even on shadowing. -/
theorem literalSuffixTables {v : Check.V}
    (trace : Suffixes d ret tail z false (some v) b xs)
    (lets : ∀ stmt ∈ xs, LiteralLet stmt) (last : LiteralCheck tail) :
    z.wantAt = b.wantAt ∧ z.monoWant = b.monoWant := by
  induction xs generalizing b with
  | nil =>
    cases trace with
    | value run => exact last.tables run
  | cons stmt rest ih =>
    have first := lets stmt List.mem_cons_self
    cases trace with
    | cons _ hd more =>
      obtain ⟨ordinary,mono⟩ := ih more (fun x hx => lets x (List.mem_cons_of_mem _ hx))
      rw [ordinary,mono]
      cases hd with
      | @value _ _ ann _ _ _ _ _ _ read rhs _ post _ =>
        cases ann with
        | some => contradiction
        | none =>
          cases read
          rw [post,(bindingTables _ _).1,(bindingTables _ _).2]
          exact LiteralCheck.tables first rhs

private theorem LiteralCheck.direct (check : LiteralCheck e) :
    BodyExpr.Ordinary e ∧ (∀ i, Check.actionCallAt (i+1) e = pure none) ∧
      ∀ f args, e.k ≠ .call f args := by
  cases check with
  | tree literal =>
    cases literal with
    | atom leaf _ => cases leaf <;> exact ⟨trivial,(fun _ => rfl),fun _ _ h => by cases h⟩
    | set | map => exact ⟨trivial,(fun _ => rfl),fun _ _ h => by cases h⟩
  | bitVec | member => exact ⟨trivial,(fun _ => rfl),fun _ _ h => by cases h⟩

/-- Literal patterns admitted by the guard scan. A numeric pattern
can also be checked against a fixed-width scrutinee. -/
inductive LiteralPattern : _root_.Surface.Pattern → Prop where
  | boolean {q sp} : LiteralPattern (.mk (.bool q) sp)
  | integer {i sp} : LiteralPattern (.mk (.int i) sp)

private theorem LiteralPattern.unchanged {p : _root_.Surface.Pattern} {t pat}
    (literal : LiteralPattern p)
    (run : (Check.patternAt d p t none).run b = .ok (pat,z)) : z = b := by
  cases d with
  | zero => contradiction
  | succ d =>
    cases literal with
    | boolean =>
      rw [Check.patternAt.eq_def] at run
      obtain ⟨_,_,ok,done⟩ := bindRun run
      cases done
      unfold Check.expectTy at ok
      split at ok
      · cases ok; rfl
      · obtain ⟨_,_,_,rest⟩ := bindRun ok
        obtain ⟨_,_,_,bad⟩ := bindRun rest
        contradiction
    | integer =>
      rw [Check.patternAt.eq_def] at run
      obtain ⟨_,_,width,done⟩ := bindRun run
      unfold Check.bvWant at width
      split at width
      · split at width
        · cases width; cases done; rfl
        · obtain ⟨_,_,_,bad⟩ := bindRun width
          contradiction
      · cases width
        simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte] at done
        split at done
        · cases done; rfl
        · obtain ⟨_,_,_,bad⟩ := bindRun done
          contradiction

/-- Action heads for which the checker needs no coercion write. -/
inductive LiteralStep : SStmt → Prop where
  | guard {test sp} (check : LiteralCheck test) : LiteralStep (.require test sp)
  | matching {p rhs sp} (literal : LiteralPattern p) (check : LiteralCheck rhs) :
      LiteralStep (.requireLet p rhs sp)
  | binding {p rhs sp} (check : LiteralCheck rhs) : LiteralStep (.let_ p none rhs sp)
  | draw {x one : _root_.Surface.Ident} {path pat pos fn arg site sp}
      (name : one.text = "one_of") (domain : LiteralTree (fun _ => True) arg) :
      LiteralStep (.let_ (.mk (.path ⟨[x],path⟩) pat) none
        (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none arg]) site) sp)

private theorem LiteralStep.tables {stmt : SStmt} (ok : LiteralStep stmt)
    (run : (Check.stepStmtAt d stmt).run b = .ok ((),z))
    (head : BodyStmt.Head b z true d stmt) :
    z.wantAt = b.wantAt ∧ z.monoWant = b.monoWant := by
  cases ok with
  | guard check =>
    cases head with
    | guard test => exact check.tables test
  | matching literal check =>
    cases head with
    | matching rhs pattern missing =>
      rw [BodyStmt.missingState missing,literal.unchanged pattern]
      exact check.tables rhs
  | binding check =>
    obtain ⟨_,negative,notCall⟩ := check.direct
    cases head with
    | @step j _ _ _ _ _ _ _ _ _ read intro post =>
      cases read
      rw [post,(bindingTables _ _).1,(bindingTables _ _).2]
      cases intro with
      | value probe rhs =>
        cases j with
        | zero => contradiction
        | succ j =>
          rw [negative] at probe
          cases probe
          exact check.tables rhs
      | choice draw =>
        obtain ⟨_,eq⟩ := draw
        exact False.elim (notCall _ _ eq)
      | action probe | destruct probe =>
        cases j with
        | zero => contradiction
        | succ j => rw [negative] at probe; cases probe
  | draw name domain =>
    cases d with
    | zero => contradiction
    | succ j =>
      obtain ⟨_,_,_,_,_,_,read,expr,_,write⟩ := BodyStmt.choiceRun name run
      cases read
      have saved := domain.tables expr
      cases write
      exact saved

/-- The same loop as in `BodyStmt.steps`, stopping just before the tail. -/
def actionHeads (d : Nat) (xs : List SStmt) : Check.M Unit := do
  for stmt in xs do Check.stepStmtAt d stmt

/-- Split the successful suffix at the actual input to the return.
The return may change either table, even on a negative action probe. -/
theorem literalActionPrefix (trace : Suffixes d ret tail z true none b xs)
    (heads : ∀ stmt ∈ xs, LiteralStep stmt) :
    ∃ a, (actionHeads d xs).run b = .ok ((),a) ∧
      (Check.stepAt d tail ret).run a = .ok ((),z) ∧
      a.wantAt = b.wantAt ∧ a.monoWant = b.monoWant := by
  induction xs generalizing b with
  | nil =>
    cases trace with
    | action run => exact ⟨b,rfl,run,rfl,rfl⟩
  | cons stmt rest ih =>
    cases trace with
    | cons run hd more =>
      obtain ⟨a,loop,last,left,right⟩ := ih more (fun x h => heads x (List.mem_cons_of_mem _ h))
      obtain ⟨ordinary,mono⟩ := (heads stmt List.mem_cons_self).tables run hd
      refine ⟨a,?_,last,left.trans ordinary,right.trans mono⟩
      change (Check.stepStmtAt d stmt).run b = _ at run
      unfold actionHeads at loop ⊢
      simp only [List.forIn_cons,StateT.run_bind,run,BodyHistory.okBind]
      exact loop

private theorem directStep (ordinary : BodyExpr.Ordinary e)
    (direct : ∀ i, Check.actionCallAt (i+1) e = pure none)
    (run : (Check.stepAt d e ret).run b = .ok ((),z)) :
    ∃ i v, (Check.exprAt i e (some ret)).run b = .ok (v,z) := by
  cases d with
  | zero => rw [Check.stepAt] at run; contradiction
  | succ j =>
    rcases BodyExpr.stepValue run ordinary with ⟨_,_,probe⟩ | ⟨a,v,probe,k,r,m,eq,visit⟩
    · cases j with
      | zero => contradiction
      | succ j => rw [direct] at probe; cases probe
    · subst j
      rw [direct] at probe
      cases probe
      obtain ⟨_,_,_,checked⟩ := visit.continuation
      exact ⟨_,_,checked⟩

/-- A self return is covered only at the receiver's actual source type.
A successful step supplies availability, but compatibility on its own
does not imply that the destination needs no coercion. -/
inductive LiteralReturn (ret : Check.Ty) (a : St) : SExpr → Prop where
  | value {e : SExpr} (check : LiteralCheck e) : LiteralReturn ret a e
  | receiver {sp} (same : a.body.selfTy = ret) : LiteralReturn ret a (.mk .selfValue sp)

private theorem LiteralReturn.tables (last : LiteralReturn ret b tail)
    (run : (Check.stepAt d tail ret).run b = .ok ((),z)) :
    z.wantAt = b.wantAt ∧ z.monoWant = b.monoWant := by
  cases last with
  | value check =>
    obtain ⟨ordinary,negative,_⟩ := check.direct
    obtain ⟨_,_,expr⟩ := directStep ordinary negative run
    exact check.tables expr
  | receiver same =>
    obtain ⟨_,_,expr⟩ := directStep (by trivial) (fun _ => rfl) run
    obtain ⟨j,raw,m,_,visit⟩ := BodyExpr.traceExpr expr
    have h := visit.body
    cases j with
    | zero => rw [Check.exprBodyAt] at h; contradiction
    | succ j =>
      obtain ⟨present,ty⟩ := BodyExpr.selfRun h
      have eq : m = b := by
        rw [Check.exprBodyAt.eq_def] at h
        simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind,present] at h
        cases h
        rfl
      subst m
      apply destinationTables visit
      intro t e
      cases e
      left
      rw [ty,same,Check.needsCoerce.eq_def,ite_eq_left (by simp)]

/-- The receiver condition is required only in the state reached by
the actual action heads. Literal returns have no condition on that state. -/
theorem literalActionTables (trace : Suffixes d ret tail z true none b xs)
    (heads : ∀ stmt ∈ xs, LiteralStep stmt)
    (last : ∀ a, (actionHeads d xs).run b = .ok ((),a) → LiteralReturn ret a tail) :
    z.wantAt = b.wantAt ∧ z.monoWant = b.monoWant := by
  obtain ⟨a,loop,step,ordinary,mono⟩ := literalActionPrefix trace heads
  obtain ⟨left,right⟩ := (last a loop).tables step
  exact ⟨left.trans ordinary,right.trans mono⟩

section VisitTables
variable {g : Graph} {model : String} {history : BodyHistory.History g model st}
  {i : Nat} {q : BodyHistory.Block} {v : BodyHistory.Visit}

/-- Restoring the outer unit and substitution does not roll back the
coercions recorded by an ordinary job or an instance. -/
private theorem definitionTables (done : Completed v) :
    ∃ u, v.job.definition.run (v.job.localState v.before) = .ok ((),u) ∧
      v.after.wantAt = u.wantAt ∧ v.after.monoWant = u.monoWant := by
  obtain ⟨job,start,finish⟩ := v
  cases job with
  | ordinary unit header =>
    obtain ⟨o,j,f⟩ := header
    obtain ⟨u,run,rfl⟩ := Pass.inUnitEffect (i := unit) (f := Check.defineCallable o j f)
      (s := start) (t := finish) (a := ()) done
    exact ⟨u,run,rfl,rfl⟩
  | instanceOf mb =>
    obtain ⟨_,run,rfl⟩ := Pass.inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := start) (t := finish) (a := ()) done
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at run
    obtain ⟨⟨_,u⟩,good,last⟩ := bindResult run
    cases last
    exact ⟨u,Pass.uncatch good (fun _ => ⟨_,rfl⟩),rfl,rfl⟩

/-- Start after owner resolution. Use the checked block at this
position and follow its tables through body, receiver and job cleanup. -/
private theorem visitExit (done : Completed v) (hit : blockAt v = some q) :
    ∃ a, (checkBlock q.sig q.item).run q.start = .ok ((),a) ∧
      v.after.wantAt = a.wantAt ∧ v.after.monoWant = a.monoWant := by
  obtain ⟨_,run,ordinary,mono⟩ := definitionTables done
  rw [dispatch_eq,dispatch] at run
  obtain ⟨k,b,key,body⟩ := bindRun run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at body
  simp only [blockAt,lookup,key,okBind] at hit
  cases hs : signature (b.callables.get? k) with
  | none => rw [hs] at hit; contradiction
  | some sig =>
    rw [hs] at hit
    dsimp only at body
    rw [hs] at body
    unfold BodyHistory.call at body
    obtain ⟨_,_,owner,rest⟩ := bindRun body
    obtain ⟨_,_,params,marked⟩ := bindRun rest
    change (enter v.job k sig b).toOption = some q at hit
    simp only [enter,owner,okBind,params] at hit
    cases hit
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at marked
    obtain ⟨⟨⟩,_,inside,clear⟩ := bindRun marked
    simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at inside
    obtain ⟨⟨_,_⟩,called,reset⟩ := bindResult inside
    cases reset
    have nested := Pass.uncatch called (fun _ => ⟨_,rfl⟩)
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at nested
    obtain ⟨⟨_,a⟩,actual,restore⟩ := bindResult nested
    cases restore
    refine ⟨a,Pass.uncatch actual (fun _ => ⟨_,rfl⟩),?_⟩
    rw [ordinary,mono]
    generalize v.job = j at clear
    cases j <;> cases clear <;> exact ⟨rfl,rfl⟩

/-- No owner-lookup or later-visit law is assumed. The input is the
block's state after scope entry. The output belongs to this
same scheduled visit, after the checker restored the caller. -/
theorem literalVisitTables {sp : Span} (visit : At history i q)
    (pos : history.visits[i]? = some v)
    (mode : q.sig.action = true ∨ q.sig.result = .bool)
    (body : q.item.body = .mk xs tail sp)
    (entered : Check.enter.run q.start = .ok ((),b))
    (literal : if q.sig.action then
      (∀ stmt ∈ xs, LiteralStep stmt) ∧
        ∀ a, (actionHeads (checkDepth-1) xs).run b = .ok ((),a) → LiteralReturn q.sig.result a tail
      else (∀ stmt ∈ xs, LiteralLet stmt) ∧ LiteralCheck tail) :
    v.after.wantAt = q.start.wantAt ∧ v.after.monoWant = q.start.monoWant := by
  have hit := visit.position
  rw [pos] at hit
  obtain ⟨_,run,ordinary,mono⟩ :=
    visitExit (history.completed _ (List.mem_of_getElem? pos)) hit
  obtain ⟨a,out,trace,exit⟩ := ordinarySuffixRun (BodyStmt.plainAt visit)
    (ordinaryRoot mode) body entered run
  rw [ordinary,mono]
  suffices a.wantAt = b.wantAt ∧ a.monoWant = b.monoWant by
    cases entered
    cases exit
    exact this
  cases act : q.sig.action <;> rw [act] at trace literal
  · obtain ⟨_,_,last⟩ := BodyLayout.TailSlot.prefixOf trace
    cases last with
    | value => exact literalSuffixTables trace literal.1 literal.2
  · obtain ⟨_,_,last⟩ := BodyLayout.TailSlot.prefixOf trace
    cases last with
    | action => exact literalActionTables trace literal.1 literal.2

/-- A selected entry fixes the committed visit, even if dispatch
sees the same key again. This equality stops at that visit's output. -/
theorem literalEntryTables {act : Bool} {r : BodyLimits.Root} {sp : Span}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs act r b c)
    (body : r.fn.body = .mk xs tail sp)
    (literal : if act then
      (∀ stmt ∈ xs, LiteralStep stmt) ∧
        ∀ a, (actionHeads (checkDepth-1) xs).run b = .ok ((),a) → LiteralReturn rs.state a tail
      else (∀ stmt ∈ xs, LiteralLet stmt) ∧ LiteralCheck tail) :
    ∃ w : BodyHistory.History g model st, ∃ i q v, At w i q ∧ w.visits[i]? = some v ∧
      q.key = r.key ∧ q.item = r.fn ∧ BodyEntry.CommittedEntry st r.key q.start (.graph g model) ∧
      Check.enter.run q.start = .ok ((),b) ∧
      v.after.wantAt = b.wantAt ∧ v.after.monoWant = b.monoWant := by
  have found : ∃ args, signature (st.callables.get? r.key) =
      some ⟨args,act,if act then rs.state else .bool⟩ := by
    have req := entry.requested
    cases act with
    | true =>
      rcases req with ⟨_,init,_⟩ | ⟨_,next,_⟩
      · exact ⟨[],by rw [init]; rfl⟩
      · exact ⟨[rs.state],by rw [next]; rfl⟩
    | false =>
      obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
      have sig := test.property
      unfold BodyLimits.BooleanAt at sig
      exact ⟨[rs.state],by rw [sig]; rfl⟩
  obtain ⟨_,call⟩ := found
  obtain ⟨w,j,p,visit,key,item,_,sig,_,first,entered⟩ :=
    BodyRecords.committedVisit hc selected entry call
  obtain ⟨u,pos,_⟩ := Option.bind_eq_some_iff.mp visit.position
  refine ⟨w,j,p,u,visit,pos,key,item,first,entered,?_⟩
  have equal := literalVisitTables visit pos (by rw [sig]; cases act <;> simp)
    (item ▸ body : p.item.body = .mk xs tail sp) entered
    (by rw [sig]; cases act <;> exact literal)
  cases entered
  exact equal

/-- Only an ordinary method with a named owner needs a separate lookup
law here. Its type resolution runs in the job's unit and can follow
aliases. Instance jobs already carry the resolved owner. -/
def OwnerTables : BodyHistory.Visit → Prop
  | ⟨.ordinary u (some name,_,_),s,_⟩ =>
    ∀ t z, (Check.namedType name).run {s with cur := u} = .ok (t,z) →
      z.wantAt = s.wantAt ∧ z.monoWant = s.monoWant
  | _ => True

private theorem keyState {j : Job} {key : String}
    (run : j.key.run b = .ok (key,z)) : z = b := by
  cases j with
  | ordinary u hdr =>
    obtain ⟨owner,iface,f⟩ := hdr
    have read := Pass.keyRun b (owner,iface,f)
    change (Check.callableKey owner f iface).run b = _ at read run
    rw [read] at run
    cases run
    rfl
  | instanceOf => cases run; rfl

private theorem ownerTablesAt {owner} (law : OwnerTables v)
    (run : v.job.owner.run (v.job.localState v.before) = .ok (owner,z)) :
    z.wantAt = v.before.wantAt ∧ z.monoWant = v.before.monoWant := by
  obtain ⟨job,s,_⟩ := v
  cases job with
  | instanceOf => cases run; exact ⟨rfl,rfl⟩
  | ordinary u hdr =>
    obtain ⟨name,iface,f⟩ := hdr
    cases name with
    | none => cases run; exact ⟨rfl,rfl⟩
    | some name =>
      change ((some name).mapM Check.namedType).run {s with cur := u} = .ok (owner,z) at run
      rw [Option.mapM_some,← bind_pure_comp] at run
      obtain ⟨_,_,ty,done⟩ := bindRun run
      cases done
      exact law _ _ ty

/-- The exact dispatch and parameter checks leave only owner resolution
between the input to the job and the input to the selected block. -/
theorem visitStartTables (hit : blockAt v = some q) (owner : OwnerTables v) :
    q.start.wantAt = v.before.wantAt ∧ q.start.monoWant = v.before.monoWant := by
  unfold blockAt lookup at hit
  cases key : v.job.key.run (v.job.localState v.before) with
  | error => rw [key] at hit; contradiction
  | ok pair =>
    obtain ⟨k,s⟩ := pair
    simp only [key,okBind] at hit
    obtain rfl := keyState key
    cases found : signature ((v.job.localState v.before).callables.get? k) with
    | none => rw [found] at hit; contradiction
    | some sig =>
      rw [found] at hit
      change (enter v.job k sig (v.job.localState v.before)).toOption = some q at hit
      cases call : enter v.job k sig (v.job.localState v.before) with
      | error => rw [call] at hit; contradiction
      | ok p =>
        rw [call] at hit
        cases hit
        unfold enter at call
        obtain ⟨⟨_,_⟩,read,rest⟩ := bindResult call
        obtain ⟨⟨_,_⟩,params,done⟩ := bindResult rest
        cases done
        cases parametersUnchanged params
        have same := ownerTablesAt owner read
        cases v.job <;> exact same

/-- Dispatch stops at a missing signature. In particular it does not
resolve a named owner or install parameters on this path. -/
theorem skippedVisitTables {k sigState} (done : Completed v)
    (skip : lookup v = .ok (k,none,sigState)) :
    v.after.wantAt = v.before.wantAt ∧ v.after.monoWant = v.before.monoWant := by
  obtain ⟨_,run,ordinary,mono⟩ := definitionTables done
  rw [dispatch_eq,dispatch] at run
  obtain ⟨key,b,read,body⟩ := bindRun run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at body
  simp only [lookup,read,okBind] at skip
  dsimp only at body
  have missing : signature (b.callables.get? key) = none :=
    (Prod.mk.inj (Prod.mk.inj (Except.ok.inj skip)).2).1
  rw [missing] at body
  cases body
  rw [ordinary,mono,keyState read]
  cases v.job <;> exact ⟨rfl,rfl⟩

/-- Only a dispatched block needs an owner law and a body check.
The input to the action return is fixed by the actual head loop. -/
def LiteralJob (v : BodyHistory.Visit) : Prop :=
  ∀ q, blockAt v = some q → OwnerTables v ∧
    (q.sig.action = true ∨ q.sig.result = .bool) ∧
    ∃ xs tail sp b, q.item.body = .mk xs tail sp ∧ Check.enter.run q.start = .ok ((),b) ∧
      if q.sig.action then
        (∀ stmt ∈ xs, LiteralStep stmt) ∧ ∀ a,
          (actionHeads (checkDepth-1) xs).run b = .ok ((),a) → LiteralReturn q.sig.result a tail
      else (∀ stmt ∈ xs, LiteralLet stmt) ∧ LiteralCheck tail

theorem scheduledVisitTables (pos : history.visits[i]? = some v) (job : LiteralJob v) :
    v.after.wantAt = v.before.wantAt ∧ v.after.monoWant = v.before.monoWant := by
  obtain ⟨_,sig,_,read,checked⟩ := checkedAt history pos
  cases sig with
  | none => exact skippedVisitTables (history.completed _ (List.mem_of_getElem? pos)) read
  | some sig =>
    obtain ⟨p,visit,_⟩ := checked
    have hit := visit.position
    rw [pos] at hit
    obtain ⟨owner,mode,_,_,_,_,body,enter,literal⟩ := job p hit
    obtain ⟨first,second⟩ := visitStartTables hit owner
    obtain ⟨ordinary,mono⟩ := literalVisitTables visit pos mode body enter literal
    exact ⟨ordinary.trans first,mono.trans second⟩

/-- The direct pass visits callable headers in unit order. Its existing
fold composes the two table equalities up to the first queue drain. -/
theorem directVisitTables (p : Phases history) (jobs : ∀ u ∈ p.direct, LiteralJob u) :
    p.beforeEarly.wantAt = p.declared.wantAt ∧ p.beforeEarly.monoWant = p.declared.monoWant := by
  refine ordinaryFold (R := fun a b => b.wantAt = a.wantAt ∧ b.monoWant = a.monoWant)
    (fun _ => ⟨rfl,rfl⟩) (fun f g => ⟨g.1.trans f.1,g.2.trans f.2⟩) p.calls ?_
  intro u mem
  have visited : u ∈ history.visits := by
    rw [p.visits]
    exact List.mem_append_left _ (List.mem_append_left _ mem)
  obtain ⟨_,pos⟩ := List.getElem?_of_mem visited
  exact scheduledVisitTables pos (jobs u mem)

/-- Removing a pending job changes the queue only. Compose the exact
input and output of each job in one successful drain. -/
theorem literalQueueTables {jobs : List BodyHistory.Visit}
    (run : (queue d).run b = .ok (jobs,z))
    (all : ∀ u ∈ jobs, u ∈ history.visits ∧ LiteralJob u) :
    z.wantAt = b.wantAt ∧ z.monoWant = b.monoWant := by
  refine (drain (P := fun a _ => a.wantAt = b.wantAt ∧ a.monoWant = b.monoWant)
    (Q := fun u => u ∈ history.visits ∧ LiteralJob u) (xs := [])
    ?_ run ⟨rfl,rfl⟩ all).2
  rintro s prev mb ms a _ ⟨before,prior⟩ ⟨mem,job⟩
  obtain ⟨_,pos⟩ := List.getElem?_of_mem mem
  obtain ⟨one,two⟩ := scheduledVisitTables pos job
  exact ⟨one.trans before,two.trans prior⟩

theorem earlyQueueTables (p : Phases history) (jobs : ∀ u ∈ p.early, LiteralJob u) :
    p.defined.wantAt = p.beforeEarly.wantAt ∧ p.defined.monoWant = p.beforeEarly.monoWant := by
  apply literalQueueTables (history := history) p.first
  intro u mem
  exact ⟨by rw [p.visits]; exact List.mem_append_left _ (List.mem_append_right _ mem),jobs u mem⟩

/-- Model lowering can write coercions. Start with its actual output
and follow the late jobs and final effects restoration to the model. -/
theorem lateQueueTables (p : Phases history) (jobs : ∀ u ∈ p.late, LiteralJob u) :
    st.wantAt = p.lowered.wantAt ∧ st.monoWant = p.lowered.monoWant := by
  obtain ⟨ordinary,mono⟩ := literalQueueTables (history := history) p.second (by
    intro u mem
    exact ⟨by rw [p.visits]; exact List.mem_append_right _ mem,jobs u mem⟩)
  have output := history.output
  rw [p.finished] at output
  exact ⟨(congrArg St.wantAt output).trans ordinary,(congrArg St.monoWant output).trans mono⟩

end VisitTables

/-- Protect a particular expression write through the actual
statement suffix, including pattern bindings and the tail. -/
private structure SuffixWrite (act : Bool) (ret : Check.Ty) (d : Nat) (b : St) (xs : List SStmt)
    (tail e : SExpr) (z : St) : Prop where
  cost : ∀ n, Cost e.sp (suffixSites n xs tail) 1
  protect : ∀ {mode n u out}, let k := focus mode e.sp
    State k b → b.record = true → Room e.sp (suffixSites n xs tail) 1 →
    Suffixes d ret tail u act out b xs → State (save k z) u ∧ Recorded k e z

private theorem SuffixWrite.next {act : Bool} {a : St} {stmt : SStmt}
    (head : (if act then Check.stepStmtAt d stmt else BodyStmt.binding d stmt).run a = .ok ((),b))
    (slot : SuffixWrite act ret d b xs tail e z) :
    SuffixWrite act ret d a (stmt :: xs) tail e z where
  cost n := by rw [suffixCons]; exact Cost.seq growsStmt (slot.cost n)
  protect := by
    intro mode n u out k h active room trace
    rw [suffixCons] at room
    obtain ⟨front,rest⟩ := room.split growsStmt (slot.cost n)
    obtain ⟨prior,flag⟩ := afterHead
      (child.stmt (k := k) (d := n) fun _ => front.none growsStmt) h
      (act := act) (d := d) (stmt := stmt) head
    cases trace with
    | cons run _ more =>
      rw [head] at run
      cases run
      exact slot.protect prior (flag.trans active) rest more

private theorem SuffixWrite.guard {parent : SExpr} {out : St} {s : Span} {v}
    (run : (Check.exprAt d parent (some .bool)).run b = .ok (v,out))
    (child : InsideValue b out parent e z) :
    SuffixWrite true ret (d+1) b (.require parent s :: xs) tail e z where
  cost n := by rw [suffixCons,statements]; exact Cost.seq (child.cost n) growsSuffix
  protect := by
    intro mode n u actual k h active room trace
    rw [suffixCons,statements] at room
    obtain ⟨node,rest⟩ := room.split (child.cost n) growsSuffix
    obtain ⟨held,saved⟩ := child.protect h active node
    cases trace with
    | cons _ hd more =>
      cases hd with
      | guard test =>
        rw [run] at test
        cases test
        exact ⟨afterSuffix more (rest.none growsSuffix) held,saved⟩

private theorem SuffixWrite.before {start : St} {ss : List SStmt}
    (prev : Before d start ss b xs) (slot : SuffixWrite true ret d b xs tail e z) :
    SuffixWrite true ret d start ss tail e z := by
  induction prev with
  | here => exact slot
  | next _ head ih => exact ih (slot.next head)

/-- Lift a guard occurrence through exactly the statements that the
checker ran before reaching it, including their lexical changes. -/
theorem guardLocalAfter {start : St} {ss : List SStmt} {q : BodyHistory.Block} {p s : Span} {parent : SExpr} {out : St} {v}
    (plain : q.start.structLets = false) (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail p)
    (enter : Check.enter.run q.start = .ok ((),start))
    (prev : Before (checkDepth-1) start ss b (.require parent s :: xs))
    (run : (Check.exprAt (checkDepth-2) parent (some .bool)).run b = .ok (v,out))
    (child : InsideValue b out parent e z) :
    Cost e.sp (bodySites q.item) 1 ∧ Local q e z := by
  have slot := SuffixWrite.before prev
    (SuffixWrite.guard (ret := q.sig.result) (s := s) (tail := tail) run child)
  apply fromOrdinarySuffix plain (ordinaryRoot (.inl action)) body enter (slot.cost _)
  intro mode k h active room a value trace
  rw [action] at trace
  exact slot.protect h active room trace

/-- Lift a checked occurrence in the first guard, including any
nested set element or map entry, to its local type-slot proof. -/
theorem guardLocal {q : BodyHistory.Block} {p s : Span} {parent : SExpr} {out : St} {v}
    (plain : q.start.structLets = false) (action : q.sig.action = true)
    (body : q.item.body = .mk (.require parent s :: xs) tail p)
    (enter : Check.enter.run q.start = .ok ((),b))
    (run : (Check.exprAt (checkDepth-2) parent (some .bool)).run b = .ok (v,out))
    (child : InsideValue b out parent e z) :
    Cost e.sp (bodySites q.item) 1 ∧ Local q e z :=
  guardLocalAfter plain action body enter .here run child

private theorem SuffixWrite.returned {a : St} {v} (ordinary : BodyExpr.Ordinary e)
    (check : (Check.actionCallAt d e).run b = .ok (none,a))
    (run : (Check.exprAt d e (some ret)).run a = .ok (v,z)) :
    SuffixWrite true ret (d+1) b [] e e z where
  cost n := by rw [suffixNil]; exact costRoot _ _
  protect := by
    intro mode n u out k h active room trace
    rw [suffixNil] at room
    have prior := (probe (children room rfl) h check).1
    have flag := (((Pass.step d).actionCallAt _).run (b := true) check).record
    have saved := snapshot prior (flag.trans active) room run
    cases trace with
    | action step =>
      rcases BodyExpr.stepValue step ordinary with ⟨_,_,test⟩ | ⟨_,_,test,j,r,m,eq,visit⟩
      · rw [check] at test
        cases test
      · rw [check] at test
        cases test
        obtain ⟨_,_,_,last⟩ := visit.continuation
        rw [← eq,run] at last
        cases last
        exact ⟨saved.atNode,saved⟩

/-- A non-call action return with a state-preserving probe can
reuse the operand history starting at the action's input. -/
private theorem SuffixWrite.returnedChild {a out : St} {v parent}
    (ordinary : BodyExpr.Ordinary parent)
    (check : (Check.actionCallAt d parent).run b = .ok (none,a))
    (same : b = a)
    (run : (Check.exprAt d parent (some ret)).run a = .ok (v,out))
    (child : InsideValue a out parent e z) :
    SuffixWrite true ret (d+1) b [] parent e z where
  cost n := by rw [suffixNil]; exact child.cost n
  protect := by
    intro mode n u actual k h active room trace
    rw [suffixNil] at room
    subst a
    cases trace with
    | action step =>
      rcases BodyExpr.stepValue step ordinary with ⟨_,_,test⟩ | ⟨_,_,test,j,r,m,eq,visit⟩
      · rw [check] at test
        cases test
      · rw [check] at test
        cases test
        obtain ⟨_,_,_,last⟩ := visit.continuation
        rw [← eq,run] at last
        cases last
        exact child.protect h active room

private theorem mapProbe {a : St} {sp pairs}
    (check : (Check.actionCallAt d (.mk (.map pairs) sp)).run b = .ok (none,a)) :
    b = a := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at check
    simp only [_root_.Surface.Expr.k] at check
    cases check
    rfl

private theorem entryOccurrence {action : Bool} {g : Graph} {model : String} {r : BodyLimits.Root} {s : Span}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs action r b c) (body : r.fn.body = .mk xs tail s) :
    ∃ i q, At history i q ∧ q.key = r.key ∧ q.start.cur = r.unit ∧
      q.item.body = .mk xs tail s ∧ Check.enter.run q.start = .ok ((),b) ∧
      q.sig.action = action ∧ q.sig.result = (if action then rs.state else .bool) := by
  obtain ⟨start,_,committedEntry,home,_,_,_,enter,_⟩ := entry.block
  obtain ⟨_,hit,_⟩ := BodySound.requestedArity entry.requested
  obtain ⟨_,_,pos,key⟩ := callableCoverage history selected hit
  have found := (BodySound.dispatch pos).1
  rw [key] at found
  obtain ⟨i,q,visit,owner,replay⟩ := BodyEntry.committedOfSource history
    (recordingStartOfStable (w := history) (resolvedInputStability history)) found
  have eq := BodyEntry.entryUnique committedEntry replay
  subst start
  have decl := declarationPreservation selected visit
  rw [owner] at decl
  have item := (Prod.mk.inj (Option.some.inj (decl.item.symm.trans entry.installed))).1
  rw [← item] at body
  have act : q.sig.action = action ∧ q.sig.result = (if action then rs.state else .bool) := by
    have call := decl.callable
    have req := entry.requested
    cases action with
    | true =>
      rcases req with ⟨_,init,_⟩ | ⟨_,next,_⟩
      · rw [init] at call
        rw [← Option.some.inj call]
        exact ⟨rfl,rfl⟩
      · rw [next] at call
        rw [← Option.some.inj call]
        exact ⟨rfl,rfl⟩
    | false =>
      obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
      have sig := test.property
      unfold BodyLimits.BooleanAt at sig
      rw [sig] at call
      rw [← Option.some.inj call]
      exact ⟨rfl,rfl⟩
  exact ⟨i,q,visit,owner,home,body,enter,act⟩

/-- At predicate depth an unhinted value is the initializer of
the first unannotated let. Recover its committed block, including
the full suffix after the pattern is installed. -/
theorem firstLetOccurrence
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyExpr.ValuePath rs c d b e none n) (depth : d = checkDepth-1) :
    ∃ i q p s xs tail pos, At history i q ∧ q.sig.action = false ∧ q.sig.result = .bool ∧
      q.item.body = .mk (.let_ p none e s :: xs) tail pos ∧
      Check.enter.run q.start = .ok ((),b) ∧ c.unit = q.start.cur ∧ c.key = q.key := by
  have shallow : ¬ PendingWrite d := by unfold PendingWrite; omega
  cases ((visitPosition path).2 rfl).resolve_left shallow with
  | guardLet site => have := statementDepth site.path; omega
  | root checked entry pos =>
    cases pos with
    | firstLet body =>
      obtain ⟨w⟩ := checkedHistory checked
      have replay := BodyStmt.stateEntry w
        (recordingStartOfStable (w := w) (resolvedInputStability w)) entry
      obtain ⟨i,q,visit,item,act,root,enter,_,unit,key⟩ :=
        BodyStmt.RhsSlots.selectedEntry history selected replay
      rw [← item] at body
      exact ⟨i,q,_,_,_,_,_,visit,act,root.resolve_left (by simp [act]),body,enter,unit,key⟩

private theorem tailStart {Γ : TyEnv} {step : Bool} {target : St}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail step d b xs n Γ c)
    (steps : BodyLayout.TailSlot.Prefix d step target b xs) :
    ∃ i q ss pos entry, At history i q ∧ q.sig.action = step ∧
      q.sig.result = (if step then rs.state else .bool) ∧
      q.item.body = .mk ss tail pos ∧ Check.enter.run q.start = .ok ((),entry) ∧
      BodyLayout.TailSlot.Prefix (checkDepth-1) step target entry ss := by
  induction path with
  | root entry body =>
    obtain ⟨i,q,visit,_,_,checked,enter,act,result⟩ := entryOccurrence history selected entry body
    exact ⟨i,q,_,_,_,visit,act,result,checked,enter,steps⟩
  | suffix _ head _ ih => exact ih (.next head steps)

/-- Replay just the committed statement prefix of the reached predicate.
The target is the actual checker state at entry to its tail. -/
theorem predicateOccurrence {Γ : TyEnv}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail false d b [] n Γ c) :
    ∃ i q ss pos entry, At history i q ∧ q.sig.action = false ∧ q.sig.result = .bool ∧
      q.item.body = .mk ss tail pos ∧ Check.enter.run q.start = .ok ((),entry) ∧
      BodyLayout.TailSlot.Prefix (checkDepth-1) false b entry ss :=
  tailStart history selected path .here

/-- The return type is the selected state, even after an arbitrary
statement prefix. This pins the expected type of the value visit. -/
theorem returnOccurrence {Γ : TyEnv}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true d b [] n Γ c) :
    ∃ i q ss pos entry, At history i q ∧ q.sig.action = true ∧ q.sig.result = rs.state ∧
      q.item.body = .mk ss tail pos ∧ Check.enter.run q.start = .ok ((),entry) ∧
      BodyLayout.TailSlot.Prefix (checkDepth-1) true b entry ss :=
  tailStart history selected path .here

private theorem committedRoot {action : Bool} {g : Graph} {model : String} {r : BodyLimits.Root} {s : Span}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs action r b c) (body : r.fn.body = .mk xs tail s)
    (slot : SuffixWrite action (if action then rs.state else .bool) (checkDepth-1) b xs tail e z) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  obtain ⟨i,q,visit,owner,home,checked,enter,act⟩ := entryOccurrence history selected entry body
  obtain ⟨cost,localRun⟩ := fromOrdinarySuffix (u := z) (BodyStmt.plainAt visit)
    (ordinaryRoot (by rw [act.1,act.2]; cases action <;> simp)) checked enter (slot.cost _) (by
      intro mode k h active room a v trace
      rw [act.1,act.2] at trace
      exact slot.protect h active room trace)
  have keep := committed selected visit cost localRun
  obtain ⟨state,unit,root,_⟩ := BodySound.requestedContext entry.requested
  exact keep.survives state (unit.trans (keep.unit.trans home).symm) (root.trans owner.symm)

private theorem statementPath {g : Graph} {model : String} {Γ : TyEnv} {step : Bool}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail step d b xs n Γ c)
    (slot : SuffixWrite step (if step then rs.state else .bool) d b xs tail e z) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  induction path with
  | root entry body =>
    exact committedRoot history selected entry body slot
  | suffix _ head move ih =>
    have same := BodyStmt.moveCaller move
    have keep := ih (slot.next head)
    change BodyStmt.TypeWrite.Survives (BodyStmt.caller _) z e.sp
    rw [same]
    exact keep

private theorem graphRoot {action : Bool} {g : Graph} {model : String} {r : BodyLimits.Root} {s : Span}
    (checked : Check.checkModel g model true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs action r b c (.graph g model)) (body : r.fn.body = .mk xs tail s)
    (slot : SuffixWrite action (if action then rs.state else .bool) (checkDepth-1) b xs tail e z) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  obtain ⟨history⟩ := checkedHistory checked
  have replay := BodyStmt.stateEntry history
    (recordingStartOfStable (w := history) (resolvedInputStability history)) entry
  exact committedRoot history selected replay body slot

private theorem mapWrites {s m u last out : St} {sp : Span}
    {x y : SExpr} {pre rest : List (SExpr × SExpr)} {h r : PairHistory}
    {v t raw result : Check.V}
    (visit : BodyExpr.Trace (d+1) b (.mk (.map (pre ++ (x,y)::rest)) sp) w raw last result out)
    (prior : (pairLoop d pre (firstPair w)).run b = .ok (h,s))
    (left : (Check.exprAt d x h.1).run s = .ok (v,m))
    (right : (Check.exprAt d y h.2.1).run m = .ok (t,u))
    (later : (pairLoop d rest (advancePair h v t)).run u = .ok (r,last)) :
    InsideValue b out (.mk (.map (pre ++ (x,y)::rest)) sp) x m ∧
    InsideValue b out (.mk (.map (pre ++ (x,y)::rest)) sp) y u := by
  exact ⟨mapEntryInside true visit prior left right later (.here left),
    mapEntryInside false visit prior left right later (.here right)⟩

/-- For an action tail, either operand of an indexed map entry is
read at its own post-state, even after later committed checks. -/
theorem returnedEntryWrite {a s m u last out : St} {sp : Span} {Γ : TyEnv}
    {x y : SExpr} {pre rest : List (SExpr × SExpr)} {h r : PairHistory}
    {v t raw result : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs (.mk (.map (pre ++ (x,y)::rest)) sp) true (d+4) b [] n Γ c)
    (checked : ∃ g model, Check.checkModel g model true = .ok st)
    (check : (Check.actionCallAt (d+3) (.mk (.map (pre ++ (x,y)::rest)) sp)).run b =
      .ok (none,a))
    (visit : BodyExpr.Trace (d+1) a (.mk (.map (pre ++ (x,y)::rest)) sp)
      (some rs.state) raw last result out)
    (prior : (pairLoop d pre (firstPair (some rs.state))).run a = .ok (h,s))
    (left : (Check.exprAt d x h.1).run s = .ok (v,m))
    (right : (Check.exprAt d y h.2.1).run m = .ok (t,u))
    (later : (pairLoop d rest (advancePair h v t)).run u = .ok (r,last)) :
    BodyStmt.TypeWrite.Survives c m x.sp ∧ BodyStmt.TypeWrite.Survives c u y.sp := by
  obtain ⟨_,_,hc⟩ := checked
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨_,_,_,run⟩ := visit.continuation
  obtain ⟨key,value⟩ := mapWrites visit prior left right later
  exact ⟨statementPath history selected path
      (.returnedChild (by trivial) check (mapProbe check) run key),
    statementPath history selected path
      (.returnedChild (by trivial) check (mapProbe check) run value)⟩

end Statements

/-- Use the selected committed write at statement positions. Only
nested expression positions need further history. -/
theorem visitSurvives {v : Check.V}
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (path : BodyExpr.ValuePath rs c d b e w n)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (other : PendingWrite d → BodyStmt.TypeWrite.Survives c z e.sp) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  rcases (visitPosition path).2 rfl with pending | site
  · exact other pending
  cases site with
  | root checked entry pos =>
    cases pos with
    | predicate body => exact rootSlot checked selected scan entry body (.result rfl run)
    | firstLet body => exact rootSlot checked selected scan entry body (.value rfl run)
    | returned body ordinary probe =>
      exact graphRoot checked selected entry body (.returned ordinary probe run)
    | guard body => exact graphRoot checked selected entry body (.guard run (.here run))
  | predicate site => exact site.survives selected (.result rfl run)
  | guardLet site => exact site.survives selected (.matching run)
  | returned site ordinary probe =>
    obtain ⟨_,_,checked⟩ := site.checked
    obtain ⟨history⟩ := BodyHistory.checkedHistory checked
    exact statementPath history selected site.path (.returned ordinary probe run)
  | guard site =>
    obtain ⟨_,_,checked⟩ := site.checked
    obtain ⟨history⟩ := BodyHistory.checkedHistory checked
    exact statementPath history selected site.path (.guard run (.here run))

section PatternTables
open BodyHistory BodyHistory.Slots BodyLayout
open BodyLayout.PathVisit (owner inactiveOwner)
variable {g : Graph} {model : String} {key : String}

/-- A statement prefix can extend the lexical environment but returns
to its original recording owner, including after a type annotation. -/
private theorem statementTables {step tail xs Γ}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) :
    b.within = some key → (b.inMono || b.synthetic) = false →
      Vacant (some (key,none)) st := by
  induction path with
  | root entry _ =>
    obtain ⟨_,q,pos,_,_,_,enter,_⟩ := BodyStmt.RhsSlots.selectedEntry history selected entry
    cases enter
    intro within off
    have eq := Option.some.inj (within.symm.trans pos.owner)
    subst key
    exact tablesAt selected pos off
  | @suffix d a t stmt _ _ _ _ _ _ _ _ head _ ih =>
    have same : owner t = owner a := inactiveOwner fun {_} off h =>
      (afterHead (act := step) (d := d) (stmt := stmt)
        (child.stmt (d := d) fun live => (off live).elim) h head).1
    obtain ⟨within,flags⟩ := Prod.mk.inj same
    exact fun name plain => ih (within.symm.trans name) (flags.symm.trans plain)

/-- A returned action value starts after the probe. A successful
probe miss still restores the enclosing declaration's recording mode. -/
private theorem boundaryTables (history : BodyHistory.History g model st)
    (selected : BodyLimits.roots st = .ok rs) (root : BodyExpr.Boundary rs c d b e w) :
    b.within = some key → (b.inMono || b.synthetic) = false →
      Vacant (some (key,none)) st := by
  cases root with
  | predicate path | binding path | matching path => exact statementTables history selected path
  | action action =>
    cases action with
    | guard path => exact statementTables history selected path
    | returned path _ miss =>
      obtain ⟨within,flags⟩ := Prod.mk.inj (probeOwner miss)
      exact fun name plain =>
        statementTables history selected path (within.symm.trans name) (flags.symm.trans plain)

/-- The committed lift must actually supply the protected snapshot.
As in VisitSite.input, a vacuous lift would also commit a snapshot
with recording disabled. Its mode therefore agrees with the boundary. -/
theorem nestedMode {x : SExpr}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (root : BodyExpr.CallerBoundary rs c d b e w) (lift : BodyExpr.Nested d b e w x z) :
    Mode.ofState z = Mode.ofState b := by
  apply Classical.byContradiction
  intro bad
  have impossible : BodyExpr.Nested d b e w x {z with record := false} := by
    refine ⟨lift.probe,lift.cost,?_⟩
    intro i m _ _ start active room run
    have snap := (lift.keep start active room run).2
    have mode : Mode.ofState z = m := snap.1.mode
    exact (bad (mode.trans start.mode.symm)).elim
  obtain ⟨_,_,_,_,saved⟩ := root.committed history selected impossible
  exact Bool.false_ne_true saved.active

theorem nestedTables {x : SExpr}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (root : BodyExpr.CallerBoundary rs c d b e w) (lift : BodyExpr.Nested d b e w x z)
    (within : z.within = some key) (plain : (z.inMono || z.synthetic) = false) :
    Vacant (some (key,none)) st := by
  have mode := nestedMode history selected root lift
  obtain ⟨_,_,site⟩ := root
  exact boundaryTables history selected site
    ((congrArg Mode.within mode).symm.trans within)
    ((congrArg (fun m : Mode => m.instance_ || m.synthetic) mode).symm.trans plain)

end PatternTables

open BodyHistory.Slots in
/-- An enclosed recording can survive both ways out of its parent
even when expectedV changes the parent's state. The two protections
must agree on the exact child snapshot. -/
theorem savedInRuns {raw mid result Φ Γ τ} {x : SExpr} {post : St}
    (here : ExprReached rs d b e w raw mid result z n Φ Γ c τ)
    (quiet : ∀ {i a u}, (Check.actionCallAt i e).run a = .ok (none,u) → u = a)
    (inside : ∀ {u}, BodyLayout.ValueRun d b e w u → InsideValue b u e x post) :
    ∀ source, BodyLayout.Saved ⟨c,source⟩ post x.sp := by
  obtain ⟨_,_,_,run⟩ := here.continuation
  have child := inside ⟨_,.inl run⟩
  have site := here.path.anchored.site
  have slot (full : Bool) : BodyExpr.During b e
      (if full then Check.exprAt (d+2) e w else Check.exprInnerAt (d+1) e w) x post := by
    refine ⟨fun _ h miss => (quiet miss).symm ▸ h,child.cost,?_⟩
    intro i m v u h active room checked
    have value : BodyLayout.ValueRun d b e w u := by
      cases full
      · exact ⟨v,.inr checked⟩
      · exact ⟨v,.inl checked⟩
    obtain ⟨held,snap⟩ := (inside value).protect h active room
    exact ⟨held,snap.atNode,snap.checked.active⟩
  obtain ⟨start,i,room⟩ := site.input here.selected here.path (slot true)
  obtain ⟨_,snap⟩ := child.protect start here.recording room
  have mode : Mode.ofState post = Mode.ofState b := snap.atNode.mode
  obtain ⟨_,_,_,_,root,lift⟩ := site.lift slot
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  obtain ⟨state,_,q,_,saved⟩ := root.committed history here.selected lift
  have committed : Committed q x post st :=
    ⟨saved.unit,saved.owner,snap.checked,saved.mono,saved.plain,saved.noShadow⟩
  have key := (congrArg Mode.within mode).trans here.path.owner
  have unit := (congrArg Mode.cur mode).trans (here.path.facts here.selected).caller
  have owner := Option.some.inj (key.symm.trans saved.owner)
  intro source
  apply BodyLayout.Saved.ofCommitted (c := ⟨c,source⟩) (q := q) (x := x) _ _ owner.symm
    (saved.unit.symm.trans unit)
  · change Committed q x post c.st
    rwa [state]
  intro off
  change Vacant (some (q.key,none)) c.st
  rw [state]
  exact nestedTables history here.selected root lift saved.owner off

/-- If both wrappers finish at the same state, every protected
recording lifts through either kind of enclosing visit. Recover the
typed write at its own post-state from the actual input and room. -/
theorem savedAtExit {raw mid result Φ Γ τ}
    (here : ExprReached rs d b e w raw mid result z n Φ Γ c τ)
    (inner : (Check.exprInnerAt (d+1) e w).run b = .ok (raw,z))
    (quiet : ∀ {i a u}, (Check.actionCallAt i e).run a = .ok (none,u) → u = a) :
    ∀ {x post}, InsideValue b z e x post →
      ∀ source, BodyLayout.Saved ⟨c,source⟩ post x.sp := by
  intro x post child
  apply savedInRuns here quiet
  rintro u ⟨_,checked | checked⟩
  · obtain ⟨_,_,_,run⟩ := here.continuation
    rw [run] at checked
    cases checked
    exact child
  rw [inner] at checked
  cases checked
  exact child

theorem writesAtExit {raw mid result Φ Γ τ}
    (here : ExprReached rs d b e w raw mid result z n Φ Γ c τ)
    (inner : (Check.exprInnerAt (d+1) e w).run b = .ok (raw,z))
    (quiet : ∀ {i a u}, (Check.actionCallAt i e).run a = .ok (none,u) → u = a) :
    WritesInside c b z e := by
  intro x post child
  exact (savedAtExit here inner quiet child (Thunk.mk fun _ => none)).stable

theorem booleanExpected {raw mid result} {t : Check.Ty}
    (trace : BodyExpr.Trace d b e (some t) raw mid result z) (boolean : raw.ty = .bool) :
    t = .bool := by
  have ok := trace.accepts t rfl
  rw [boolean,Check.compatible.eq_def] at ok
  cases t <;> first | rfl | contradiction

private theorem booleanExit {raw mid result}
    (trace : BodyExpr.Trace d b e w raw mid result z) (boolean : raw.ty = .bool) :
    (Check.exprInnerAt (d+1) e w).run b = .ok (raw,z) := by
  apply unchangedExit trace
  intro t eq
  subst w
  rw [booleanExpected trace boolean,boolean,Check.needsCoerce.eq_def]
  split <;> rfl

/-- Membership is Boolean at every reached depth. Its expectation
cannot move the exit beyond the intrinsic recording, including when
the probe stops at the fixed-width check. -/
theorem membershipSavedAtVisit {l r : SExpr} {sp : Span} {raw mid result Φ Γ τ}
    (here : ExprReached rs (d+2) b (.mk (.binary .in_ l r) sp) w raw mid result z n Φ Γ c τ) :
    ∀ {x post}, InsideValue b z (.mk (.binary .in_ l r) sp) x post →
      ∀ source, BodyLayout.Saved ⟨c,source⟩ post x.sp := by
  have boolean := (BodyExpr.memberRun here.body).1
  intro x post child
  exact savedAtExit here (booleanExit here.toTrace boolean)
    (by rintro (_|i) a u miss <;> cases miss <;> rfl) child

/-- Type-only consumers never inspect the annotation source. -/
theorem membershipInsideAtVisit {l r : SExpr} {sp : Span} {raw mid result Φ Γ τ}
    (here : ExprReached rs (d+2) b (.mk (.binary .in_ l r) sp) w raw mid result z n Φ Γ c τ) :
    WritesInside c b z (.mk (.binary .in_ l r) sp) := by
  intro x post child
  exact (membershipSavedAtVisit here child (Thunk.mk fun _ => none)).stable

private theorem completeArgument {l j : Nat} {Φ Γ τ} {p : Prop} {target : Cx}
    (input : ArgumentInput l j Φ Γ c target τ e z p)
    (committed : ¬ p → BodyStmt.TypeWrite.Survives c z e.sp) :
    ArgumentInput l j Φ Γ c target τ e z := by
  refine ⟨fun _ lit => ?_,input.2⟩
  by_cases h : p
  · exact input.1 h lit
  · exact committed h

private theorem completeEntry {l j : Nat} {Φ Γ kt vt} {p : Prop}
    {acc : Tm Φ Γ (.map kt vt)} {key : Tm Φ Γ kt}
    (input : EntryInput l j c acc key e z p)
    (committed : ¬ p → BodyStmt.TypeWrite.Survives c z e.sp) :
    EntryInput l j c acc key e z := by
  unfold EntryInput at input ⊢
  split <;> rename_i branch
  · rw [ite_eq_left branch] at input
    exact completeArgument input committed
  · rw [ite_eq_right branch] at input
    exact completeArgument input committed

/-- The map loop fixes the target before returning. Descendant
writes survive at every reached depth, including intrinsic probes. -/
theorem mapInsideAtVisit {pairs : List (SExpr × SExpr)} {sp : Span} {post : St}
    {raw mid result Φ Γ τ}
    (here : ExprReached rs (d+1) b (.mk (.map pairs) sp) w raw mid result z n Φ Γ c τ)
    (site : InsideValue b z (.mk (.map pairs) sp) e post) :
    BodyStmt.TypeWrite.Survives c post e.sp := by
  exact writesAtExit here (unchangedExit here.toTrace (mapNoCoerce here.body))
    (fun miss => (mapProbe miss).symm) site

/-- An enclosed full operand writes at its own exit, even when the
parent stops at its intrinsic write. Only caller identity needs to
pass from the reached parent to the start of the operand. -/
theorem enclosedWrite {i : Nat} {p : SExpr} {a : St} {t : Option Check.Ty} {v : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (path : BodyExpr.ValuePath rs c i b p w n)
    (site : BodyExpr.Enclosed rs c d a e t)
    (same : a.cur = b.cur ∧ a.within = b.within)
    (run : (Check.exprAt d e t).run a = .ok (v,z)) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  obtain ⟨_,_,_,_,root,lift⟩ := site.lift
  obtain ⟨state,_,q,_,saved⟩ := root.committed history selected (lift (.here run))
  obtain ⟨_,unit,owner,_⟩ := BodyExpr.exprPreserves run
  have key : c.key = q.key :=
    Option.some.inj ((owner.trans (same.2.trans path.owner)).symm.trans saved.owner)
  exact (saved.full run).survives state
    (unit.trans (same.1.trans (path.facts selected).caller)).symm key

/-- Follow the checker prefix once for both operands. Inferred types
are threaded in key/value order, including across repeated pairs. -/
private theorem entryPositions {s m : St} {x y : SExpr} {a h : PairHistory} {v : Check.V}
    {pre rest : List (SExpr × SExpr)}
    (prior : (pairLoop d pre a).run b = .ok (h,s))
    (left : (Check.exprAt d x h.1).run s = .ok (v,m)) :
    (s.cur = b.cur ∧ s.within = b.within) ∧
    BodyExpr.RowPosition d b (pre ++ (x,y)::rest) a.1 a.2.1 pre.length s x h.1 ∧
    BodyExpr.RowPosition d b (pre ++ (x,y)::rest) a.1 a.2.1 pre.length m y h.2.1 := by
  induction pre generalizing b a with
  | nil => cases prior; exact ⟨⟨rfl,rfl⟩,.key,.value left⟩
  | cons pair pre ih =>
    obtain ⟨k,r⟩ := pair
    obtain ⟨_,_,_,_,_,_,start,key,value,tail⟩ :=
      pairVisit (x := k) (y := r) [] pre prior
    cases start
    obtain ⟨⟨unit,owner⟩,lhs,rhs⟩ := ih tail
    obtain ⟨_,ku,ko,_⟩ := BodyExpr.exprPreserves key
    obtain ⟨_,vu,vo,_⟩ := BodyExpr.exprPreserves value
    have next (w : Option Check.Ty) (v : Check.V) :
        (w.orElse fun _ => some (Check.siblingTy v.ty)) = some (BodyExpr.inferred w v) := by
      cases w <;> rfl
    simp only [advancePair,next] at lhs rhs
    exact ⟨⟨unit.trans (vu.trans ku),owner.trans (vo.trans ko)⟩,
      .later key value lhs,.later key value rhs⟩

/-- The reached map anchors both operand writes at every depth.
The key check supplies the actual starting state of the value. -/
theorem entryWritesAtVisit {s m u : St} {sp : Span} {x y : SExpr}
    {pre rest : List (SExpr × SExpr)} {h : PairHistory} {v t : Check.V}
    {raw mid result Φ Γ τ}
    (here : ExprReached rs (d+1) b (.mk (.map (pre ++ (x,y)::rest)) sp)
      w raw mid result z n Φ Γ c τ)
    (prior : (pairLoop d pre (firstPair w)).run b = .ok (h,s))
    (left : (Check.exprAt d x h.1).run s = .ok (v,m))
    (right : (Check.exprAt d y h.2.1).run m = .ok (t,u)) :
    BodyStmt.TypeWrite.Survives c m x.sp ∧ BodyStmt.TypeWrite.Survives c u y.sp := by
  obtain ⟨same,key,value⟩ := entryPositions (rest := rest) prior left
  obtain ⟨_,unit,owner,_⟩ := BodyExpr.exprPreserves left
  have parent := here.path.anchored
  exact ⟨enclosedWrite here.selected here.path (parent.mapElement key) same left,
    enclosedWrite here.selected here.path (parent.mapElement value)
      ⟨unit.trans same.1,owner.trans same.2⟩ right⟩

/-- Neither the direct nor the guarded entry needs a recording
hypothesis. Child translation still uses the actual accumulator. -/
theorem mapChildrenAtVisit {l : Nat} {pairs : List (SExpr × SExpr)} {sp : Span}
    {raw mid result Φ Γ τ}
    (here : ExprReached rs (d+1) b (.mk (.map pairs) sp) w raw mid result z (n+1) Φ Γ c τ)
    (children : MapChildren st d l n Φ Γ c b mid pairs w raw False) :
    MapChildren st d l n Φ Γ c b mid pairs w raw := by
  intro a t σ ξ r kind kl vl loop i x y pre rest h s k m v u eq len prior left right last
  obtain ⟨lhs,rhs⟩ := children a t σ ξ r kind kl vl loop i x y pre rest h s k m v u
    eq len prior left right last
  subst pairs
  have committed := entryWritesAtVisit here prior left.checked right.checked
  constructor
  · exact completeArgument lhs fun _ => committed.1
  · intro acc key translated found
    exact completeEntry (rhs acc key translated found) fun _ => committed.2

private theorem setProbe {a : St} {sp xs}
    (check : (Check.actionCallAt d (.mk (.set xs) sp)).run b = .ok (none,a)) :
    b = a := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at check
    simp only [_root_.Surface.Expr.k] at check
    cases check
    rfl

/-- The set loop fixes the target before returning. Descendant
writes survive at every reached depth, including intrinsic probes. -/
theorem setInsideAtVisit {xs : List SExpr} {sp : Span} {post : St}
    {raw mid result Φ Γ τ}
    (here : ExprReached rs (d+1) b (.mk (.set xs) sp) w raw mid result z n Φ Γ c τ)
    (site : InsideValue b z (.mk (.set xs) sp) e post) :
    BodyStmt.TypeWrite.Survives c post e.sp := by
  exact writesAtExit here (unchangedExit here.toTrace (setNoCoerce here.body))
    (fun miss => (setProbe miss).symm) site

private theorem completeSet {l : Nat} {xs : List SExpr} {sp : Span}
    {raw mid result Φ Γ} {p : Prop}
    (visit : BodyExpr.Trace (d+2) b (.mk (.set xs) sp) w raw mid result z)
    (keep : ¬ p → WritesInside c b z (.mk (.set xs) sp))
    (children : SetChildren st d l n Φ Γ c b mid xs w raw p) :
    SetChildren st d l n Φ Γ c b mid xs w raw := by
  intro vs t σ p s r kind lay run init loop done i x pre rest h a v u hit order len prior op last
  apply completeArgument (children vs t σ p s r kind lay run init loop done
    i x pre rest h a v u hit order len prior op last)
  intro shallow
  have checked : ElementCheck d xs b s p i x a h.1 v u := by
    cases op with
    | reused found skip find read => exact .reused found skip find read.checked
    | fresh diff read => exact .fresh diff read.checked
  exact keep shallow (setElementInside visit hit init loop order prior checked last)

/-- The prefix contains either real checks or a skip at the
prechecked index. Only real checks advance the caller state. -/
private theorem setPrefixPosition {xs : List SExpr} {p : Pivot} {s a : St} {i : Nat}
    {pre rest : List Nat} {k h : SetHistory}
    (prior : (setLoop d xs p pre k).run s = .ok (h,a))
    (fresh : BodyExpr.Fresh p i) :
    (a.cur = s.cur ∧ a.within = s.within) ∧
    BodyExpr.StepPosition d xs p s (pre ++ i::rest) k.1 i a h.1 := by
  have next (k : SetHistory) (v : Check.V) :
      (advanceSet k v).1 = some (k.1.getD v.ty) := by
    rcases k with ⟨_ | t,vs⟩ <;> rfl
  induction pre generalizing s k with
  | nil => cases prior; exact ⟨⟨rfl,rfl⟩,.here fresh⟩
  | cons j pre ih =>
    obtain ⟨v,u,read,tail⟩ := setCons.mp prior
    obtain ⟨same,pos⟩ := ih tail
    rw [next] at pos
    by_cases hit : ∃ y, p = some (j,y)
    · obtain ⟨y,rfl⟩ := hit
      simp only [readElement,beq_self_eq_true,↓reduceIte] at read
      cases read
      exact ⟨same,.skip rfl pos⟩
    · have other : BodyExpr.Fresh p j := by
        rintro l y found rfl
        exact hit ⟨y,found⟩
      have run : (Check.exprAt d xs[j]! k.1).run s = .ok (v,u) := by
        rcases p with _ | ⟨l,y⟩
        · exact read
        · simpa [readElement,other l y rfl] using read
      obtain ⟨_,unit,owner,_⟩ := BodyExpr.exprPreserves run
      exact ⟨⟨same.1.trans unit,same.2.trans owner⟩,.next other run pos⟩

/-- Identify the actual checker call at a set index. A reused seed
writes before the loop, including when it appears late in the list. -/
private theorem elementPosition {xs : List SExpr} {p : Pivot} {s a u : St}
    {i : Nat} {pre rest : List Nat} {h : SetHistory} {v : Check.V} {x : SExpr}
    (hit : xs[i]? = some x) (init : SetStart d xs b w p s)
    (order : List.range xs.length = pre ++ i::rest)
    (prior : (setLoop d xs p pre (setSeed w p)).run s = .ok (h,a))
    (checked : ElementCheck d xs b s p i x a h.1 v u) :
    ∃ start t, (start.cur = b.cur ∧ start.within = b.within) ∧
      BodyExpr.ListPosition d xs b w i start t ∧
      (Check.exprAt d x t).run start = .ok (v,elementPost p i s u) := by
  have stable {r y} (pick : (findPivot xs).run b = .ok (y,r)) : r = b :=
    (BodyExpr.seedIndexRun (xs := xs) (indices := List.range xs.length) pick).1
  cases checked with
  | reused found _ pick run =>
    obtain rfl := stable pick
    subst p
    cases init with
    | found =>
      exact ⟨_,_,⟨rfl,rfl⟩,.first pick,by simpa [elementPost] using run⟩
  | fresh other run =>
    have ne : p.map Prod.fst ≠ some i := by
      intro eq
      obtain ⟨⟨j,y⟩,found,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact other j y found rfl
    rw [elementPost,ite_eq_right ne]
    obtain ⟨same,pos⟩ := setPrefixPosition (rest := rest) prior other
    rw [← order] at pos
    refine ⟨a,h.1,?_,?_,run⟩
    · cases init with
      | expected => exact same
      | absent pick => rwa [stable pick] at same
      | found pick seed =>
        obtain rfl := stable pick
        obtain ⟨_,unit,owner,_⟩ := BodyExpr.exprPreserves seed
        exact ⟨same.1.trans unit,same.2.trans owner⟩
    · cases init with
      | expected => exact .direct (.inl (by simp)) pos
      | absent pick =>
        obtain rfl := stable pick
        exact .direct (.inr pick) pos
      | found pick seed =>
        obtain rfl := stable pick
        exact .later pick seed pos

/-- Read the operand at its actual exit at every reached set depth. -/
theorem elementWriteAtVisit {xs : List SExpr} {sp : Span} {raw mid result Φ Γ τ}
    {p : Pivot} {s a u : St} {i : Nat} {pre rest : List Nat} {h : SetHistory}
    {v : Check.V} {x : SExpr}
    (here : ExprReached rs (d+2) b (.mk (.set xs) sp) w raw mid result z n Φ Γ c τ)
    (hit : xs[i]? = some x) (init : SetStart d xs b (elementWant w) p s)
    (order : List.range xs.length = pre ++ i::rest)
    (prior : (setLoop d xs p pre (setSeed (elementWant w) p)).run s = .ok (h,a))
    (checked : ElementCheck d xs b s p i x a h.1 v u) :
    BodyStmt.TypeWrite.Survives c (elementPost p i s u) x.sp := by
  obtain ⟨_,_,same,pos,run⟩ := elementPosition hit init order prior checked
  rw [← List.getElem!_of_getElem? hit] at run ⊢
  exact enclosedWrite here.selected here.path (here.path.anchored.setElement pos run) same run

/-- Use the committed write at the checker-selected occurrence,
including an element checked before the loop and reused later. -/
theorem setChildrenAtVisit {l : Nat} {xs : List SExpr} {sp : Span}
    {raw mid result Φ Γ τ}
    (here : ExprReached rs (d+2) b (.mk (.set xs) sp) w raw mid result z (n+1) Φ Γ c τ)
    (children : SetChildren st d l n Φ Γ c b mid xs w raw False) :
    SetChildren st d l n Φ Γ c b mid xs w raw := by
  intro vs t σ p s r kind lay run init loop done i x pre rest h a v u hit order len prior op last
  apply completeArgument (children vs t σ p s r kind lay run init loop done
    i x pre rest h a v u hit order len prior op last)
  intro _
  apply elementWriteAtVisit here hit init order prior (v := v)
  cases op with
  | reused found skip find read => exact .reused found skip find read.checked
  | fresh diff read => exact .fresh diff read.checked

/-- A plain literal tree needs no recursive translation once the
committed parent supplies all its recordings. -/
def NeedsTranslation (c : Cx) (e : SExpr) : Prop :=
  ¬ LiteralTree (fun pos => c.wantAtRec c.unit pos = none) e

private theorem completeBits {l : Nat} {Φ Γ τ v} {p : Prop}
    (keep : ¬ p → WritesInside c b z e)
    (children : BitInputs d l n Φ Γ c τ b w e v z p) :
    BitInputs d l n Φ Γ c τ b w e v z := by
  obtain ⟨kind,pos⟩ := e
  cases kind <;> try exact children
  case set xs =>
    cases xs with
    | nil => exact children
    | cons a xs =>
      intro i raw mid depth visit
      exact completeSet visit keep (children i raw mid depth visit)

private theorem completeProbe {j k : Nat} {l r : SExpr} {sp : Span} {raw mid result Φ Γ τ}
    {x m t start expected y u σ}
    (here : ExprReached rs (d+2) b (.mk (.binary .in_ l r) sp) w raw mid result z n Φ Γ c τ)
    (order : ProbeOrder d b l r mid x m t start expected y u)
    (layout : Front.lay c.st Front.layDepth x.ty = some σ)
    (scan : BodyLimits.AtTypeScan j c k l)
    (rest : NeedsTranslation c l → ∃ a, trAt k Φ Γ c σ l = .ok a) :
    ∃ a, trAt k Φ Γ c σ l = .ok a := by
  by_cases need : NeedsTranslation c l
  · exact rest need
  exact order.literalArgument here.toTrace here.recording (membershipInsideAtVisit here)
    (Classical.byContradiction need) layout scan

private theorem completeEndpoint {i j k : Nat} {Φ Γ v}
    (checked : (Check.exprAt i e (some .int)).run b = .ok (v,z)) (active : b.record = true)
    (keep : WritesInside c b z e)
    (rest : NeedsTranslation c e → BodyLimits.AtTypeScan j c k e →
      ∃ t, trAt k Φ Γ c .int e = .ok t)
    (scan : BodyLimits.AtTypeScan j c k e) :
    ∃ t, trAt k Φ Γ c .int e = .ok t := by
  by_cases need : NeedsTranslation c e
  · exact rest need scan
  obtain ⟨_,_,_,_,visit⟩ := BodyExpr.traceExpr checked
  have op : LiteralOperand i j k c b e (some .int) v z .int :=
    ⟨checked,active,visit.intLayout,scan⟩
  exact op.argument (.inl rfl) (by intro lit; cases lit)
    (LiteralTree.input (Classical.byContradiction need) op rfl keep)

/-- The selected check supplies all operand writes, including nested
bit-set elements. Only translation still depends on the child case. -/
theorem probeChildrenAtVisit {j k : Nat} {l r : SExpr} {sp : Span} {raw mid result Φ Γ τ}
    (here : ExprReached rs (d+2) b (.mk (.binary .in_ l r) sp) w raw mid result z n Φ Γ c τ)
    (children : ProbeChildren d j k Φ Γ c b mid l r False (NeedsTranslation c)) :
    ProbeChildren d j k Φ Γ c b mid l r := by
  unfold ProbeChildren at children ⊢
  split
  · intro range
    obtain ⟨_,_,lhs,lower,upper⟩ := children range
    have saved := range.writes here.toTrace (membershipInsideAtVisit here)
    have ends := range.endpoints saved.2
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr range.left
    have active := (((BodyHistory.Pass.step range.i).exprAt _ _).run
      (b := true) range.lower).record.trans here.recording
    exact ⟨fun _ => saved.2 (.here range.right),
      fun _ => saved.1,
      fun _ scan => completeProbe here range.order trace.intLayout scan fun need => lhs need scan,
      fun _ => completeEndpoint range.lower here.recording ends.1 lower,
      fun _ => completeEndpoint range.upper active ends.2 upper⟩
  · rename_i other
    split at children
    · exact False.elim (other _ _ _ _ rfl)
    intro x m t start expected y u order
    obtain ⟨_,terms⟩ := children x m t start expected y u order
    have saved := order.writes here.toTrace (membershipInsideAtVisit here)
    refine ⟨fun _ => saved.2 (.here order.right),?_⟩
    split <;> rename_i bits <;> rw [bits] at terms
    · obtain ⟨_,left,right⟩ := terms
      refine ⟨fun _ => saved.1,?_,?_⟩
      · intro layout _ scan child
        exact completeProbe here order layout scan fun need => left layout need scan child
      intro layout _
      by_cases need : NeedsTranslation c r
      · exact completeBits (fun _ => saved.2) (right layout need)
      exact (Classical.byContradiction need).bitInputs order.right
        (order.rightRecord here.recording) layout saved.2
    · intro σ lhs rhs
      obtain ⟨probe,domain⟩ := terms σ lhs rhs
      refine ⟨fun _ scan => completeProbe here order lhs scan fun need => probe need scan,?_⟩
      intro _ scan
      by_cases need : NeedsTranslation c r
      · exact domain need scan
      exact (LiteralTree.ready (Classical.byContradiction need) order.right
        (order.rightRecord here.recording) rhs saved.2 scan).1

/-- Only this occurrence's site is needed for the layout read.
The shared expression history covers full and intrinsic exits. -/
theorem layoutAtUse {u : St} {r v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    (here : BodyExpr.BodyUse rs d b e w r u v z n Φ Γ c τ) :
    c.tyAt e.sp = .ok τ := by
  obtain ⟨_,inner⟩ := here.finish.inner
  have history := BodyExpr.typeHistory here.selected here.scan c here.path inner
  obtain ⟨t,read,same⟩ := history.layout (st := st)
    (here.path.innerRecording here.selected inner) here.site (BodyExpr.innerSlot inner)
  apply BodyExpr.collectionRead
  unfold BodyExpr.RecordedLayout
  rw [read,here.finalState]
  exact same.trans ((here.finish.layout st Front.layDepth).symm.trans here.layout)

/-- Translate a plain set domain in the scanner's caller, including
the recursive use by sum. The checked element layout alone would
not establish that the enclosing set fits the layout depth. Read the
set type at the scanned expression and recover its actual layout. -/
theorem DomainIH.literalSet {l : Nat} {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx}
    {xs : List SExpr} {sp : Span} {t : Check.Ty}
    (tree : LiteralTree (fun pos => cx.wantAtRec cx.unit pos = none) (.mk (.set xs) sp))
    (scope : literalSource c = literalSource cx)
    (active : b.record = true)
    (keep : WritesInside cx b z (.mk (.set xs) sp)) :
    DomainIH l d n Φ Γ cx c b z (.in_ (.mk (.set xs) sp)) t := by
  intro σ element i v _ checked kind scan
  obtain ⟨depth,raw,mid,_,trace⟩ := BodyExpr.traceExpr checked
  cases depth with
  | zero => have bad := trace.body; rw [Check.exprBodyAt.eq_def] at bad; contradiction
  | succ depth =>
    cases l with
    | zero => contradiction
    | succ j =>
      have paid := scan
      unfold BodyLimits.Scanned at paid
      obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite paid
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt room))
      obtain ⟨_,hit,_,equal⟩ := BodyStmt.TypeWrite.agreement checked active (keep (.here checked))
      rw [equal rfl,kind] at hit
      change cx.tyAtRec cx.unit sp = some (.set t) at hit
      change BodyLimits.site cx sp = .ok () at site
      obtain ⟨_,layout⟩ := BodyExpr.siteLayout site hit
      obtain ⟨_,rfl,inner⟩ := setLayout layout
      have state := congrArg Prod.fst scope
      change c.st = cx.st at state
      rw [state,inner] at element
      rw [Option.some.inj element] at layout
      have read : c.tyAt sp = .ok (.set σ) := by
        rw [(literalReads scope sp).1]
        apply BodyExpr.collectionRead
        change BodyExpr.RecordedLayout cx sp (.set σ)
        unfold BodyExpr.RecordedLayout
        rw [hit]
        exact layout
      have plain : cx.wantAtRec cx.unit sp = none := by
        cases tree with
        | atom leaf => cases leaf
        | set clean => exact clean
      have result : Front.lay cx.st Front.layDepth v.ty = some (.set σ) := by rwa [kind]
      refine (setAtTrace (Φ := Φ) (Γ := Γ) scope trace active rfl result plain read scan ?_).1
      intro h eq _
      subst depth
      exact tree.setInputsIn trace scope keep

/-- At every reached depth, a collection of plain literals needs
no per-child translation or recording premise. The scan still fixes
every translation allowance, including direct bit-vector arguments. -/
theorem LiteralTree.collection {l : Nat} {raw mid result Φ Γ τ}
    (tree : LiteralTree (fun pos => c.wantAtRec c.unit pos = none) e)
    (group : ¬ Atomic e)
    (here : ExprReached rs (d+1) b e w raw mid result z (n+1) Φ Γ c τ)
    (scan : Scanned (l+1) c (n+1) (.value e)) :
    Ready (n+1) Φ Γ c e τ := by
  have saved : WritesInside c b z e := by
    intro x post site
    cases tree with
    | atom leaf _ => exact False.elim (group leaf)
    | set => exact setInsideAtVisit here site
    | map => exact mapInsideAtVisit here site
  obtain ⟨_,_,_,run⟩ := here.continuation
  exact tree.ready run here.recording (by rw [here.finalState]; exact here.layout) saved scan

theorem collectionOfScan {l : Nat} {raw mid result Φ Γ τ}
    (here : ExprReached rs (d+1) b e w raw mid result z (n+1) Φ Γ c τ)
    (group : ¬ Atomic e)
    (scan : Scanned (l+1) c (n+1) (.value e))
    (rest : NeedsTranslation c e → Ready (n+1) Φ Γ c e τ) :
    Ready (n+1) Φ Γ c e τ := by
  by_cases tree : LiteralTree (fun pos => c.wantAtRec c.unit pos = none) e
  · exact tree.collection group here scan
  exact rest tree

/-- Standalone set-literal translation. The expression induction
handles set literals directly, outside its pending cases. -/
theorem setLiteralAtVisit {i j : Nat} {xs : List SExpr} {sp : Span} {r u v Φ Γ τ}
    (here : ExprReached rs (i+1) b (.mk (.set xs) sp) w r u v z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (j+1) c (n+1) (.value (.mk (.set xs) sp)))
    (items : NeedsTranslation c (.mk (.set xs) sp) → ∀ d, i = d+1 → xs ≠ [] →
      SetChildren st d j n Φ Γ c b u xs w r False) :
    Ready (n+1) Φ Γ c (.mk (.set xs) sp) τ := by
  apply collectionOfScan here (by intro leaf; cases leaf) scan
  intro need
  apply setAtTrace rfl here.toTrace here.recording here.finalState here.layout plain
    (layoutAtUse here.useBody) scan
  intro d eq nonempty
  subst i
  exact setChildrenAtVisit here (items need d rfl nonempty)

/-- Standalone map-literal translation at the actual scan budget. -/
theorem mapLiteralAtVisit {i j : Nat} {pairs : List (SExpr × SExpr)} {sp : Span} {r u v Φ Γ τ}
    (here : ExprReached rs (i+1) b (.mk (.map pairs) sp) w r u v z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (j+1) c (n+1) (.value (.mk (.map pairs) sp)))
    (items : NeedsTranslation c (.mk (.map pairs) sp) →
      MapChildren st i j n Φ Γ c b u pairs w r False) :
    Ready (n+1) Φ Γ c (.mk (.map pairs) sp) τ := by
  apply collectionOfScan here (by intro leaf; cases leaf) scan
  intro need
  exact mapAtTrace rfl here.toTrace here.recording here.finalState here.layout plain
    (layoutAtUse here.useBody) scan (mapChildrenAtVisit here (items need))

end Recording

open BodyExpr (BodyUse IfScan IfFirst IfBranches MatchHistory MeetInputs RowWork NestedScopes)

/-- A sibling join or a width probe consumes at least three checker
levels below its parent. A flattened prefix still has the same upper
bound on its depth, even when the parent is not a value check. -/
theorem innerDepth {r v : Check.V} {u : St}
    (finish : BodyExpr.Finish rs c n d b e w r u v z)
    (missing : ¬ BodyExpr.Trace d b e w r u v z) :
    d+5 < checkDepth := by
  cases finish with
  | full trace => exact (missing trace).elim
  | sibling parent _ _ _ _ _ _ _ _ =>
    have := parent.depth.1
    omega
  | typed parent _ _ prev _ _ _ _ =>
    have := parent.depth.1
    cases prev <;> omega
  | probe parent _ _ _ _ _ _ _ => exact parent.depth.1

/-- At statement depth the body induction carries a full checked
visit, including the expected-value continuation. -/
theorem statementReached {u : St} {r v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    (here : BodyUse rs d b e w r u v z n Φ Γ c τ) (shallow : ¬ PendingWrite (d+2)) :
    ExprReached rs d b e w r u v z n Φ Γ c τ := by
  refine ⟨?_,here.toFrame,here.selected,here.scan,here.path,here.functions,here.site,here.layout⟩
  apply Classical.byContradiction
  intro missing
  have := innerDepth here.finish missing
  unfold PendingWrite at shallow
  omega

/-- The two ways the intrinsic continuation can differ from a full
visit. Keep the actual sibling expectation and the probe's Int hint. -/
inductive InnerCause (t : Check.Ty) : Option Check.Ty → Prop where
  | join {left} (accepts : Check.compatible t (Check.siblingTy left) = true)
      (coerce : Check.needsCoerce t (Check.siblingTy left) = true) :
      InnerCause t (some (Check.siblingTy left))
  | width (bits : Check.isBv t = true) : InnerCause t (some .int)

private theorem joinCause {l r p q : Check.V} {b u z a : St} {d : Nat} {e : SExpr}
    (body : (Check.exprBodyAt d e (some (Check.siblingTy l.ty))).run b = .ok (r,u))
    (inner : (Check.exprInnerAt (d+1) e (some (Check.siblingTy l.ty))).run b = .ok (r,z))
    (join : (Check.pairCheckedV l r e.sp).run z = .ok ((p,q),a))
    (missing : ¬ BodyExpr.Trace d b e (some (Check.siblingTy l.ty)) r u r z) :
    Check.compatible r.ty (Check.siblingTy l.ty) = true ∧
      Check.needsCoerce r.ty (Check.siblingTy l.ty) = true := by
  unfold Check.pairCheckedV at join
  obtain ⟨_,_,expect,_⟩ := BodyHistory.bindRun join
  have accepts : Check.compatible r.ty (Check.siblingTy l.ty) = true := by
    unfold Check.expectTy at expect
    split at expect
    · assumption
    · obtain ⟨_,_,_,next⟩ := BodyHistory.bindRun expect
      obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun next
      contradiction
  refine ⟨accepts,?_⟩
  apply Classical.byContradiction
  intro need
  have off := Bool.eq_false_iff.mpr need
  have nat : (Check.siblingTy l.ty == Check.Ty.nat) = false := by
    cases l.ty <;> simp only [Check.siblingTy] <;> rfl
  have narrow : Check.narrowsToNat r.ty (Check.siblingTy l.ty) = false := by
    simp only [Check.narrowsToNat,nat,Bool.and_false]
  have unchanged : (Check.expectedV e r (some (Check.siblingTy l.ty))).run z = .ok (r,z) := by
    simp only [Check.expectedV,Check.expectTy,accepts,nat,narrow,off,Check.coerce,
      Bool.not_true,Bool.not_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    split <;> simp only [StateT.run_bind,StateT.run_get,pure_bind]
    repeat' first | rfl | split
  apply missing
  refine ⟨body,by intro t eq; cases eq; exact accepts,⟨z,inner,unchanged,?_⟩,?_⟩
  · rw [Check.exprAt.eq_def]
    dsimp only
    rw [StateT.run_bind,inner,BodyHistory.okBind]
    exact unchanged
  · simp only [Check.coerce,off,Bool.not_false,↓reduceIte]

/-- If the expected call would leave the result and both recording
tables unchanged, the very same states witness a full trace. -/
theorem innerCause {r v : Check.V} {u : St}
    (finish : BodyExpr.Finish rs c n d b e w r u v z)
    (missing : ¬ BodyExpr.Trace d b e w r u v z) : InnerCause r.ty w := by
  cases finish with
  | full trace => exact (missing trace).elim
  | sibling _ _ _ _ _ _ body inner join | typed _ _ _ _ _ body inner join =>
    obtain ⟨accepts,need⟩ := joinCause body inner join missing
    exact .join accepts need
  | probe _ _ _ _ _ _ width _ => exact .width width

private theorem noCoerceInt (t : Check.Ty) : Check.needsCoerce t .int = false := by
  rw [Check.needsCoerce.eq_def]
  split
  · rfl
  cases t <;> rfl

/-- An Int hint with no full continuation singles out the width
probe. The parent fixes the budget, domain and actual post-state
used to start the right operand. -/
theorem widthAtUse {u : St} {r v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    (here : BodyUse rs d b e w r u v z n Φ Γ c τ)
    (missing : ¬ BodyExpr.Trace d b e w r u v z) (hint : w = some .int) :
    Check.isBv r.ty = true ∧ (∃ sign width, τ = .bv sign width) ∧ v = r ∧
    (Check.exprInnerAt (d+1) e (some .int)).run b = .ok (r,z) ∧
    ∃ m domain sp want y post,
      BodyExpr.ValuePath rs c (d+5) b (.mk (.binary .in_ e domain) sp) want m ∧
      c.wantAtRec c.unit sp = none ∧ n = m-3 ∧ Check.literalSet domain = true ∧
      (Check.exprAt (d+1) domain (some (.set r.ty))).run z = .ok (y,post) := by
  have layout := here.layout
  cases here.finish with
  | full trace => exact (missing trace).elim
  | sibling _ _ _ _ _ _ body inner join | typed _ _ _ _ _ body inner join =>
    have need := (joinCause body inner join missing).2
    rw [Option.some.inj hint,noCoerceInt] at need
    contradiction
  | probe parent plain paid literal _ inner width rhs =>
    refine ⟨width,?_,rfl,inner,_,_,_,_,_,_,parent,plain,paid,literal,rhs⟩
    cases ty : r.ty <;> rw [ty] at width <;> try contradiction
    exact BodyExpr.bitsLayout layout ty

/-- An unchanged expectation rules out a coercing sibling. Only the
Int probe can still omit the full visit, and it needs a bit-vector. -/
private theorem unchangedReached {u : St} {r v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    (here : BodyUse rs d b e w r u v z n Φ Γ c τ)
    (stable : ∀ t, w = some t → Check.needsCoerce r.ty t = false)
    (probe : w = some .int → Check.isBv r.ty = false) :
    ExprReached rs d b e w r u v z n Φ Γ c τ := by
  refine ⟨?_,here.toFrame,here.selected,here.scan,here.path,here.functions,here.site,here.layout⟩
  apply Classical.byContradiction
  intro missing
  cases innerCause here.finish missing with
  | join _ need => exact Bool.false_ne_true ((stable _ rfl).symm.trans need)
  | width bits => exact Bool.false_ne_true ((probe rfl).symm.trans bits)

/-- Both component targets have already been applied by the map loop. -/
theorem mapReached {pairs : List (SExpr × SExpr)} {sp : Span} {r u v Φ Γ τ}
    (here : BodyUse rs (d+1) b (.mk (.map pairs) sp) w r u v z n Φ Γ c τ) :
    ExprReached rs (d+1) b (.mk (.map pairs) sp) w r u v z n Φ Γ c τ := by
  apply unchangedReached here (mapNoCoerce here.finish.body)
  intro _
  obtain ⟨_,_,_,shape,_⟩ := mapPairsRun here.finish.body
  rw [shape]
  rfl

/-- A nonempty set fixes its element target. Empty braces adopt the
probe's Int hint directly, so neither branch supplies a bit width. -/
theorem setReached {xs : List SExpr} {sp : Span} {r u v Φ Γ τ}
    (here : BodyUse rs (d+1) b (.mk (.set xs) sp) w r u v z n Φ Γ c τ) :
    ExprReached rs (d+1) b (.mk (.set xs) sp) w r u v z n Φ Γ c τ := by
  apply unchangedReached here (setNoCoerce here.finish.body)
  intro hint
  have body := here.finish.body
  by_cases empty : xs = []
  · rw [empty,hint,Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k,List.isEmpty_nil,↓reduceIte] at body
    cases body
    rfl
  obtain ⟨_,_,_,shape⟩ := nonemptySetRun empty body
  rw [shape]
  rfl

/-- A Boolean result neither fixes a bit width nor coerces to a
sibling type, including when an enclosing comparison checks it last. -/
theorem noBooleanInner {w : Option Check.Ty} : ¬ InnerCause .bool w := by
  intro cause
  cases cause with
  | width bits => contradiction
  | join _ need =>
    rw [Check.needsCoerce.eq_def] at need
    split at need <;> contradiction

/-- Boolean occurrences have a full trace even at nested depths. -/
theorem booleanReached {u : St} {r v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    (here : BodyUse rs d b e w r u v z n Φ Γ c τ) (boolean : r.ty = .bool) :
    ExprReached rs d b e w r u v z n Φ Γ c τ := by
  refine ⟨?_,here.toFrame,here.selected,here.scan,here.path,here.functions,here.site,here.layout⟩
  apply Classical.byContradiction
  intro missing
  have cause := innerCause here.finish missing
  rw [boolean] at cause
  exact noBooleanInner cause

/-- The sum checker returns Nat or Int. Even a Nat sibling gives an
Int hint, so an intrinsic sum has neither a narrowing sibling nor the
fixed width required to bypass the expected-site continuation. -/
theorem noSumInner {t : Check.Ty} {w : Option Check.Ty}
    (numeric : t = .nat ∨ t = .int) : ¬ InnerCause t w := by
  intro cause
  cases cause with
  | width bits => rcases numeric with rfl | rfl <;> contradiction
  | @join left _ need =>
    have nat : (Check.siblingTy left == Check.Ty.nat) = false := by
      cases left <;> simp only [Check.siblingTy] <;> rfl
    rw [Check.needsCoerce.eq_def] at need
    simp only [Check.narrowsToNat,nat,Bool.and_false,Bool.false_eq_true,↓reduceIte] at need
    rcases numeric with rfl | rfl <;> split at need <;> contradiction

theorem sumReached {u : St} {r v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    {whole : List SBinder} {block : _root_.Surface.Block} {sp : Span}
    (here : BodyUse rs (d+1) b (.mk (.quant .sum whole block) sp) w r u v z n Φ Γ c τ) :
    ExprReached rs (d+1) b (.mk (.quant .sum whole block) sp) w r u v z n Φ Γ c τ := by
  refine ⟨?_,here.toFrame,here.selected,here.scan,here.path,here.functions,here.site,here.layout⟩
  apply Classical.byContradiction
  intro missing
  exact noSumInner (sumResult here.finish.body) (innerCause here.finish missing)

/-- Membership always computes a Boolean, including the branch
whose left operand was only probed. The parent therefore has its
full trace under any hint and at any reached depth. -/
theorem membershipReached {l domain : SExpr} {sp : Span} {u : St} {r v : Check.V}
    {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    (here : BodyUse rs d b (.mk (.binary .in_ l domain) sp) w r u v z n Φ Γ c τ) :
    ExprReached rs d b (.mk (.binary .in_ l domain) sp) w r u v z n Φ Γ c τ := by
  apply booleanReached here
  have body := here.finish.body
  cases d with
  | zero => rw [Check.exprBodyAt.eq_def] at body; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    cases i with
    | zero => rw [Check.binaryAt.eq_1] at body; contradiction
    | succ j => exact (probeRun (d := j) (sp := sp) (l := l) (r := domain) (want := w) body).1

/-- Standalone membership translation from a body use. This takes
no pending-syntax premise. Nested visits still need the actual scan,
the parent lookup and the probe-order children. -/
theorem membershipAtUse {i j k : Nat} {l domain : SExpr} {sp : Span} {u : St}
    {r v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    (here : BodyUse rs (i+1) b (.mk (.binary .in_ l domain) sp) w r u v z (k+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (j+1) c (k+1) (.value (.mk (.binary .in_ l domain) sp)))
    (children : ∀ d, i = d+1 → ProbeRun d b l domain u →
      ProbeChildren d j (k-1) Φ Γ c b u l domain False (NeedsTranslation c)) :
    Ready (k+1) Φ Γ c (.mk (.binary .in_ l domain) sp) τ := by
  have visit := membershipReached here
  apply scannedMembership visit plain scan
  intro d eq run
  subst i
  exact probeChildrenAtVisit visit (children d rfl run)

private theorem nonliteralScan {e : SExpr} (other : ¬ BodyExpr.ScanLiteral e.k)
    (visit : BodyExpr.VisitScan c n e) : ∃ j, Scanned (j+1) c n (.value e) := by
  have value : ∃ j, Scanned j c n (.value e) := by
    cases visit with
    | value h => exact ⟨_,h⟩
    | expected h _ =>
      unfold BodyLimits.AtTypeScan at h
      obtain ⟨_,_,walk⟩ := BodyLimits.splitRun h
      split at walk
      · apply False.elim
        apply other
        rw [‹e.k = _›]
        constructor
      · apply False.elim
        apply other
        rw [‹e.k = _›]
        constructor
      · exact ⟨_,walk⟩
  obtain ⟨_ | j,walk⟩ := value
  · contradiction
  exact ⟨j,walk⟩

/-- A pending occurrence is never a direct integer literal. In particular
an expected-site scan must continue into its value walk. -/
theorem pendingScan {t : Check.Ty} (pending : Pending c t e.k)
    (visit : BodyExpr.VisitScan c n e) : ∃ j, Scanned (j+1) c n (.value e) := by
  refine nonliteralScan ?_ visit
  intro literal
  obtain ⟨kind,s⟩ := e
  change BodyExpr.ScanLiteral kind at literal
  cases literal <;> contradiction

/-- The input of the expression induction suffices for every plain
set or map tree. An expected-site scan also has to walk the collection
itself, and pays for a positive value budget. -/
theorem LiteralTree.collectionAtUse {e : SExpr} {c : Cx} {r u v Φ Γ τ}
    (tree : LiteralTree (fun pos => c.wantAtRec c.unit pos = none) e)
    (group : ¬ Atomic e)
    (here : BodyUse rs d b e w r u v z n Φ Γ c τ)
    (visit : BodyExpr.VisitScan c n e) : Ready n Φ Γ c e τ := by
  have other : ¬ BodyExpr.ScanLiteral e.k := by
    cases tree with
    | atom leaf _ => exact (group leaf).elim
    | set | map => intro h; cases h
  obtain ⟨j,scan⟩ := nonliteralScan other visit
  cases n with
  | zero =>
    unfold BodyLimits.Scanned at scan
    have := (BodyLimits.Failure.valueSite scan).2
    omega
  | succ k =>
    cases d with
    | zero =>
      have bad := here.finish.body
      rw [Check.exprBodyAt.eq_def] at bad
      contradiction
    | succ i =>
      have reached : ExprReached rs (i+1) b e w r u v z (k+1) Φ Γ c τ := by
        cases tree with
        | atom leaf _ => exact (group leaf).elim
        | set => exact setReached here
        | map => exact mapReached here
      exact tree.collection group reached scan

/-- Only a choice or a declared containment method in this family can
supply a fixed width. Keep the remaining syntax in the shared induction. -/
def WidthChildren (st : St) (i j n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (b u : St) (e : SExpr) (τ : Ty) : Prop :=
  match e with
  | .mk (.quant .choose whole (.mk ss tail bsp)) _ =>
      ∀ d k x path pos dom binder, i = d+1 → n = k+1 →
        whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
        ChooseChildren j d k Φ Γ c b u x path pos dom binder ss tail bsp τ
  | .mk (.quant .all ..) _ | .mk (.quant .exists_ ..) _ | .mk (.quant .sum ..) _
  | .mk (.setOf ..) _ | .mk (.mapOf ..) _
  | .mk (.call (.mk (.path ⟨[⟨"maps",_⟩],_⟩) _) _) _ => True
  | .mk (.method recv m args) _ =>
      if m.text = "contains" ∨ m.text = "contains_key" then
        ∀ d, i = d+1 → ContainsChildren st d j (n-1) Φ Γ c b u recv m args τ
      else Ready (n+1) Φ Γ c e τ
  | _ => Ready (n+1) Φ Γ c e τ

theorem widthPending {i j : Nat} {u : St} {r v : Check.V}
    {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    (here : BodyUse rs (i+1) b e w r u v z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit e.sp = none)
    (bits : Check.isBv r.ty = true)
    (scan : Scanned (j+1) c (n+1) (.value e))
    (children : WidthChildren st i j n Φ Γ c b u e τ) :
    Ready (n+1) Φ Γ c e τ := by
  unfold WidthChildren at children
  split at children
  · exact chooseAtUse here plain scan children
  · rw [booleanResult true here.finish.body] at bits
    contradiction
  · rw [booleanResult false here.finish.body] at bits
    contradiction
  · rcases sumResult here.finish.body with val | val <;> rw [val] at bits <;> contradiction
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,val,_⟩ := setRun here.finish.body
    rw [val] at bits
    contradiction
  · obtain ⟨_,_,val⟩ := mapProjectionResult scan here.finish.body
    rw [val] at bits
    contradiction
  · exact (mapsNotWidth plain scan here.finish.body bits).elim
  · split at children
    · rename_i name
      exact containsAtUse here plain name scan children
    · exact children
  · exact children

/-- Use the scanner's caller for recordings and the final binder
environment for translation. The guard runs first when present. -/
structure ProjectionVisits (rs : BodyLimits.RequestRoots st) (l d budget : Nat)
    (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (before after : St) (whole : List SBinder)
    (value : SExpr) (filter : Option SExpr) (w : Option Check.Ty) : Prop where
  domains : ∀ s, Check.enter.run before = .ok ((),s) →
      UnionInputs rs l d s whole budget Φ Γ cx
  body : ∀ s r m u a y σ, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) whole false).run s = .ok (r,m) →
      FilterRun (d+1) m u filter → Check.leave.run y = .ok ((),after) →
      ∀ j Δ c, LocalBinders rs d s whole budget Δ cx m r [] j Φ Δ c →
      UnionPrefix Φ Γ cx whole budget j Δ c [] →
      BodyStmt.Frame u Δ c →
      LiteralOperand (d+1) l (j+1) cx u value (elementWant w) a y σ →
      (∀ f v, filter = some f →
        LiteralOperand (d+1) l (j+1) cx m f (some .bool) v u .bool →
        ArgumentInput l (j+1) Φ Δ cx c .bool f u) ∧
      ArgumentInput l (j+1) Φ Δ cx c σ value y

theorem ProjectionVisits.inputs {l budget : Nat} {Φ : FnTyEnv} {Γ : TyEnv}
    {u : St} {whole : List SBinder} {value : SExpr} {filter : Option SExpr}
    (visits : ProjectionVisits rs l d budget Φ Γ c b u whole value filter w)
    (state : c.st = st) :
    ProjectionInputs rs l d budget Φ Γ c b u whole value filter w := by
  refine ⟨visits.domains,?_⟩
  intro s r m start a y σ enter run guard checked layout leave j Δ cx bound path tests scan
  have frame := guard.frame bound.frame
  have op : LiteralOperand (d+1) l (j+1) c start value (elementWant w) a y σ :=
    ⟨checked,frame.recording,by rwa [state],scan⟩
  obtain ⟨test,project⟩ := visits.body s r m start a y σ enter run guard leave
    j Δ cx bound path frame op
  refine ⟨?_,op.atCaller path.caller project⟩
  intro f eq
  subst filter
  obtain ⟨v,checked⟩ := guard
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr checked
  have operand : LiteralOperand (d+1) l (j+1) c m f (some .bool) v start .bool :=
    ⟨checked,bound.frame.recording,trace.expectedLayout.trans rfl,tests f rfl⟩
  exact operand.atCaller path.caller (test f v rfl operand)

/-- The same operand obligations serve a full check and a coercing
sibling join. Only the separate width probe can discard all collection
projections before their children are visited. -/
def PendingChildren (rs : RequestRoots st) (i n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (b u : St) (e : SExpr) (w : Option Check.Ty) (τ : Ty) : Prop :=
  match e with
  | .mk (.quant .all whole (.mk ss tail pos)) _ =>
      ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k, i = d+1 → n = k+1 →
        BooleanInputs rs j d k Φ Γ c b whole ss tail pos
  | .mk (.quant .exists_ whole (.mk ss tail pos)) _ =>
      ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k, i = d+1 → n = k+1 →
        BooleanInputs rs j d k Φ Γ c b whole ss tail pos
  | .mk (.setOf value whole filter) _ =>
      ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k, i = d+1 → n = k+1 →
        ProjectionVisits rs j d k Φ Γ c b u whole value filter w
  | .mk (.quant .choose whole (.mk ss tail bsp)) _ =>
      ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k x path pos dom binder, i = d+1 → n = k+1 →
        whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
        ChooseChildren j d k Φ Γ c b u x path pos dom binder ss tail bsp τ
  | .mk (.quant .sum whole (.mk ss tail bsp)) _ =>
      ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k x path pos dom binder, i = d+1 → n = k+1 →
        whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
        SumChildren j d k Φ Γ c b u x path pos dom binder ss tail bsp
  | .mk (.mapOf key value whole) _ =>
      ∃ j, Scanned (j+1) c (n+1) (.value e) ∧
        MapProjectionInputs rs j i n Φ Γ c b u whole key value w
  | .mk (.method recv m args) _ =>
      if m.text = "contains" ∨ m.text = "contains_key" then
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d, i = d+1 →
          ContainsChildren st d j (n-1) Φ Γ c b u recv m args τ
      else Ready (n+1) Φ Γ c e τ
  | .mk (.call (.mk (.path ⟨[⟨"maps",_⟩],_⟩) _) args) _ =>
      ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d, i = d+1 →
        MapsChildren st d j (n-1) Φ Γ c b u args
  | _ => Ready (n+1) Φ Γ c e τ

theorem pendingAtUse {i : Nat} {u : St} {r v : Check.V}
    {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    (use : BodyUse rs (i+1) b e w r u v z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit e.sp = none)
    (read : c.tyAt e.sp = .ok τ)
    (children : PendingChildren rs i n Φ Γ c b u e w τ) :
    Ready (n+1) Φ Γ c e τ := by
  unfold PendingChildren at children
  split at children
  · obtain ⟨j,scan,inputs⟩ := children
    exact scannedBoolean true (booleanReached use (booleanResult true use.finish.body))
      plain scan inputs
  · obtain ⟨j,scan,inputs⟩ := children
    exact scannedBoolean false (booleanReached use (booleanResult false use.finish.body))
      plain scan inputs
  · obtain ⟨j,scan,parts⟩ := children
    exact setAtUse use plain read scan fun d k depth fuel =>
      (parts d k depth fuel).inputs use.finalState
  · obtain ⟨j,scan,inputs⟩ := children
    exact chooseAtUse use plain scan inputs
  · obtain ⟨j,scan,inputs⟩ := children
    exact scannedSum (sumReached use) plain scan inputs
  · obtain ⟨j,scan,parts⟩ := children
    exact mapProjectionAtUse use plain read scan parts
  · split at children
    · rename_i name
      obtain ⟨j,scan,operands⟩ := children
      exact containsAtUse use plain name scan operands
    · exact children
  · obtain ⟨j,scan,operands⟩ := children
    exact mapsAtUse use plain scan operands
  · exact children

/-- At the remaining expression cases, pass the induction hypothesis on
exactly as the shared induction supplies it. The collection cases take
scan and lookup evidence and the smaller operand obligations. -/
structure ValueInputsAt (rs : RequestRoots st) (c : Cx) : Prop extends BodyExpr.Observations rs c where
  meet : ∀ {i b e w r u v z n Φ Γ τ dst},
    BodyUse rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp = some dst → MeetInputs n Φ Γ c e τ dst
  conditional : ∀ {i b test yes other s w r u v z n Φ Γ τ walk j a hint y},
    BodyUse rs (i+1) b (.mk (.if_ test yes (some other)) s) w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit s = none →
    IfScan walk c n test yes other → i = j+1 → IfFirst j b w test yes other a hint y →
    IfBranches n Φ Γ c τ yes other
  branches : ∀ {i b x arms s w raw u v z n Φ Γ τ},
    BodyUse rs (i+1) b (.mk (.match_ x arms) s) w raw u v z (n+1) Φ Γ c τ →
    c.wantAtRec c.unit s = none → MatchHistory i n c b x arms s w raw u
  row : ∀ {i b p args gs base s w r u v z n Φ Γ τ},
    BodyUse rs (i+1) b (.mk (.struct p args gs base) s) w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit s = none → ¬ Pending c r.ty (.struct p args gs base) →
    RowWork u n c s r.ty τ gs base
  /-- Only nested coercing joins and width probes can still need
  an intrinsic translation. The checker finish supplies both facts. -/
  inner : ∀ {i b e w r u v z n Φ Γ τ},
    BodyUse rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp = none → Pending c r.ty e.k →
    ¬ BodyExpr.Trace (i+1) b e w r u v z → i+6 < checkDepth → InnerCause r.ty w →
    match w with
    | some .int => ∀ j, Scanned (j+1) c (n+1) (.value e) → WidthChildren st i j n Φ Γ c b u e τ
    | _ => PendingChildren rs i n Φ Γ c b u e w τ
  remaining : ∀ {i b e w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp = none → Pending c r.ty e.k →
    PendingChildren rs i n Φ Γ c b u e w τ

private theorem ValueInputsAt.rules {c : Cx} (inputs : ValueInputsAt rs c) :
    BodyExpr.Rules rs c where
  conditional := inputs.conditional
  branches := inputs.branches
  toObservations := inputs.toObservations
  meet := inputs.meet
  row := inputs.row
  remaining := by
    intro i b e w r u v z n Φ Γ τ use go plain pending
    by_cases trace : BodyExpr.Trace (i+1) b e w r u v z
    case neg =>
      have children := inputs.inner use go plain pending trace (innerDepth use.finish trace)
        (innerCause use.finish trace)
      split at children
      · obtain ⟨j,scan⟩ := pendingScan pending (inputs.scans.visits use.path)
        exact widthPending use plain (widthAtUse use trace rfl).1 scan (children j scan)
      · exact pendingAtUse use plain (layoutAtUse use) children
    have here : ExprReached rs (i+1) b e w r u v z (n+1) Φ Γ c τ :=
      ⟨trace,use.toFrame,use.selected,use.scan,use.path,use.functions,use.site,use.layout⟩
    exact pendingAtUse use plain (layoutAtUse use)
      (inputs.remaining here go plain pending)

structure ValueInputs (rs : RequestRoots st) (c : Cx) : Prop extends ValueInputsAt rs c where
  nested : ∀ {cx}, NestedScopes rs c cx → cx ≠ c → ValueInputsAt rs cx

theorem ValueInputs.cases {c : Cx} (inputs : ValueInputs rs c) : BodyExpr.Cases rs c where
  toRules := inputs.toValueInputsAt.rules
  nested := fun visit ne => (inputs.nested visit ne).rules

open BodyStmt (StmtReached Draw scanCx Maps)
variable {S : Ty}

/-- For a statement draw the expression supplies its checked post-frame
and element layout. A maps call supplies its two operands and pick reads.
The invocation rule belongs to the action-call induction. -/
structure BindingInputs (rs : RequestRoots st) (S : Ty) : Prop where
  invoke : BodyStmt.Invocations rs (Alg.act .empty S)
  draw : ∀ {d b ann s xs tail n Γ c w z v u t} {x one : Ident} {path pat pos fn arg sp},
    StmtReached rs true (d+1) b (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
      (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none arg]) sp) s :: xs) tail n Γ c →
    one.text = "one_of" → (ann.mapM (Check.tyAt d)).run b = .ok (w,z) →
    (Check.exprAt d arg (w.map Check.Ty.set)).run z = .ok (v,u) → v.ty = .set t →
    ∃ σ, Front.lay st Front.layDepth t = some σ ∧ BodyStmt.Frame u Γ c ∧
      ((¬ ∃ keys vals, Maps arg keys vals) → Scanned 1000 (scanCx c) n (.value arg) →
        ∃ t, tr n .empty Γ c arg = .ok ⟨.set σ,t⟩) ∧
      (∀ keys vals, Maps arg keys vals →
        Scanned 1000 (scanCx c) (n-1) (.value keys) →
        Scanned 1000 (scanCx c) (n-1) (.value vals) →
        ∀ i raw last left mid right kty vty, DrawCheck d z arg (w.map Check.Ty.set) v u
            keys vals i raw last left mid right kty vty →
          ∀ kt vt, σ = .map kt vt → Front.lay st Front.layDepth kty = some kt →
            Front.lay st Front.layDepth vty = some vt →
            ∃ (key : Tm .empty Γ (.set kt)) (val : Tm .empty Γ (.set vt)),
              tr (n-1) .empty Γ c keys = .ok ⟨.set kt,key⟩ ∧
              tr (n-1) .empty Γ c vals = .ok ⟨.set vt,val⟩ ∧
              PickInputs 1000 (n-1) .empty Γ (scanCx c) c vt keys vals key)

theorem bindingChildren (children : BindingInputs rs S) :
    BodyStmt.ActionLetChildren rs (Alg.act .empty S) where
  invoke := by
    intro d b p ann e s xs tail j Γ c w call z recv args here plain probe found seen σ f home pts
      layout defn params
    refine ⟨?_,children.invoke here plain probe found seen layout defn params⟩
    obtain ⟨_,read,run⟩ := probe
    exact ((here.frame.restore (BodyStmt.annotationPreserves read)).restore
      (BodyExpr.probePreserves run)).scope
  draw := by
    intro d b ann s xs tail n Γ c w z v u t x one path pat pos fn arg sp here name read expr set
    obtain ⟨σ,lay,frame,term,draw⟩ := children.draw here name read expr set
    refine ⟨σ,lay,frame.scope,term,?_⟩
    intro keys vals pair scan
    obtain ⟨i,raw,last,lhs,mid,rhs,kty,vty,checked⟩ := drawCheck pair expr
    obtain ⟨kt,vt,shape,kl,vl⟩ := checked.layouts set lay
    have visits := drawVisits scan
    obtain ⟨key,val,first,second,picks⟩ := draw keys vals pair visits.left visits.right
      i raw last lhs mid rhs kty vty checked kt vt shape kl vl
    refine ⟨kt,vt,key,val,shape,first,second,?_⟩
    cases n with
    | zero => rw [tr.eq_def] at first; contradiction
    | succ n =>
      intro ks closed
      have reads := scannedPicks visits picks ks closed
      refine ⟨reads.enough,?_⟩
      have go (pre rest : List Nat) (eq : List.range ks.length = pre ++ rest) :
          BodyStmt.Picks.Values .empty (pickEnv c vt Γ pre) c (n-pre.length) vt vals rest := by
        induction rest generalizing pre with
        | nil => trivial
        | cons i rest ih =>
          refine ⟨?_,?_⟩
          · rw [show n-pre.length-1 = n-1-pre.length by omega]
            exact reads.value pre i rest eq (BodyStmt.Picks.preserved here.path.pickFresh)
          · have more := ih (pre ++ [i]) (by simp [eq])
            simp only [List.length_append,List.length_singleton,← Nat.sub_sub,
              pickEnv,List.foldl_append,List.foldl_cons,List.foldl_nil] at more
            exact more
      exact go [] _ rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
