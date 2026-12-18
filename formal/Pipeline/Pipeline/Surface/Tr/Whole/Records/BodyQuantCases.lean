import Pipeline.Surface.Tr.Whole.Records.BodyQuantCalls
import Pipeline.Surface.Tr.Whole.Records.BodyQuantParent
import Pipeline.Surface.Tr.Whole.Records.BodyQuantEntries
import Pipeline.Surface.Tr.Whole.Records.BodyQuantProbe

/-! F0019, #440. Connect quantified and collection values to the
remaining branches of the shared reached expression induction. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots Scanned)
variable {st : St} {rs : RequestRoots st}

open BodyExpr (ExprReached Descent Pending Ready)

section Recording
variable {c : Cx} {e : SExpr} {b z : St} {d n : Nat} {w : Option Check.Ty}

private theorem statementDepth {tail step xs Γ}
    (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) : d = checkDepth-1 := by
  induction path <;> first | rfl | assumption

private theorem visitDepth {actual}
    (path : BodyExpr.VisitPath rs c actual d b e w n) : d ≤ checkDepth-1 := by
  induction path with
  | root _ _ pos => cases pos <;> omega
  | predicate site => exact Nat.le_of_eq (statementDepth site.path)
  | guard site | guardLet site | returned site _ _ =>
    have depth := statementDepth site.path
    omega
  | arithLeft _ _ _ _ left _ | logicLeft _ _ _ _ left _ => cases left <;> omega
  | _ => omega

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

section Actions
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyStmt (Suffixes StmtPath)
variable {xs : List SStmt} {tail : SExpr} {ret : Check.Ty}

/-- A guard or an ordinary action return uses the existing occurrence
count for the suffix. Preserve the exact post-state of its value
check through every later statement. -/
private structure ActionWrite (ret : Check.Ty) (d : Nat) (b : St) (xs : List SStmt)
    (tail e : SExpr) (z : St) : Prop where
  cost : ∀ n, Cost e.sp (suffixSites n xs tail) 1
  protect : ∀ {mode n u out}, let k := focus mode e.sp
    State k b → b.record = true → Room e.sp (suffixSites n xs tail) 1 →
    Suffixes d ret tail u true out b xs → State (save k z) u ∧ Recorded k e z

private theorem ActionWrite.next {a : St} {stmt : SStmt}
    (head : (Check.stepStmtAt d stmt).run a = .ok ((),b))
    (slot : ActionWrite ret d b xs tail e z) :
    ActionWrite ret d a (stmt :: xs) tail e z where
  cost n := by rw [suffixCons]; exact Cost.seq growsStmt (slot.cost n)
  protect := by
    intro mode n u out k h active room trace
    rw [suffixCons] at room
    obtain ⟨front,rest⟩ := room.split growsStmt (slot.cost n)
    obtain ⟨prior,flag⟩ := afterHead (child.stmt fun _ => front.none growsStmt) h
      (act := true) (d := d) (stmt := stmt) head
    cases trace with
    | cons run _ more =>
      change (Check.stepStmtAt _ _).run _ = _ at run
      rw [head] at run
      cases run
      exact slot.protect prior (flag.trans active) rest more

private theorem ActionWrite.guard {s : Span} {v}
    (run : (Check.exprAt d e (some .bool)).run b = .ok (v,z)) :
    ActionWrite ret (d+1) b (.require e s :: xs) tail e z where
  cost n := by rw [suffixCons,statements]; exact Cost.seq (costRoot _ _) growsSuffix
  protect := by
    intro mode n u out k h active room trace
    rw [suffixCons,statements] at room
    obtain ⟨node,rest⟩ := room.split (costRoot _ _) growsSuffix
    have saved := snapshot h active node run
    cases trace with
    | cons _ hd more =>
      cases hd with
      | guard test =>
        rw [run] at test
        cases test
        exact ⟨afterSuffix more (rest.none growsSuffix) saved.atNode,saved⟩

private theorem ActionWrite.returned {a : St} {v} (ordinary : BodyExpr.Ordinary e)
    (check : (Check.actionCallAt d e).run b = .ok (none,a))
    (run : (Check.exprAt d e (some ret)).run a = .ok (v,z)) :
    ActionWrite ret (d+1) b [] e e z where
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

/-- A child recording protected through its parent expression can be
lifted through a non-call return. The probe for a literal map reads
no action signature and leaves the checker state unchanged. -/
private theorem ActionWrite.returnedEntry {a out : St} {v sp pairs}
    (check : (Check.actionCallAt d (.mk (.map pairs) sp)).run b = .ok (none,a))
    (run : (Check.exprAt d (.mk (.map pairs) sp) (some ret)).run a = .ok (v,out))
    (cost : ∀ n, Cost e.sp (BodyLimits.Occurrence.visit n (.expr (.mk (.map pairs) sp))) 1)
    (protect : ∀ {mode n}, let k := focus mode e.sp
      State k a → a.record = true →
      Room e.sp (BodyLimits.Occurrence.visit n (.expr (.mk (.map pairs) sp))) 1 →
      State (save k z) out ∧ Recorded k e z) :
    ActionWrite ret (d+1) b [] (.mk (.map pairs) sp) e z where
  cost n := by rw [suffixNil]; exact cost n
  protect := by
    intro mode n u actual k h active room trace
    rw [suffixNil] at room
    have same : b = a := by
      cases d with
      | zero => contradiction
      | succ d =>
        rw [Check.actionCallAt.eq_def] at check
        simp only [_root_.Surface.Expr.k] at check
        cases check
        rfl
    subst a
    cases trace with
    | action step =>
      rcases BodyExpr.stepValue step (by trivial) with ⟨_,_,test⟩ | ⟨_,_,test,j,r,m,eq,visit⟩
      · rw [check] at test
        cases test
      · rw [check] at test
        cases test
        obtain ⟨_,_,_,last⟩ := visit.continuation
        rw [← eq,run] at last
        cases last
        exact protect h active room

private theorem actionRoot {g : Graph} {model : String} {r : BodyLimits.Root} {s : Span}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs true r b c) (body : r.fn.body = .mk xs tail s)
    (slot : ActionWrite rs.state (checkDepth-1) b xs tail e z) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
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
  have act : q.sig.action = true ∧ q.sig.result = rs.state := by
    have call := decl.callable
    rcases entry.requested with ⟨_,init,_⟩ | ⟨_,next,_⟩
    · rw [init] at call
      rw [← Option.some.inj call]
      exact ⟨rfl,rfl⟩
    · rw [next] at call
      rw [← Option.some.inj call]
      exact ⟨rfl,rfl⟩
  obtain ⟨cost,localRun⟩ := fromOrdinarySuffix (u := z) (BodyStmt.plainAt visit)
    (ordinaryRoot (.inl act.1)) body enter (slot.cost _) (by
      intro mode k h active room a v trace
      rw [act.1,act.2] at trace
      exact slot.protect h active room trace)
  have keep := committed selected visit cost localRun
  obtain ⟨state,unit,root,_⟩ := BodySound.requestedContext entry.requested
  exact keep.survives state (unit.trans (keep.unit.trans home).symm) (root.trans owner.symm)

private theorem actionPath {g : Graph} {model : String} {Γ : TyEnv} {step : Bool}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail step d b xs n Γ c) (act : step = true)
    (slot : ActionWrite rs.state d b xs tail e z) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  induction path with
  | root entry body =>
    subst step
    exact actionRoot history selected entry body slot
  | suffix _ head move ih =>
    have same := BodyStmt.moveCaller move
    rw [act] at head
    have keep := ih (slot.next head)
    change BodyStmt.TypeWrite.Survives (BodyStmt.caller _) z e.sp
    rw [same]
    exact keep

private theorem graphAction {g : Graph} {model : String} {r : BodyLimits.Root} {s : Span}
    (checked : Check.checkModel g model true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs true r b c (.graph g model)) (body : r.fn.body = .mk xs tail s)
    (slot : ActionWrite rs.state (checkDepth-1) b xs tail e z) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  obtain ⟨history⟩ := checkedHistory checked
  have replay := BodyStmt.stateEntry history
    (recordingStartOfStable (w := history) (resolvedInputStability history)) entry
  exact actionRoot history selected replay body slot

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
  constructor
  · apply actionPath history selected path rfl
    apply ActionWrite.returnedEntry check run (fun _ => entryCost (.inl rfl))
    intro mode j k before active room
    exact mapEntrySnapshot true visit prior left right later active before room
  · apply actionPath history selected path rfl
    apply ActionWrite.returnedEntry check run (fun _ => entryCost (.inr rfl))
    intro mode j k before active room
    exact mapEntrySnapshot false visit prior left right later active before room

end Actions

/-- A statement value is checked at one of the first two levels.
Only recursive expression edges can lead to a lower depth. -/
def PendingWrite (d : Nat) : Prop := d < checkDepth-2

/-- Use the selected committed write at statement positions. Only
nested expression positions need further history. -/
theorem visitSurvives {v : Check.V}
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (path : BodyExpr.ValuePath rs c d b e w n)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (other : PendingWrite d → BodyStmt.TypeWrite.Survives c z e.sp) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  unfold BodyExpr.ValuePath at path
  generalize actualEq : true = actual at path
  cases path with
  | root checked entry pos =>
    cases pos with
    | predicate body => exact rootSlot checked selected scan entry body (.result rfl run)
    | firstLet body => exact rootSlot checked selected scan entry body (.value rfl run)
    | returned body ordinary probe =>
      exact graphAction checked selected entry body (.returned ordinary probe run)
    | guard body => exact graphAction checked selected entry body (.guard run)
  | predicate site => exact site.survives selected (.result rfl run)
  | guardLet site => exact site.survives selected (.matching run)
  | returned site ordinary probe =>
    obtain ⟨_,_,checked⟩ := site.checked
    obtain ⟨history⟩ := BodyHistory.checkedHistory checked
    exact actionPath history selected site.path rfl (.returned ordinary probe run)
  | guard site =>
    obtain ⟨_,_,checked⟩ := site.checked
    obtain ⟨history⟩ := BodyHistory.checkedHistory checked
    exact actionPath history selected site.path rfl (.guard run)
  | arithLeft parent _ _ _ _ | logicLeft parent _ _ _ _ =>
    have depth := visitDepth parent
    have eq := eq_of_beq actualEq.symm
    exact other (by unfold PendingWrite; omega)
  | stored parent _ _ | item parent _ _ | component parent _ | indexed parent _
  | indexKey parent _ _ _ _ _ | endpoint parent _ _ | negated parent _
  | minus parent _ _ _ | operand parent _ _ _ _ | arithRight parent _ _ _ _
  | logicRight parent _ _ _ _ =>
    have depth := visitDepth parent
    exact other (by unfold PendingWrite; omega)

/-- A shallow actual visit with a non-Boolean expectation can
only be an ordinary return. Keep its probe, input and caller. -/
private theorem actionReturn
    (path : BodyExpr.ValuePath rs c d b e w n)
    (shallow : ¬ PendingWrite d) (expected : w ≠ none) (other : w ≠ some .bool) :
    w = some rs.state ∧ (∃ g model, Check.checkModel g model true = .ok st) ∧
      ∃ a j Γ, BodyStmt.StmtPath rs e true (d+1) a [] j Γ c ∧
        (Check.actionCallAt d e).run a = .ok (none,b) := by
  unfold PendingWrite at shallow
  unfold BodyExpr.ValuePath at path
  generalize actualEq : true = actual at path
  cases path with
  | root checked entry pos =>
    cases pos with
    | returned body _ probe =>
      obtain ⟨history⟩ := BodyHistory.checkedHistory checked
      have replay := BodyStmt.stateEntry history
        (BodyHistory.recordingStartOfStable (w := history) (BodyHistory.resolvedInputStability history)) entry
      exact ⟨rfl,⟨_,_,checked⟩,_,_,(fun _ => none),.root replay body,probe⟩
    | firstLet => exact False.elim (expected rfl)
    | predicate | guard => exact False.elim (other rfl)
  | returned site _ probe => exact ⟨rfl,site.checked,_,_,_,site.path,probe⟩
  | predicate | guard => exact False.elim (other rfl)
  | guardLet => exact False.elim (expected rfl)
  | arithLeft parent _ _ _ _ | logicLeft parent _ _ _ _ =>
    have depth := visitDepth parent
    have eq := eq_of_beq actualEq.symm
    omega
  | stored parent _ _ | item parent _ _ | component parent _ | indexed parent _
  | indexKey parent _ _ _ _ _ | endpoint parent _ _ | negated parent _
  | minus parent _ _ _ | operand parent _ _ _ _ | arithRight parent _ _ _ _
  | logicRight parent _ _ _ _ =>
    have depth := visitDepth parent
    omega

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

/-- The child proof only supplies a missing write for a nested or
inferred map. On a returned map the parent determines both writes
before the key selects the translation environment of its value. -/
theorem mapChildrenAtVisit {l : Nat} {pairs : List (SExpr × SExpr)} {sp : Span}
    {raw mid result Φ Γ τ}
    (here : ExprReached rs (d+1) b (.mk (.map pairs) sp) w raw mid result z (n+1) Φ Γ c τ)
    (children : MapChildren st d l n Φ Γ c b mid pairs w raw (PendingWrite (d+3) ∨ w = none)) :
    MapChildren st d l n Φ Γ c b mid pairs w raw := by
  intro a t σ ξ r kind kl vl loop i x y pre rest h s k m v u eq len prior left right last
  obtain ⟨lhs,rhs⟩ := children a t σ ξ r kind kl vl loop i x y pre rest h s k m v u
    eq len prior left right last
  have committed : ¬ (PendingWrite (d+3) ∨ w = none) →
      BodyStmt.TypeWrite.Survives c m x.sp ∧ BodyStmt.TypeWrite.Survives c u y.sp := by
    intro no
    have other : w ≠ some .bool := by
      intro same
      have accepts := here.accepts .bool same
      rw [kind] at accepts
      contradiction
    obtain ⟨rfl,checked,_,_,_,path,probe⟩ := actionReturn here.path
      (fun low => no (.inl low)) (fun none => no (.inr none)) other
    subst pairs
    exact returnedEntryWrite here.selected path checked probe here.toTrace prior
      left.checked right.checked last
  constructor
  · intro child
    exact completeArgument (lhs child) fun p => (committed p).1
  · intro acc key translated found child
    exact completeEntry (rhs acc key translated found child) fun p => (committed p).2

private theorem collectionWrite {raw mid v n Φ Γ τ}
    (here : ExprReached rs d b e w raw mid v z n Φ Γ c τ)
    (other : PendingWrite (d+2) → BodyStmt.TypeWrite.Survives c z e.sp) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  obtain ⟨_,_,_,run⟩ := here.continuation
  exact visitSurvives here.selected here.scan here.path run other

end Recording


/-- At the remaining expression cases, pass the induction hypothesis on
exactly as the shared induction supplies it. The collection cases take
scan and lookup evidence and the smaller operand obligations. -/
structure ValueInputs (rs : RequestRoots st) (c : Cx) : Prop extends BodyExpr.Observations rs c where
  meet : ∀ {i b e w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp ≠ none → Ready (n+1) Φ Γ c e τ
  row : ∀ {i b p args gs base s w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b (.mk (.struct p args gs base) s) w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit s = none → ¬ Pending c r.ty (.struct p args gs base) →
    ∃ k id name fs ts, n = k+1 ∧ τ = Front.tupTy ts ∧
      Families.Records.Layout c s id name fs ts ∧ BodyExpr.RowChildren Φ Γ c k fs ts gs base
  remaining : ∀ {i b e w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp = none → Pending c r.ty e.k →
    match e with
    | .mk (.quant .all whole (.mk ss tail pos)) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k, i = d+1 → n = k+1 →
          BooleanInputs rs j d k Φ Γ c b whole ss tail pos
    | .mk (.quant .exists_ whole (.mk ss tail pos)) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k, i = d+1 → n = k+1 →
          BooleanInputs rs j d k Φ Γ c b whole ss tail pos
    | .mk (.setOf value whole filter) sp =>
        (PendingWrite (i+3) → BodyStmt.TypeWrite.Survives c z sp) ∧
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k, i = d+1 → n = k+1 →
          ProjectionInputs rs j d k Φ Γ c b u whole value filter w
    | .mk (.quant .choose whole (.mk ss tail bsp)) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k x path pos dom binder, i = d+1 → n = k+1 →
          whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
          ChooseChildren j d k Φ Γ c b u x path pos dom binder ss tail bsp τ
    | .mk (.quant .sum whole (.mk ss tail bsp)) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k x path pos dom binder, i = d+1 → n = k+1 →
          whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
          SumChildren j d k Φ Γ c b u x path pos dom binder ss tail bsp
    | .mk (.mapOf key value whole) sp =>
        (PendingWrite (i+3) → BodyStmt.TypeWrite.Survives c z sp) ∧
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧
          MapProjectionInputs rs j i n Φ Γ c b u whole key value w
    | .mk (.set xs) sp =>
        (PendingWrite (i+3) → BodyStmt.TypeWrite.Survives c z sp) ∧
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧
          ∀ d, i = d+1 → xs ≠ [] → SetChildren st d j n Φ Γ c b u xs w r
    | .mk (.map pairs) sp =>
        (PendingWrite (i+3) → BodyStmt.TypeWrite.Survives c z sp) ∧
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧
          MapChildren st i j n Φ Γ c b u pairs w r (PendingWrite (i+3) ∨ w = none)
    | .mk (.binary .in_ a domain) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧
          ∀ d, i = d+1 → ProbeRun d b a domain u → ProbeChildren d j (n-1) Φ Γ c b u a domain
    | .mk (.method recv m args) _ =>
        if m.text = "contains" ∨ m.text = "contains_key" then
          ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d, i = d+1 →
            ContainsChildren st d j (n-1) Φ Γ c b u recv m args τ
        else Ready (n+1) Φ Γ c e τ
    | .mk (.call (.mk (.path ⟨[⟨"maps",_⟩],_⟩) _) args) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d, i = d+1 →
          MapsChildren st d j (n-1) Φ Γ c b u args
    | _ => Ready (n+1) Φ Γ c e τ

theorem ValueInputs.cases {c : Cx} (inputs : ValueInputs rs c) : BodyExpr.Cases rs c where
  toObservations := inputs.toObservations
  meet := inputs.meet
  row := inputs.row
  remaining := by
    intro i b e w r u v z n Φ Γ τ here go plain pending
    have children := inputs.remaining here go plain pending
    split at children
    · obtain ⟨j,scan,inputs⟩ := children
      exact scannedBoolean true here plain scan inputs
    · obtain ⟨j,scan,inputs⟩ := children
      exact scannedBoolean false here plain scan inputs
    · obtain ⟨keep,j,scan,inputs⟩ := children
      exact scannedSet here plain (collectionWrite here keep) scan inputs
    · obtain ⟨j,scan,inputs⟩ := children
      exact scannedChoose here plain scan inputs
    · obtain ⟨j,scan,inputs⟩ := children
      exact scannedSum here plain scan inputs
    · obtain ⟨keep,j,scan,inputs⟩ := children
      exact scannedMapProjection here plain (collectionWrite here keep) scan inputs
    · obtain ⟨keep,j,scan,items⟩ := children
      exact scannedSetLiteral here plain (collectionWrite here keep) scan items
    · obtain ⟨keep,j,scan,pairs⟩ := children
      exact scannedMapLiteral here plain (collectionWrite here keep) scan (mapChildrenAtVisit here pairs)
    · obtain ⟨j,scan,operands⟩ := children
      exact scannedMembership here plain scan operands
    · split at children
      · rename_i name
        obtain ⟨j,scan,operands⟩ := children
        exact scannedContains here plain name scan operands
      · exact children
    · obtain ⟨j,scan,operands⟩ := children
      exact scannedMaps here plain scan operands
    · exact children

open BodyStmt (StmtReached Draw Probe scanCx InlineChild Maps)
variable {S : Ty}

/-- For a statement draw the expression supplies its checked post-frame
and element layout. A maps call supplies its two operands and pick reads.
The invocation rule belongs to the action-call induction. -/
structure BindingInputs (rs : RequestRoots st) (S : Ty) : Prop where
  invoke : ∀ {d b p ann e s xs tail j Γ c w call z recv args},
    StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail (j+2) Γ c →
    ¬ Draw p e → Probe d b ann e w (some call) z →
    calledAction c e = some (call.key,recv,args) →
    Scanned 1000 (scanCx c) (j+2) (.action e) →
    ∃ σ, Front.lay st Front.layDepth call.state = some σ ∧ z.within = b.within ∧
      BodyEntry.Scope z Γ c ∧
      InlineChild .empty Γ c (j+1) (Alg.act .empty S) call.key recv args σ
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
  invoke := children.invoke
  draw := by
    intro d b ann s xs tail n Γ c w z v u t x one path pat pos fn arg sp here name read expr set
    obtain ⟨σ,lay,frame,term,draw⟩ := children.draw here name read expr set
    refine ⟨σ,lay,frame.owner.trans here.frame.owner.symm,frame.scope,term,?_⟩
    intro keys vals pair scan
    obtain ⟨i,raw,last,lhs,mid,rhs,kty,vty,checked⟩ := drawCheck pair expr
    obtain ⟨kt,vt,shape,kl,vl⟩ := checked.layouts set lay
    apply scannedDraw scan
    intro left right
    obtain ⟨key,val,first,second,picks⟩ := draw keys vals pair left right
      i raw last lhs mid rhs kty vty checked kt vt shape kl vl
    exact ⟨kt,vt,key,val,shape,first,second,picks⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
