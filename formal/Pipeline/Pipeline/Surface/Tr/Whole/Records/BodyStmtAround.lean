import Pipeline.Surface.Tr.Whole.Records.BodyStmtWindow
import Pipeline.Surface.Tr.Whole.Records.BodyStmtProducts

/-! F0019, #440. Combine the callable and lexical cuts for both the
specialized and ordinary destination lookup of a let initializer. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.RecordingFrame
open BodyHistory.Slots (Address Focus Good localMode home)
open BodyQuant (wantPolicy wantAddress)

variable {g : Graph} {model : String} {st b z u : St} {h : History g model st}
  {rs : BodyLimits.RequestRoots st} {e tail : SExpr} {act : Bool} {xs : List SStmt}
  {d i n : Nat} {w : Option Check.Ty} {x : V} {s : Span} {r : Address}
  {q : BodyHistory.Block} {v : Visit} {c : Cx} {Γ : TyEnv}

/-- Share the bounded recursive calls between the recording pass and
the selected block. The action tail runs immediately under the block. -/
structure Inputs (r : Address) : Prop where
  bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (Slots.quiet r j) e →
    Walks (wantPolicy r) (Slots.quiet r j) (Check.exprBodyAt d e (some .int))
  assign : ∀ j e ty, Good (Slots.quiet r j) e →
    Walks (wantPolicy r) (Slots.quiet r j) (Check.exprBodyAt (checkDepth-2) e (some ty))
  body : ∀ j key d, d+2 ≤ checkDepth → ∀ e w,
    let k : Focus := ⟨r,localMode j key⟩
    Good k e → Walks (wantPolicy r) k (Check.exprBodyAt d e w)
  step : ∀ j key e ret, let k : Focus := ⟨r,localMode j key⟩
    Good k e → Walks (wantPolicy r) k (Check.stepAt (checkDepth-1) e ret)
  temporal : ∀ j e state, Good (Slots.quiet r j) e →
    Walks (wantPolicy r) (Slots.quiet r j) (Check.temporal e state 0 false none)
  fairness : ∀ d, d = checkDepth-1 ∨ d = checkDepth → ∀ j e state, Good (Slots.quiet r j) e →
    Walks (wantPolicy r) (Slots.quiet r j) (Check.fairnessInAt d e state 0)

theorem Inputs.calls (input : Inputs r) (job key) : LocalRules ⟨r,localMode job key⟩ :=
  ⟨input.bound,input.body job key,input.step job key⟩

/-- Only the expression body is recursive here. The successful run
pays for both the intrinsic stamp and the expected-value check. -/
theorem Inputs.expr (input : Inputs r) (j key d) (le : d ≤ checkDepth) (e w) :
    let k : Focus := ⟨r,localMode j key⟩
    Good k e → Walks (wantPolicy r) k (Check.exprAt d e w) := by
  exact (input.calls j key).expr d le e w

theorem Inputs.schedule (input : Inputs r) : Rules (wantPolicy r) r :=
  .ofChecks (BodyQuant.wantPassive r) (BodyQuant.wantValues r) input.bound input.assign
    input.expr input.temporal input.fairness

/-- Run the interior only up to the initializer's own stamp. -/
def BodyInterval (r : Address) (d : Nat) (z : St) (e : SExpr) (w : Option Check.Ty) : Prop :=
  FramedBody e → ∀ {i v m}, d = i+2 →
    (Check.exprBodyAt i e w).run z = .ok (v,m) → Interval r z m

theorem Window.intervals (ph : Phases h) (selected : BodyLimits.roots st = .ok rs)
    (visit : At h i q) (pos : h.visits[i]? = some v) (hit : blockAt v = some q)
    (root : q.sig.action = true ∨ q.sig.result = .bool)
    (body : q.item.body = .mk xs tail s) (enter : Check.enter.run q.start = .ok ((),b))
    (le : d ≤ checkDepth-1) (site : Window q.sig.action (checkDepth-1) b xs tail e z u)
    (run : (Check.exprAt d e w).run z = .ok (x,u))
    (addr : r = ⟨home v.job,r.owner,e.sp,none,none⟩)
    (owner : r.owner = none ∨ r.owner = some q.key) (input : Inputs r) :
    Interval r h.source z ∧ Interval r u st ∧ BodyInterval r d z e w := by
  have mem := List.mem_of_getElem? pos
  have plain := plainAt visit
  have occurrence := slotInBlock h visit root body enter (site.slot q.sig.result)
  obtain ⟨cost,localRun⟩ := Slots.fromSlot plain root occurrence
  have unit : r.unit = home v.job := congrArg Address.unit addr
  have span : r.span = e.sp := congrArg Address.span addr
  have charge : Slots.Cost r.span (Slots.bodySites q.item) 1 := span.symm ▸ cost
  obtain ⟨start,pre,finish,call,post⟩ := boundary ph selected mem hit charge
    (by rw [span]; exact addr) owner input.schedule
  obtain ⟨a,_,trace,leave⟩ := Slots.ordinarySuffixRun plain (Slots.ordinaryRoot root) body enter call
  have row := Slots.lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  have room := Slots.sourceRoom (BodyLimits.roots_spanInjective selected) row.unit row.source e.sp
  rw [← (row.block _ hit).2.1,Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,
    Slots.blockSites] at room
  let k : Focus := ⟨r,localMode v.job q.key⟩
  have rules := input.calls v.job q.key
  obtain ⟨prior,later,src⟩ := site.sides (n := checkDepth-1) rules rfl span room trace
  obtain ⟨inside,first⟩ := Walks.enter input.schedule.passive enter start
  obtain ⟨ready,before⟩ := prior inside
  have resume : Active k u := by
    by_cases live : k.live
    · have active := resumeAt ph selected visit pos hit cost localRun
      have own : (localMode v.job q.key).owner = r.owner := live.2
      unfold Slots.focus at active
      rw [Slots.modeUnit,own,← addr] at active
      exact active
    exact (rules.expr d (Nat.le_trans le (by decide)) e w (.inr fun on => (live on).elim) run ready).1
  obtain ⟨endScope,after⟩ := later resume
  obtain ⟨done,last⟩ := Walks.leave input.schedule.passive leave endScope
  refine ⟨.seq pre (.seq first before),.seq after (.seq last (post done)),?_⟩
  intro shape i v m depth bodyRun
  have small : i ≤ checkDepth := Nat.le_trans (by omega : i ≤ checkDepth-1) (by decide)
  exact (shape.walk rules src small bodyRun ready).2

theorem alongPath (witness : History g model st) (selected : BodyLimits.roots st = .ok rs)
    {depth : Nat} (path : StmtPath rs tail act depth b xs n Γ c)
    (le : d ≤ depth) (site : Window act depth b xs tail e z u)
    (run : (Check.exprAt d e w).run z = .ok (x,u))
    (addr : r = ⟨c.unit,r.owner,e.sp,none,none⟩)
    (owner : r.owner = none ∨ r.owner = some c.key) (input : Inputs r) :
    Interval r witness.source z ∧ Interval r u c.st ∧ BodyInterval r d z e w := by
  induction path with
  | suffix _ head move ih =>
    have same := moveCaller move
    have key := congrArg Cx.key same
    have unit := congrArg Cx.unit same
    have state := congrArg Cx.st same
    simp only [caller] at key unit state
    rw [state]
    rw [unit] at addr
    rw [key] at owner
    exact ih le (site.before head) addr owner
  | root entry body =>
    obtain ⟨_,q,visit,item,action,root,enter,state,unit,key⟩ :=
      RhsSlots.selectedEntry witness selected entry
    obtain ⟨job,pos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
    have loc := ((Log.visitLog (witness.completed job (List.mem_of_getElem? pos))).block _ hit).1
    obtain ⟨ph⟩ := phases witness
    rw [← item] at body
    rw [unit,loc] at addr
    rw [key] at owner
    rw [state]
    exact Window.intervals ph selected visit pos hit root body enter le (by rw [action]; exact site)
      run addr owner input

/-- Successful non-leaf initializers still needing an interior interval. -/
inductive Unframed : ExprKind → Prop where
  | path {p} : Unframed (.path p)
  | generic {p ts name} : Unframed (.genericPath p ts (some name))
  | struct {p ts fs base} : Unframed (.struct p ts fs base)
  | call {fn args} : Unframed (.call fn args)
  | method {recv name args} : Unframed (.method recv name args)
  | match_ {subj arms} : Unframed (.match_ subj arms)

theorem unframed (run : (Check.exprAt d e w).run z = .ok (x,u))
    (nonleaf : ¬ RhsLeaf e) (other : ¬ FramedBody e) : Unframed e.k := by
  obtain ⟨value,member⟩ := checkedRhsForm run
  obtain ⟨kind,sp⟩ := e
  cases kind with
  | bool _ => exact (nonleaf (.inl ⟨_,.boolean⟩)).elim
  | int _ => exact (nonleaf (.inl ⟨_,.integer⟩)).elim
  | selfValue => exact (nonleaf (.inl ⟨_,.receiver⟩)).elim
  | floatLit _ => exact (nonleaf (.inl ⟨_,.floating⟩)).elim
  | charLit _ => exact (nonleaf (.inl ⟨_,.char⟩)).elim
  | strLit _ => exact (nonleaf (.inl ⟨_,.string⟩)).elim
  | bitVec _ => exact (nonleaf (.inr ⟨_,rfl⟩)).elim
  | guardedMatch => exact (nonleaf (.inl ⟨_,.guarded⟩)).elim
  | try_ => exact (nonleaf (.inl ⟨_,.result⟩)).elim
  | hole | any | within | closure | lambda | random => exact (value (by constructor)).elim
  | if_ _ _ alt =>
    cases alt with
    | none => exact (value .if_).elim
    | some => exact (other .conditional).elim
  | genericPath _ _ name =>
    cases name with
    | none => exact (member ⟨_,_,rfl⟩).elim
    | some => exact .generic
  | tuple xs => exact (other (.collection (.values .tuple xs))).elim
  | set xs => exact (other (.collection (.values .set xs))).elim
  | seq xs => exact (other (.collection (.values .seq xs))).elim
  | map rows => exact (other (.collection (.pairs rows))).elim
  | quant | block | setOf | seqOf | mapOf => exact (other (.scope (by constructor))).elim
  | unary | range | field | component | index =>
    exact (other (.operands (by constructor <;> trivial))).elim
  | binary => exact (other .binary).elim
  | path | struct | call | method | match_ => constructor

/-- An interior outside the framed cases remains a separate expression obligation.
The caller supplies shared checker rules, never a prefix or suffix. -/
def Pending (c : Cx) (d : Nat) (z : St) (e : SExpr)
    (w : Option Check.Ty) (x : V) (u : St) : Prop :=
  ∀ owner, owner = some c.key ∨ owner = none →
    let r := wantAddress c e.sp owner
    Inputs r ∧
    (Unframed e.k →
      ∀ {i v m}, d = i+2 → BodyExpr.Trace i z e w v m x u → Interval r z m)

theorem Pending.outside {p : _root_.Surface.Pattern} {ann : Ann}
    (pending : Pending c d z e w x u) (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (start : BeforeRhs (p := p) act d b ann e w z)
    (run : (Check.exprAt d e w).run z = .ok (x,u)) : Outside c d z e w x u := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨witness⟩ := checkedHistory hc
  have site : Window act (if act then d+1 else d) b (.let_ p ann e s :: xs) tail e z u := by
    refine .binding ?_ start run
    intro path fn name arg eq
    cases act
    · exact .inr rfl
    exact .inl (here.notChoice selected start.1 _ _ _ _ eq)
  refine ⟨witness.source,?_,?_,?_⟩
  · rw [recordingStartOfStable (w := witness) (resolvedInputStability witness)]; rfl
  · rw [recordingStartOfStable (w := witness) (resolvedInputStability witness)]; rfl
  intro owner own
  obtain ⟨input,inner⟩ := pending owner own
  have pair := alongPath (r := wantAddress c e.sp owner) witness selected here.path (by split <;> omega) site
    run rfl own.symm input
  refine ⟨pair.1,pair.2.1,?_⟩
  intro leaf _ _ i v m depth trace
  by_cases shape : FramedBody e
  · exact pair.2.2 shape depth trace.body
  exact inner (unframed run leaf shape) depth trace

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
