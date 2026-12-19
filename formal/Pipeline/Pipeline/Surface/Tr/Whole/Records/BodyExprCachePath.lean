import Pipeline.Surface.Tr.Whole.Records.BodyExprCache
import Pipeline.Surface.Tr.Whole.Records.BodyExprScope
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRhsSlots

/-! F0019, #440. Transport a cached constant type from the declaration
passes to the checker input of an expression in a committed block. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.ConstantCache
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open Lexical (Keeps)

variable {key : String} {ty : Check.Ty} {st b a u z : St}
  {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String} {h : History g model st}
  {c : Cx} {d n : Nat} {w : Option Check.Ty} {x : SExpr}

/-- A predicate binding may check an annotation and a destructuring
pattern. Action statements instead use the full step checker. -/
theorem binding (i : Nat) (stmt : SStmt) :
    Keeps (Has key ty) (BodyStmt.binding i stmt) := by
  have ih := step key ty i
  cases stmt <;> unfold BodyStmt.binding <;> constant_cache_effect

theorem statements {tail act xs Γ}
    (p : Phases h) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail act d b xs n Γ c) (cached : Has key ty p.declared) :
    Has key ty b := by
  induction path with
  | root entry _ =>
    obtain ⟨_,_,pos,_,_,_,enter,_⟩ := BodyStmt.RhsSlots.selectedEntry h selected entry
    obtain ⟨_,atPos,hit⟩ := Option.bind_eq_some_iff.mp pos.position
    exact Safe.enter (atBlock p (List.mem_of_getElem? atPos) hit cached) enter
  | suffix _ head _ ih =>
    cases act with
    | false => exact binding _ _ ih head
    | true => exact (step key ty _).stepStmtAt _ ih head

/-- An ordinary return starts after the failed action-call probe.
Guards and predicate tails start at the statement suffix itself. -/
theorem boundary (p : Phases h) (selected : BodyLimits.roots st = .ok rs)
    (root : Boundary rs c d b x w) (cached : Has key ty p.declared) :
    Has key ty b := by
  cases root with
  | predicate path | binding path | matching path => exact statements p selected path cached
  | action site =>
    cases site with
    | guard path => exact statements p selected path cached
    | returned path _ probe =>
      exact (step key ty d).actionCallAt x (statements p selected path cached) probe

variable {hint : Option Check.Ty} {y : V} {target : Check.Ty}

theorem expression (run : (Check.exprAt d x w).run b = .ok (y,a)) (hit : Has key ty b) :
    Has key ty a := (step key ty d).exprAt x w hit run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.ConstantCache

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.VisitPrefix
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open Lexical (Keeps)

variable {st b a u z : St}
  {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String} {h : History g model st}
  {c : Cx} {d n : Nat} {w : Option Check.Ty} {x : SExpr}

/-- A visit can start after probes, earlier operands or a pattern.
Only complete checks before the selected child must preserve P. -/
structure Step (P : St → Prop) : Prop where
  enter : Keeps P Check.enter
  leave : Keeps P Check.leave
  scopedPath : ∀ a, Keeps P (Check.scopedPath a)
  defOf : ∀ a, Keeps P (Check.defOf a)
  expectTy : ∀ a b c, Keeps P (Check.expectTy a b c)
  derivedField : ∀ a b, Keeps P (Check.derivedField a b)
  tyAt : ∀ n a, Keeps P (Check.tyAt n a)
  exprAt : ∀ n a b, Keeps P (Check.exprAt n a b)
  exprInnerAt : ∀ n a b, Keeps P (Check.exprInnerAt n a b)
  blockAt : ∀ n a b, Keeps P (Check.blockAt n a b)
  patternAt : ∀ n a b c, Keeps P (Check.patternAt n a b c)
  instGenericAt : ∀ n a b c, Keeps P (Check.instGenericAt n a b c)
  resolveCtorAt : ∀ n a b, Keeps P (Check.resolveCtorAt n a b)
  pathExprAt : ∀ n a b, Keeps P (Check.pathExprAt n a b)
  binaryValuesAt : ∀ n a b c d, Keeps P (Check.binaryValuesAt n a b c d)
  pairAt : ∀ n a b, Keeps P (Check.pairAt n a b)
  pairRhsAt : ∀ n a b, Keeps P (Check.pairRhsAt n a b)
  letPatternAt : ∀ n a b c, Keeps P (Check.letPatternAt n a b c)

open Lean Elab Tactic in
elab "visit_prefix_effect" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof ((``Step).getPrefix ++ `Safe) (fun goal => goal.assumption) g
  replaceMainGoal []

namespace Step
variable {P : St → Prop} (rules : Step P)
  {hint : Option Check.Ty} {y : V} {target : Check.Ty}
include rules

theorem expression (run : (Check.exprAt d x w).run b = .ok (y,a)) (hit : P b) :
    P a := rules.exprAt _ _ _ hit run

theorem binding (i : Nat) (stmt : SStmt) : Keeps P (BodyStmt.binding i stmt) := by
  cases stmt <;> unfold BodyStmt.binding <;> visit_prefix_effect

theorem pair {l r left} (pos : PairPosition d b l r left a x hint)
    (hit : P b) : P a := by
  cases pos with
  | lhs | rhs => exact hit
  | sibling _ run | inferred _ run => exact rules.expression run hit

/-- The bit-vector path runs just the inner probe. In the reverse
order the probe sees the state after checking the whole container. -/
theorem member {l r j} (order : MemberOrder d b l r j a w u hint)
    (hit : P b) : P a ∧ P u := by
  cases order with
  | bits _ lhs _ _ => exact ⟨hit,rules.exprInnerAt d _ _ hit lhs⟩
  | ints _ lhs _ | context _ _ lhs _ => exact ⟨hit,rules.expression lhs hit⟩
  | container _ _ rhs _ _ => exact ⟨rules.expression rhs hit,hit⟩

theorem endpoint {lo hi : SExpr}
    (pos : (x = lo ∧ u = b) ∨ (x = hi ∧ ∃ v, (Check.exprAt d lo (some .int)).run b = .ok (v,u)))
    (hit : P b) : P u := by
  rcases pos with ⟨_,rfl⟩ | ⟨_,_,run⟩
  · exact hit
  exact rules.expression run hit

theorem boolean {op j} (path : Spine op d j b x a)
    (hit : P b) : P a := by
  induction path with
  | leaf _ run => exact rules.expression run hit
  | branch _ _ run ih => exact rules.expression run (ih hit)

theorem arithmetic {op j} (path : ArithSpine op d target j b x y a)
    (hit : P b) : P a := by
  induction path with
  | leaf _ run _ => exact rules.expression run hit
  | branch _ run _ _ ih => exact rules.expression run (ih hit)

/-- Typed prefixes include the binary join after each pair. The
remaining operands start from the state after that join. -/
theorem typed {op} (path : TypedOp.Spine op d w b x y a)
    (hit : P b) : P a := by
  have first : ∀ l r, Keeps P (TypedOp.first op d w l r) := by
    intros; unfold TypedOp.first; visit_prefix_effect
  have next : ∀ v r, Keeps P (TypedOp.next op d w v r) := by
    intros; unfold TypedOp.next; visit_prefix_effect
  induction path with
  | start _ run join =>
    exact rules.binaryValuesAt d _ _ _ _ (first _ _ hit run) join
  | extend _ run join ih =>
    exact rules.binaryValuesAt d _ _ _ _ (next _ _ ih run) join

theorem sibling {op l r j} (pos : TypedOp.Sibling op w b l r d j y a)
    (hit : P b) : P a := by
  cases pos with
  | head _ _ _ lhs => exact rules.expression lhs hit
  | later _ prev => exact rules.typed prev hit

theorem matchPrefix {arms input pre}
    (path : Prefix d arms input b pre w a hint) (hit : P b) : P a := by
  induction path with
  | nil => exact hit
  | cons enter pattern body leave _ ih =>
    have afterPattern := rules.patternAt d _ _ none (rules.enter hit enter) pattern
    exact ih (rules.leave (rules.expression body afterPattern) leave)

theorem arm {arms pat e m}
    (row : RowAt d arms y.ty target a w pat e u m hint)
    (child : (Check.exprAt d x none).run b = .ok (y,a)) (hit : P b) : P m := by
  obtain ⟨_,_,_,_,_,_,pre,_,enter⟩ := row.start
  obtain ⟨_,patRun⟩ := row.pattern
  have before := rules.matchPrefix pre (rules.expression child hit)
  exact rules.patternAt d _ _ none (rules.enter before enter) patRun

/-- A nested let RHS sees its annotation's effects, whereas the tail
and later statements see the entire preceding binding. -/
theorem nameVisit {tail ss cx m} (pos : NameVisit d tail w c b ss n cx a x hint m)
    (hit : P b) : P a := by
  induction pos with
  | tailValue => exact hit
  | rhs _ read => exact Lexical.optMap (rules.tyAt d) hit read
  | later head _ _ ih => exact ih (rules.binding _ _ hit head)

theorem filterRun {filter} (path : FilterRun d b filter a)
    (hit : P b) : P a := by
  cases path with
  | absent => exact hit
  | present run => exact rules.expression run hit

/-- The seed may be a later branch or the terminal else. -/
theorem ifPrefix {test yes other} (start : IfPrefix d b w test yes other a hint)
    (hit : P b) : P a := by
  obtain ⟨_,_,_,_,seed⟩ := start
  cases seed with
  | direct => exact hit
  | @search pick _ _ _ _ _ first =>
    cases pick with
    | some i =>
      obtain ⟨_,_,block,rfl⟩ := first
      exact rules.blockAt d _ _ hit block
    | none =>
      obtain ⟨flag,_,fallback⟩ := first
      cases flag with
      | true => obtain ⟨rfl,rfl⟩ := fallback; exact hit
      | false =>
        obtain ⟨_,run,rfl⟩ := fallback
        exact rules.expression run hit

theorem ifFirst {test yes other} (first : IfFirst d b w test yes other u hint y)
    (hit : P b) : P u := by
  obtain ⟨_,_,_,start,guard,_⟩ := first
  exact rules.expression guard (rules.ifPrefix start hit)

theorem terminal {test yes other t v}
    (pos : ElsePosition d b w yes other u hint y a t v)
    (first : IfFirst d b w test yes other u hint y) (hit : P b) : P a := by
  cases pos with
  | early => exact hit
  | later _ block _ => exact rules.blockAt d _ _ (rules.ifFirst first hit) block

theorem element {xs ws m} (pos : Element d b xs ws n a x hint m)
    (hit : P b) : P a := by
  induction pos with
  | here => exact hit
  | later run _ ih => exact ih (rules.expression run hit)

theorem listSteps {xs pre is j} (pos : StepPosition d xs pre b is w j a hint)
    (hit : P b) : P a := by
  induction pos with
  | here => exact hit
  | next _ run _ ih => exact ih (rules.expression run hit)
  | skip _ _ ih => exact ih hit

theorem listPosition {xs j} (pos : ListPosition d xs b w j a hint)
    (hit : P b) : P a := by
  cases pos with
  | first => exact hit
  | direct _ path => exact rules.listSteps path hit
  | later _ run path => exact rules.listSteps path (rules.expression run hit)

theorem mapPosition {xs kw vw j} (pos : RowPosition d b xs kw vw j a x hint)
    (hit : P b) : P a := by
  induction pos with
  | key => exact hit
  | value run => exact rules.expression run hit
  | later k v _ ih => exact ih (rules.expression v (rules.expression k hit))

theorem initializers {fs gs} (path : Initializers d fs b gs a)
    (hit : P b) : P a := by
  induction path with
  | nil => exact hit
  | cons _ run _ ih => exact ih (rules.expression run hit)

/-- Initializers start after type specialization. A spread also
sees the writes of the initializer loop, including shorthand fields. -/
theorem recordInputs {i p args gs sp fs first}
    (run : (recordStart i p args gs w sp).run b = .ok (some (fs,first),a))
    (hit : P b) : P first ∧ P a := by
  have finish : Keeps P (recordStart i p args gs w sp) := by
    unfold recordStart
    visit_prefix_effect
  refine ⟨?_,finish hit run⟩
  unfold recordStart at run
  extract_lets selfName stop named cont at run
  let keeps (u : St) (m : Check.M (Option (List Check.Field × St))) :=
    P u → m.run u = .ok (some (fs,first),a) → P first
  have got : ∀ arg u, keeps u (named arg) := by
    intro arg u state check
    unfold named stop at check
    split at check
    · obtain ⟨_,_,read,rest⟩ := bindRun check
      cases read
      split at rest
      · obtain ⟨_,_,get,loop⟩ := bindRun rest
        cases get
        obtain ⟨_,_,_,ret⟩ := bindRun loop
        cases ret
        exact state
      · cases rest
    · cases check
  have bind : ∀ {α} {m : Check.M α} {u}
      {f : α → Check.M (Option (List Check.Field × St))},
      Keeps P m → (∀ t z, keeps z (f t)) → keeps u (m >>= f) := by
    intro α m u f safe next held check
    obtain ⟨t,z,pre,tail⟩ := bindRun check
    exact next t z (safe held pre) tail
  have more : ∀ arg u, keeps u (cont arg) := by
    intro arg u
    unfold cont
    repeat' first
      | exact got _ _
      | (apply bind; · visit_prefix_effect
         intro t m)
      | (split <;> (try simp only))
  suffices ∀ m, keeps b m → m.run b = .ok (some (fs,first),a) → P first by
    refine this _ ?_ run
    cases selfName with
    | none => exact bind (by visit_prefix_effect) more
    | some name =>
      apply bind
      · visit_prefix_effect
      intro t m
      cases t.body.owner with
      | none => exact bind (by visit_prefix_effect) more
      | some src => cases src <;> exact bind (by visit_prefix_effect) more
  exact fun _ safe => safe hit

/-- Earlier shorthand and generic instance checks precede the selected field. -/
theorem written {p args gs base sp name f}
    (pos : BodyRecords.WrittenField d b p args gs base sp w a name x f)
    (hit : P b) : P a := by
  obtain @⟨_,_,first,_,_,_,_,_,_,_,_,_,route,eq,pre,_,checked,_⟩ := pos
  have start : ∀ {u}, BodyRecords.RowStart d p args b u → P u := by
    rintro _ (rfl | ⟨_,_,_,_,_,_,inst⟩)
    · exact hit
    exact rules.instGenericAt d _ _ _ hit inst
  have initial : P first := by
    cases route with
    | record beginRow => exact start beginRow
    | named beginRow ctor => exact rules.resolveCtorAt d _ _ (start beginRow) ctor
  clear eq checked route
  induction pre with
  | nil => exact initial
  | cons _ one _ ih =>
    apply ih
    cases one with
    | explicit run => exact rules.expression run initial
    | shorthand path _ => exact rules.pathExprAt d _ _ initial path

theorem slot {sp i kind m} (pos : Slot c sp i b kind w n d a x hint m)
    (hit : P b) : P a := by
  cases pos with
  | written field => exact rules.written field hit
  | initializer _ start _ pre _ _ _ => exact rules.initializers pre (rules.recordInputs start hit).1
  | spread _ start _ => exact (rules.recordInputs start hit).2
  | fallback first _ pos => exact rules.terminal pos first hit
  | entry pos => exact rules.mapPosition pos hit
  | seq pos | set pos _ => exact rules.listPosition pos hit
  | member order _ pos => exact rules.listPosition pos (rules.member order hit).2

end Step

/-- Even an unrecorded chain prefix may lead to an actual operand.
Induct on the visit, including those prefixes, without assuming that
an intermediate span has its own type recording. -/
theorem through {actual} {P : String → St → Prop} (rules : ∀ k, Step (P k))
    (start : ∀ {c i a e t}, Boundary rs c i a e t → P c.key a)
    (path : VisitPath rs c actual d b x w n) : P c.key b := by
  induction path with
  | root ok entry pos => exact start (pos.boundary ok entry)
  | predicate site => exact start (.predicate site.path)
  | guardLet site => exact start (.matching site.path)
  | guard site => exact start (.action (.guard site.path))
  | returned site ordinary miss => exact start (.action (.returned site.path ordinary miss))
  | seqFilter _ _ enter ih => exact (rules _).enter ih enter
  | seqValue _ _ enter guard _ _ _ ih => exact (rules _).filterRun guard ((rules _).enter ih enter)
  | ifGuard _ _ first _ ih => exact (rules _).ifPrefix first ih
  | ifElseTail _ _ _ first pos ih => exact (rules _).terminal pos first ih
  | ifThen _ _ _ first enter pos ih => rw [pos.caller.2]; exact (rules _).nameVisit pos ((rules _).enter ((rules _).ifFirst first ih) enter)
  | blockChild _ _ enter pos ih => rw [pos.caller.2]; exact (rules _).nameVisit pos ((rules _).enter ih enter)
  | item _ _ pos ih => exact (rules _).element pos ih
  | argument _ _ pos _ _ _ ih => exact (rules _).slot pos ih
  | indexKey _ _ run _ _ _ ih => exact (rules _).expression run ih
  | endpoint _ _ child ih => exact (rules _).endpoint child ih
  | operand _ _ _ _ pos ih | compared _ _ _ _ pos ih
  | subset _ _ _ pos _ _ ih | typedOrder _ _ _ _ _ _ pos ih => exact (rules _).pair pos ih
  | probe _ _ order ih => exact ((rules _).member order ih).1
  | container _ _ order _ _ ih => exact ((rules _).member order ih).2
  | memberBound _ _ order pos ih => exact (rules _).endpoint pos ((rules _).member order ih).2
  | typedRight _ _ _ _ prev ih =>
    rcases prev with ⟨_,run⟩ | tree
    · exact (rules _).expression run ih
    exact (rules _).typed tree ih
  | typedSibling _ _ _ prev ih => exact (rules _).sibling prev ih
  | arithRight _ _ _ _ tree ih => exact (rules _).arithmetic tree ih
  | logicRight _ _ _ _ tree ih => exact (rules _).boolean tree ih
  | arm _ _ child _ _ _ row scope _ _ _ _ ih => rw [scope.caller.2]; exact (rules _).arm row child ih
  | heldField _ _ _ _ _ ih | guarded _ _ _ _ _ _ ih
  | typedPrefix _ _ _ _ ih | typedLeft _ _ _ _ _ ih | logicLeft _ _ _ _ _ ih
  | stored _ _ _ ih | component _ _ ih | scrutinee _ _ ih | indexed _ _ ih
  | negated _ _ ih | minus _ _ _ _ ih | arithLeft _ _ _ _ _ ih
  | getterReceiver _ _ _ _ ih => exact ih

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.VisitPrefix

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.ConstantCache
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open Lexical (Keeps)

variable {key : String} {ty : Check.Ty} {st b a u z : St}
  {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String} {h : History g model st}
  {c : Cx} {d n : Nat} {w : Option Check.Ty} {x : SExpr}

theorem prefixRules (key : String) (ty : Check.Ty) : VisitPrefix.Step (Has key ty) where
  enter := Safe.enter
  leave := Safe.leave
  scopedPath := Safe.scopedPath
  defOf := Safe.defOf
  expectTy := Safe.expectTy
  derivedField := Safe.derivedField
  tyAt := fun n => (step key ty n).tyAt
  exprAt := fun n => (step key ty n).exprAt
  exprInnerAt := fun n => (step key ty n).exprInnerAt
  blockAt := fun n => (step key ty n).blockAt
  patternAt := fun n => (step key ty n).patternAt
  instGenericAt := fun n => (step key ty n).instGenericAt
  resolveCtorAt := fun n => (step key ty n).resolveCtorAt
  pathExprAt := fun n => (step key ty n).pathExprAt
  binaryValuesAt := fun n => (step key ty n).binaryValuesAt
  pairAt := fun n => (step key ty n).pairAt
  pairRhsAt := fun n => (step key ty n).pairRhsAt
  letPatternAt := fun n => (step key ty n).letPatternAt

theorem atPath {actual} (p : Phases h) (selected : BodyLimits.roots st = .ok rs)
    (path : VisitPath rs c actual d b x w n) (cached : Has key ty p.declared) :
    Has key ty b := by
  have start : ∀ {c i a e t}, Boundary rs c i a e t → Has key ty a :=
    fun root => boundary p selected root cached
  exact VisitPrefix.through (P := fun _ => Has key ty) (fun _ => prefixRules key ty) start path

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.ConstantCache

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

/-- The entry determines the type substitution and receiver for a
nested annotation. Name resolution uses the locked declaration indexes. -/
def CallableScope (st : St) (key : String) (b : St) : Prop :=
  ∃ entry, BodyEntry.entryAt st key = .ok entry ∧
    b.tySubst = entry.tySubst ∧ b.selfTy? = entry.selfTy? ∧
    BodyStmt.Log.indexes true st = BodyStmt.Log.indexes true b

namespace CallableScope
variable {st b : St} {key : String}

theorem advance {α} {f : Check.M α} (safe : BodyStmt.Log.Safe f) :
    Lexical.Keeps (CallableScope st key) f := by
  rintro s ⟨entry,start,sub,self,tables⟩ _ _ run
  have log := safe.run run
  exact ⟨entry,start,log.subst.trans sub,log.self.trans self,tables.trans log.tables.symm⟩

theorem steps (st : St) (key : String) : VisitPrefix.Step (CallableScope st key) where
  enter := advance (BodyStmt.Log.Safe.enter)
  leave := advance (BodyStmt.Log.Safe.leave)
  scopedPath := fun a => advance (BodyStmt.Log.Safe.scopedPath a)
  defOf := fun a => advance (BodyStmt.Log.Safe.defOf a)
  expectTy := fun a b c => advance (BodyStmt.Log.Safe.expectTy a b c)
  derivedField := fun a b => advance (BodyStmt.Log.Safe.derivedField a b)
  tyAt := fun n a => advance ((BodyStmt.Log.step n).tyAt a)
  exprAt := fun n a b => advance ((BodyStmt.Log.step n).exprAt a b)
  exprInnerAt := fun n a b => advance ((BodyStmt.Log.step n).exprInnerAt a b)
  blockAt := fun n a b => advance ((BodyStmt.Log.step n).blockAt a b)
  patternAt := fun n a b c => advance ((BodyStmt.Log.step n).patternAt a b c)
  instGenericAt := fun n a b c => advance ((BodyStmt.Log.step n).instGenericAt a b c)
  resolveCtorAt := fun n a b => advance ((BodyStmt.Log.step n).resolveCtorAt a b)
  pathExprAt := fun n a b => advance ((BodyStmt.Log.step n).pathExprAt a b)
  binaryValuesAt := fun n a b c d => advance ((BodyStmt.Log.step n).binaryValuesAt a b c d)
  pairAt := fun n a b => advance ((BodyStmt.Log.step n).pairAt a b)
  pairRhsAt := fun n a b => advance ((BodyStmt.Log.step n).pairRhsAt a b)
  letPatternAt := fun n a b c => advance ((BodyStmt.Log.step n).letPatternAt a b c)

end CallableScope
variable {st b : St} {rs : BodyLimits.RequestRoots st} {c : Cx} {d n : Nat}
  {x : SExpr} {w : Option Check.Ty}

/-- A committed statement path supplies the initial type context.
The caller's state stays fixed across statement moves. -/
theorem CallableScope.statement {g model tail step xs Γ}
    (h : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) :
    CallableScope st c.key b := by
  have state : c.st = st := by
    induction path with
    | root entry _ => exact (requestedCaller entry.requested).1
    | suffix _ _ move ih => exact (congrArg Cx.st (BodyStmt.moveCaller move)).trans ih
  obtain ⟨entry,atEntry,sub,self⟩ := path.typeScope
  rw [state] at atEntry
  exact ⟨entry,atEntry,sub,self,(path.indexes h selected).1⟩

/-- Ordinary returns are checked after a negative action probe.
The induction follows all subsequent expression visits at the same key. -/
theorem VisitPath.callableScope {actual}
    (path : VisitPath rs c actual d b x w n) (selected : BodyLimits.roots st = .ok rs) :
    CallableScope st c.key b := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨h⟩ := checkedHistory checked
  refine VisitPrefix.through (CallableScope.steps st) ?_ path
  intro cx i a e t root
  cases root with
  | predicate pos | binding pos | matching pos => exact CallableScope.statement h selected pos
  | action site =>
    cases site with
    | guard pos => exact CallableScope.statement h selected pos
    | returned pos _ miss =>
      exact CallableScope.advance ((BodyStmt.Log.step _).actionCallAt _)
        (CallableScope.statement h selected pos) miss

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
