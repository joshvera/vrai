import Pipeline.Surface.Tr.Whole.Records.BodyExprCache
import Pipeline.Surface.Tr.Whole.Records.BodyExprReach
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

theorem pair {l r left} (pos : PairPosition d b l r left a x hint)
    (hit : Has key ty b) : Has key ty a := by
  cases pos with
  | lhs | rhs => exact hit
  | sibling _ run | inferred _ run => exact expression run hit

/-- The bit-vector path runs just the inner probe. In the reverse
order the probe sees the cache after checking the whole container. -/
theorem member {l r j} (order : MemberOrder d b l r j a w u hint)
    (hit : Has key ty b) : Has key ty a ∧ Has key ty u := by
  cases order with
  | bits _ lhs _ _ => exact ⟨hit,(step key ty d).exprInnerAt _ _ hit lhs⟩
  | ints _ lhs _ | context _ _ lhs _ => exact ⟨hit,expression lhs hit⟩
  | container _ _ rhs _ _ => exact ⟨expression rhs hit,hit⟩

theorem endpoint {lo hi : SExpr}
    (pos : (x = lo ∧ u = b) ∨ (x = hi ∧ ∃ v, (Check.exprAt d lo (some .int)).run b = .ok (v,u)))
    (hit : Has key ty b) : Has key ty u := by
  rcases pos with ⟨_,rfl⟩ | ⟨_,_,run⟩
  · exact hit
  exact expression run hit

theorem boolean {op j} (path : Spine op d j b x a)
    (hit : Has key ty b) : Has key ty a := by
  induction path with
  | leaf _ run => exact expression run hit
  | branch _ _ run ih => exact expression run (ih hit)

theorem arithmetic {op j} (path : ArithSpine op d target j b x y a)
    (hit : Has key ty b) : Has key ty a := by
  induction path with
  | leaf _ run _ => exact expression run hit
  | branch _ run _ _ ih => exact expression run (ih hit)

/-- Typed prefixes include the binary join after each pair. The
remaining operands start from the state after that join. -/
theorem typed {op} (path : TypedOp.Spine op d w b x y a)
    (hit : Has key ty b) : Has key ty a := by
  have checks := step key ty d
  have first : ∀ l r, Keeps (Has key ty) (TypedOp.first op d w l r) := by
    intros; unfold TypedOp.first; constant_cache_effect
  have next : ∀ v r, Keeps (Has key ty) (TypedOp.next op d w v r) := by
    intros; unfold TypedOp.next; constant_cache_effect
  induction path with
  | start _ run join =>
    exact checks.binaryValuesAt _ _ _ _ (first _ _ hit run) join
  | extend _ run join ih =>
    exact checks.binaryValuesAt _ _ _ _ (next _ _ ih run) join

theorem sibling {op l r j} (pos : TypedOp.Sibling op w b l r d j y a)
    (hit : Has key ty b) : Has key ty a := by
  cases pos with
  | head _ _ _ lhs => exact expression lhs hit
  | later _ prev => exact typed prev hit

theorem matchPrefix {arms input pre}
    (path : Prefix d arms input b pre w a hint) (hit : Has key ty b) : Has key ty a := by
  induction path with
  | nil => exact hit
  | cons enter pattern body leave _ ih =>
    have afterPattern := (step key ty d).patternAt _ _ none (Safe.enter hit enter) pattern
    exact ih (Safe.leave (expression body afterPattern) leave)

theorem arm {arms pat e m}
    (row : RowAt d arms y.ty target a w pat e u m hint)
    (child : (Check.exprAt d x none).run b = .ok (y,a)) (hit : Has key ty b) : Has key ty m := by
  obtain ⟨_,_,_,_,_,_,pre,_,enter⟩ := row.start
  obtain ⟨_,patRun⟩ := row.pattern
  have before := matchPrefix pre (expression child hit)
  exact (step key ty d).patternAt _ _ none (Safe.enter before enter) patRun

/-- A nested let RHS sees its annotation's effects, whereas the tail
and later statements see the entire preceding binding. -/
theorem nameVisit {tail ss cx m} (pos : NameVisit d tail w c b ss n cx a x hint m)
    (hit : Has key ty b) : Has key ty a := by
  induction pos with
  | tailValue => exact hit
  | rhs _ read => exact Lexical.optMap (step key ty d).tyAt hit read
  | later head _ ih => exact ih (binding _ _ hit head)

theorem filterRun {filter} (path : FilterRun d b filter a)
    (hit : Has key ty b) : Has key ty a := by
  cases path with
  | absent => exact hit
  | present run => exact expression run hit

/-- The seed may be a later branch or the terminal else. -/
theorem ifPrefix {test yes other} (start : IfPrefix d b w test yes other a hint)
    (hit : Has key ty b) : Has key ty a := by
  obtain ⟨_,_,_,_,seed⟩ := start
  cases seed with
  | direct => exact hit
  | @search pick _ _ _ _ _ first =>
    cases pick with
    | some i =>
      obtain ⟨_,_,block,rfl⟩ := first
      exact (step key ty d).blockAt _ _ hit block
    | none =>
      obtain ⟨flag,_,fallback⟩ := first
      cases flag with
      | true => obtain ⟨rfl,rfl⟩ := fallback; exact hit
      | false =>
        obtain ⟨_,run,rfl⟩ := fallback
        exact expression run hit

theorem ifFirst {test yes other} (first : IfFirst d b w test yes other u hint y)
    (hit : Has key ty b) : Has key ty u := by
  obtain ⟨_,_,_,start,guard,_⟩ := first
  exact expression guard (ifPrefix start hit)

theorem terminal {test yes other t v}
    (pos : ElsePosition d b w yes other u hint y a t v)
    (first : IfFirst d b w test yes other u hint y) (hit : Has key ty b) : Has key ty a := by
  cases pos with
  | early => exact hit
  | later _ block _ => exact (step key ty d).blockAt _ _ (ifFirst first hit) block

theorem element {xs ws m} (pos : Element d b xs ws n a x hint m)
    (hit : Has key ty b) : Has key ty a := by
  induction pos with
  | here => exact hit
  | later run _ ih => exact ih (expression run hit)

theorem listSteps {xs pre is j} (pos : StepPosition d xs pre b is w j a hint)
    (hit : Has key ty b) : Has key ty a := by
  induction pos with
  | here => exact hit
  | next _ run _ ih => exact ih (expression run hit)
  | skip _ _ ih => exact ih hit

theorem listPosition {xs j} (pos : ListPosition d xs b w j a hint)
    (hit : Has key ty b) : Has key ty a := by
  cases pos with
  | first => exact hit
  | direct _ path => exact listSteps path hit
  | later _ run path => exact listSteps path (expression run hit)

theorem mapPosition {xs kw vw j} (pos : RowPosition d b xs kw vw j a x hint)
    (hit : Has key ty b) : Has key ty a := by
  induction pos with
  | key => exact hit
  | value run => exact expression run hit
  | later k v _ ih => exact ih (expression v (expression k hit))

theorem initializers {fs gs} (path : Initializers d fs b gs a)
    (hit : Has key ty b) : Has key ty a := by
  induction path with
  | nil => exact hit
  | cons _ run _ ih => exact ih (expression run hit)

/-- Initializers start after type specialization. A spread also
sees the writes of the initializer loop, including shorthand fields. -/
theorem recordInputs {i p args gs sp fs first}
    (run : (recordStart i p args gs w sp).run b = .ok (some (fs,first),a))
    (hit : Has key ty b) : Has key ty first ∧ Has key ty a := by
  have checks := step key ty i
  have finish : Keeps (Has key ty) (recordStart i p args gs w sp) := by
    unfold recordStart
    constant_cache_effect
  refine ⟨?_,finish hit run⟩
  unfold recordStart at run
  extract_lets selfName stop named cont at run
  let keeps (u : St) (m : Check.M (Option (List Check.Field × St))) :=
    Has key ty u → m.run u = .ok (some (fs,first),a) → Has key ty first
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
      Keeps (Has key ty) m → (∀ t z, keeps z (f t)) → keeps u (m >>= f) := by
    intro α m u f safe next held check
    obtain ⟨t,z,pre,tail⟩ := bindRun check
    exact next t z (safe held pre) tail
  have more : ∀ arg u, keeps u (cont arg) := by
    intro arg u
    unfold cont
    repeat' first
      | exact got _ _
      | (apply bind; · constant_cache_effect
         intro t m)
      | (split <;> (try simp only))
  suffices ∀ m, keeps b m → m.run b = .ok (some (fs,first),a) → Has key ty first by
    refine this _ ?_ run
    cases selfName with
    | none => exact bind (by constant_cache_effect) more
    | some name =>
      apply bind
      · constant_cache_effect
      intro t m
      cases t.body.owner with
      | none => exact bind (by constant_cache_effect) more
      | some src => cases src <;> exact bind (by constant_cache_effect) more
  exact fun _ safe => safe hit

/-- Earlier shorthand path checks and generic instantiation can
extend the constant cache. Neither removes an existing entry. -/
theorem written {p args gs base sp name f}
    (pos : BodyRecords.WrittenField d b p args gs base sp w a name x f)
    (hit : Has key ty b) : Has key ty a := by
  obtain @⟨_,_,first,_,_,_,_,_,_,_,_,_,route,eq,pre,_,checked,_⟩ := pos
  have start : ∀ {u}, BodyRecords.RowStart d p args b u → Has key ty u := by
    rintro _ (rfl | ⟨_,_,_,_,_,_,inst⟩)
    · exact hit
    exact (step key ty d).instGenericAt _ _ _ hit inst
  have initial : Has key ty first := by
    cases route with
    | record beginRow => exact start beginRow
    | named beginRow ctor => exact (step key ty d).resolveCtorAt _ _ (start beginRow) ctor
  clear eq checked route
  induction pre with
  | nil => exact initial
  | cons _ one _ ih =>
    apply ih
    cases one with
    | explicit run => exact expression run initial
    | shorthand path _ => exact (step key ty d).pathExprAt _ _ initial path

theorem slot {sp i kind m} (pos : Slot c sp i b kind w n d a x hint m)
    (hit : Has key ty b) : Has key ty a := by
  cases pos with
  | written field => exact written field hit
  | initializer _ start _ pre _ _ _ => exact initializers pre (recordInputs start hit).1
  | spread _ start _ => exact (recordInputs start hit).2
  | fallback first _ pos => exact terminal pos first hit
  | entry pos => exact mapPosition pos hit
  | seq pos | set pos _ => exact listPosition pos hit
  | member order _ pos => exact listPosition pos (member order hit).2

/-- Even an unrecorded chain prefix may lead to an actual operand.
Induct on the visit, including those prefixes, without assuming that
an intermediate span has its own type recording. -/
theorem atPath {actual} (p : Phases h) (selected : BodyLimits.roots st = .ok rs)
    (path : VisitPath rs c actual d b x w n) (cached : Has key ty p.declared) :
    Has key ty b := by
  have start : ∀ {c i a e t}, Boundary rs c i a e t → Has key ty a :=
    fun root => boundary p selected root cached
  induction path with
  | root ok entry pos => exact start (pos.boundary ok entry)
  | predicate site => exact start (.predicate site.path)
  | guardLet site => exact start (.matching site.path)
  | guard site => exact start (.action (.guard site.path))
  | returned site ordinary miss => exact start (.action (.returned site.path ordinary miss))
  | seqFilter _ _ enter ih => exact Safe.enter ih enter
  | seqValue _ _ enter guard _ _ _ ih => exact filterRun guard (Safe.enter ih enter)
  | ifGuard _ _ first _ ih => exact ifPrefix first ih
  | ifElseTail _ _ _ first pos ih => exact terminal pos first ih
  | ifThen _ _ _ first enter pos ih => exact nameVisit pos (Safe.enter (ifFirst first ih) enter)
  | blockChild _ _ enter pos ih => exact nameVisit pos (Safe.enter ih enter)
  | item _ _ pos ih => exact element pos ih
  | argument _ _ pos _ _ _ ih => exact slot pos ih
  | indexKey _ _ run _ _ _ ih => exact expression run ih
  | endpoint _ _ child ih => exact endpoint child ih
  | operand _ _ _ _ pos ih | compared _ _ _ _ pos ih
  | subset _ _ _ pos _ _ ih | typedOrder _ _ _ _ _ _ pos ih => exact pair pos ih
  | probe _ _ order ih => exact (member order ih).1
  | container _ _ order _ _ ih => exact (member order ih).2
  | memberBound _ _ order pos ih => exact endpoint pos (member order ih).2
  | typedRight _ _ _ _ prev ih =>
    rcases prev with ⟨_,run⟩ | tree
    · exact expression run ih
    exact typed tree ih
  | typedSibling _ _ _ prev ih => exact sibling prev ih
  | arithRight _ _ _ _ tree ih => exact arithmetic tree ih
  | logicRight _ _ _ _ tree ih => exact boolean tree ih
  | arm _ _ child _ _ _ row _ _ _ _ _ ih => exact arm row child ih
  | heldField _ _ _ _ _ ih | guarded _ _ _ _ _ _ ih
  | typedPrefix _ _ _ _ ih | typedLeft _ _ _ _ _ ih | logicLeft _ _ _ _ _ ih
  | stored _ _ _ ih | component _ _ ih | scrutinee _ _ ih | indexed _ _ ih
  | negated _ _ ih | minus _ _ _ _ ih | arithLeft _ _ _ _ _ ih
  | getterReceiver _ _ _ _ ih => exact ih

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.ConstantCache
