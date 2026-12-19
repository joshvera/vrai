import Pipeline.Surface.Tr.Whole.Records.BodyExprScope

/-! F0019, #440. Recording flags and constructor tables at selected expression visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St)
variable {st b a : St} {rs : BodyLimits.RequestRoots st} {c : Cx} {d n : Nat}

section
open BodyHistory (At History checkedAt phases blockAt enter lookup bindResult)
open BodyHistory.Pass (Tables intervals)

/-- Either registry can certify that the owner predates the visit.
Even an ambiguous constructor entry certifies allocation of its owners. -/
def ListedOwner (st : St) (id : Nat) : Prop :=
  (∃ key, st.names.get? key = some (.def_ id)) ∨
    ∃ key cs i, st.ctors.get? key = some cs ∧ (id,i) ∈ cs

structure GlobalCtors (b st : St) : Prop where
  globals : b.ctors = st.ctors
  listed : ∀ id, ListedOwner st id → id < b.types.size ∧ st.types[id]? = b.types[id]?

theorem GlobalCtors.later {z : St} (ready : GlobalCtors b st) (step : Tables b z) :
    GlobalCtors z st := by
  refine ⟨step.globals.trans ready.globals,?_⟩
  intro id hit
  obtain ⟨bound,row⟩ := ready.listed id hit
  exact ⟨Nat.lt_of_lt_of_le bound step.size,row.trans (step.rows _ bound).symm⟩

/-- At the beginning of a scheduled visit the entire job and the later
jobs preserve every allocated row. The snapshot bounds both registries. -/
private theorem beforeVisit {g m} {h : History g m st} {v}
    (mem : v ∈ h.visits) : GlobalCtors v.before st := by
  obtain ⟨ph⟩ := phases h
  have after := ((BodyHistory.Pass.Safe.job _).tables (h.completed v mem)).trans
    (((intervals ph).cut v mem).2.toTables)
  have snapshot := (BodyHistory.Index.snapshots h v mem).1
  refine ⟨after.globals.symm,?_⟩
  intro id listed
  have bound : id < v.before.types.size := by
    rcases listed with ⟨key,hit⟩ | ⟨key,cs,i,hit,mem⟩
    · rw [after.names] at hit
      exact snapshot.names key _ hit
    · rw [after.globals] at hit
      exact snapshot.ctors key _ hit _ mem
  exact ⟨bound,after.rows id bound⟩

/-- Use the interval before this visit, then account for lookup, owner
and parameter computations before entering its body. -/
theorem GlobalCtors.entry {g m i q} {h : History g m st} (visit : At h i q) :
    GlobalCtors q.start st := by
  obtain ⟨v,hv,pos⟩ := Option.bind_eq_some_iff.mp visit.position
  have ready := beforeVisit (h := h) (List.mem_of_getElem? hv)
  obtain ⟨k,sig,z,read,_⟩ := checkedAt h hv
  rw [blockAt,read] at pos
  cases sig with
  | none => contradiction
  | some a =>
    change (enter v.job k a z).toOption = some q at pos
    cases result : enter v.job k a z with
    | error _ => rw [result] at pos; contradiction
    | ok p =>
      rw [result] at pos; cases pos
      unfold lookup at read
      obtain ⟨⟨_,u⟩,key,last⟩ := bindResult read
      have state := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj last)).2).2
      subst z
      unfold enter at result
      obtain ⟨⟨owner,y⟩,own,rest⟩ := bindResult result
      obtain ⟨⟨body,b⟩,args,last⟩ := bindResult rest
      have one := (show BodyHistory.Pass.Safe v.job.key by
        cases v.job <;> unfold BodyHistory.Job.key <;> checker_effect).tables key
      have two := (show BodyHistory.Pass.Safe v.job.owner by
        cases v.job <;> unfold BodyHistory.Job.owner <;> checker_effect).tables own
      have three := (show BodyHistory.Pass.Safe (BodyHistory.parameters v.job.item a owner) by
        unfold BodyHistory.parameters; checker_effect).tables args
      cases last
      have localState : Tables v.before (v.job.localState v.before) := by
        cases v.job <;> exact .same rfl rfl rfl rfl rfl rfl rfl
      apply (ready.later (localState.trans (one.trans (two.trans three)))).later
      cases v.job <;> exact .same rfl rfl rfl rfl rfl rfl rfl

/-- A selected visit retains the caller unit and the recording flags.
The active instance and its key are separate. -/
structure VisitFacts (b st : St) (unit : Nat) : Prop extends GlobalCtors b st where
  caller : b.cur = unit
  modes : BodyHistory.Pass.modeBits b = BodyHistory.Pass.modeBits (BodyEntry.recordingStart st)

theorem VisitFacts.recording {unit} (h : VisitFacts b st unit) : b.record = true ∧ b.cur = unit :=
  ⟨congrArg Prod.fst h.modes,h.caller⟩

theorem VisitFacts.entry {g m i q} {h : History g m st} (visit : At h i q) :
    VisitFacts q.start st q.start.cur := by
  have modes := BodyHistory.Pass.modesAt visit
  rw [BodyStmt.replayInput h] at modes
  exact ⟨GlobalCtors.entry visit,rfl,modes⟩

theorem VisitFacts.advance {z : St} {unit} (h : VisitFacts b st unit)
    (run : BodyHistory.Pass.Progress true b z) : VisitFacts z st unit :=
  ⟨h.toGlobalCtors.later (run.tables rfl),run.cur.trans h.caller,run.flags.trans h.modes⟩

theorem RootSite.facts {g m r b c step d u x w fuel}
    (checked : Check.checkModel g m true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs step r b c (.graph g m))
    (site : RootSite rs r b step d u x w fuel) : VisitFacts u st c.unit := by
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  obtain ⟨_,_,committed,unit,_,_,_,entered,_⟩ := entry.block
  obtain ⟨_,found,_⟩ := BodySound.requestedArity entry.requested
  obtain ⟨_,_,pos,key⟩ := BodyHistory.callableCoverage h selected found
  obtain ⟨_,_,visit,_,first,_⟩ := (BodySound.dispatch pos).2
  rw [key] at first
  rw [BodyEntry.entryUnique committed first] at entered unit
  have ready := (VisitFacts.entry visit).advance (BodyHistory.Pass.Safe.enter.progress entered)
  rw [unit,← (requestedCaller entry.requested).2.1] at ready
  cases site with
  | returned _ _ probe => exact ready.advance (((BodyHistory.Pass.step _).actionCallAt _).progress probe)
  | _ => exact ready

private theorem bindingProgress {b z : St} {stmt}
    (head : (BodyStmt.binding d stmt).run b = .ok ((),z)) : BodyHistory.Pass.Progress true b z := by
  have safe : BodyHistory.Pass.Safe (BodyStmt.binding d stmt) := by
    have _ih := BodyHistory.Pass.step d
    cases stmt <;> unfold BodyStmt.binding <;> checker_effect
  exact safe.progress head

/-- Predicate bindings and action steps preserve the registry and recording flags, including
when a previous statement allocated new types. -/
theorem VisitFacts.statement {g m b tail step xs n Γ c}
    (h : History g m st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) : VisitFacts b st b.cur := by
  induction path with
  | root entry _ =>
    obtain ⟨_,_,committed,_,_,_,_,entered,_⟩ := entry.block
    obtain ⟨_,found,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,pos,key⟩ := BodyHistory.callableCoverage h selected found
    have hit := (BodySound.dispatch pos).1
    rw [key] at hit
    obtain ⟨_,_,visit,_,first⟩ := BodyEntry.committedOfSource h (BodyStmt.replayInput h) hit
    rw [BodyEntry.entryUnique committed first] at entered
    cases entered
    exact (VisitFacts.entry visit).advance (BodyHistory.Pass.Safe.enter.progress rfl)
  | @suffix d b m stmt rest j cost Γ c Δ cx parent head move ih =>
    have run : BodyHistory.Pass.Progress true b m := by
      cases step with
      | true => exact ((BodyHistory.Pass.step d).stepStmtAt stmt).progress head
      | false => exact bindingProgress head
    rw [run.cur]
    exact ih.advance run

theorem VisitFacts.atStatement {b tail step xs n Γ c}
    (site : BodyStmt.StmtReached rs step d b xs tail n Γ c)
    (selected : BodyLimits.roots st = .ok rs) : VisitFacts b st c.unit := by
  obtain ⟨_,_,checked⟩ := site.checked
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  rw [← site.frame.unit]
  exact VisitFacts.statement h selected site.path

/-- A checker position is available before the translator classifies
a Nat destination. In particular, an annotation identifies its RHS
without a type read from the final recording. -/
inductive LetPosition (d : Nat) (tail : SExpr) (want : Option Check.Ty) :
    St → List SStmt → St → SExpr → Option Check.Ty → Prop where
  | tailValue {b : St} : LetPosition d tail want b [] b tail want
  | rhs {b : St} {p ann e s ss u w}
      (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,u)) :
      LetPosition d tail want b (.let_ p ann e s :: ss) u e w
  | later {b : St} {p ann e s ss m} {a : St} {y w}
      (head : (BodyStmt.binding d (.let_ p ann e s)).run b = .ok ((),m))
      (pos : LetPosition d tail want m ss a y w) :
      LetPosition d tail want b (.let_ p ann e s :: ss) a y w

theorem NameVisit.position {tail want c b ss fuel cx a y w k}
    (visit : NameVisit d tail want c b ss fuel cx a y w k) : LetPosition d tail want b ss a y w := by
  induction visit with
  | tailValue => exact .tailValue
  | rhs _ read => exact .rhs read
  | later head _ _ ih => exact .later head ih

theorem LetPosition.progress {tail want b ss a y w}
    (pos : LetPosition d tail want b ss a y w) : BodyHistory.Pass.Progress true b a := by
  induction pos with
  | tailValue => exact .refl _
  | rhs read =>
    have _ih := BodyHistory.Pass.step d
    refine BodyHistory.Pass.Safe.progress ?_ read
    checker_effect
  | later head _ ih => exact (bindingProgress head).trans ih

theorem NameVisit.progress {tail want c b ss fuel cx a y w k}
    (visit : NameVisit d tail want c b ss fuel cx a y w k) : BodyHistory.Pass.Progress true b a :=
  visit.position.progress

end

section
open BodyHistory.Pass (Progress Safe step)

private theorem exprProgress {x w v} (run : (Check.exprAt d x w).run b = .ok (v,a)) :
    Progress true b a := ((step d).exprAt x w).progress run

theorem IfPrefix.progress {w test yes other hint}
    (start : IfPrefix d b w test yes other a hint) : Progress true b a := by
  obtain ⟨_,_,_,_,seed⟩ := start
  cases seed with
  | direct => exact .refl _
  | @search pick _ _ _ _ _ first =>
    cases pick with
    | some i =>
      obtain ⟨_,_,block,_⟩ := first
      exact ((step d).blockAt _ _).progress block
    | none =>
      obtain ⟨flag,_,fallback⟩ := first
      cases flag with
      | true =>
        obtain ⟨eq,_⟩ := fallback
        subst a
        exact .refl _
      | false =>
        obtain ⟨_,run,_⟩ := fallback
        exact exprProgress run

private theorem IfFirst.progress {w test yes other hint y}
    (first : IfFirst d b w test yes other a hint y) : Progress true b a := by
  obtain ⟨_,_,_,start,guard,_⟩ := first
  exact start.progress.trans (exprProgress guard)

theorem ElsePosition.progress {w test yes other u hint y t result}
    (pos : ElsePosition d b w yes other u hint y a t result)
    (first : IfFirst d b w test yes other u hint y) : Progress true b a := by
  cases pos with
  | early => exact .refl _
  | later _ block _ => exact first.progress.trans (((step d).blockAt _ _).progress block)

private theorem Element.progress {xs ws e t m} (pos : Element d b xs ws n a e t m) : Progress true b a := by
  induction pos with
  | here => exact .refl _
  | later run _ ih => exact (exprProgress run).trans ih

private theorem RowPosition.progress {xs kw vw j e t} (pos : RowPosition d b xs kw vw j a e t) :
    Progress true b a := by
  induction pos with
  | key => exact .refl _
  | value run => exact exprProgress run
  | later key value _ ih => exact (exprProgress key).trans ((exprProgress value).trans ih)

private theorem StepPosition.progress {xs pre is w j t} (pos : StepPosition d xs pre b is w j a t) :
    Progress true b a := by
  induction pos with
  | here => exact .refl _
  | next _ run _ ih => exact (exprProgress run).trans ih
  | skip _ _ ih => exact ih

private theorem ListPosition.progress {xs w j t} (pos : ListPosition d xs b w j a t) :
    Progress true b a := by
  cases pos with
  | first => exact .refl _
  | direct _ seen => exact seen.progress
  | later _ run seen => exact (exprProgress run).trans seen.progress

private theorem PairPosition.progress {l r left e t} (pos : PairPosition d b l r left a e t) :
    Progress true b a := by
  cases pos with
  | lhs | rhs => exact .refl _
  | inferred _ run | sibling _ run => exact exprProgress run

private theorem MemberOrder.progress {l r j t u w} (order : MemberOrder d b l r j a t u w) :
    Progress true b a ∧ Progress true b u := by
  cases order with
  | bits _ run _ _ => exact ⟨.refl _,((step _).exprInnerAt _ _).progress run⟩
  | ints _ run _ | context _ _ run _ => exact ⟨.refl _,exprProgress run⟩
  | container _ _ run _ _ => exact ⟨exprProgress run,.refl _⟩

theorem Slot.progress {sp i kind w e t m} (pos : Slot c sp i b kind w n d a e t m) :
    Progress true b a := by
  cases pos with
  | written field => exact (writtenPrefix field).1
  | initializer _ start _ pre _ _ _ => exact (recordStartProgress start).trans pre.progress
  | spread _ start _ => exact recordEndProgress start
  | fallback first _ pos => exact pos.progress first
  | entry seen => exact seen.progress
  | seq seen | set seen _ => exact seen.progress
  | member order _ seen => exact order.progress.2.trans seen.progress

private theorem Spine.progress {op j e} (tree : Spine op d j b e a) : Progress true b a := by
  induction tree with
  | leaf _ run => exact exprProgress run
  | branch _ _ run ih => exact ih.trans (exprProgress run)

private theorem ArithSpine.progress {op t j e v} (tree : ArithSpine op d t j b e v a) : Progress true b a := by
  induction tree with
  | leaf _ run _ => exact exprProgress run
  | branch _ run _ _ ih => exact ih.trans (exprProgress run)

private theorem Prefix.progress {arms input is w hint}
    (pre : Prefix d arms input b is w a hint) : Progress true b a := by
  induction pre with
  | nil => exact .refl _
  | cons enter pat body leave _ ih =>
    exact (Safe.enter.progress enter).trans ((((step d).patternAt _ _ _).progress pat).trans
      ((exprProgress body).trans ((Safe.leave.progress leave).trans ih)))

private theorem RowAt.progress {arms input target w p e u hint}
    (row : RowAt d arms input target b w p e u a hint) : Progress true b a := by
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  obtain ⟨_,run⟩ := row.pattern
  exact pre.progress.trans ((Safe.enter.progress entered).trans (((step d).patternAt _ _ _).progress run))

/-- The selected recording supplies each callable's registry and recording flags.
Carry it to the child in checker order, even when that order differs
from expression syntax or a seed is checked early. -/
theorem VisitPath.facts {actual e w} (path : VisitPath rs c actual d b e w n)
    (selected : BodyLimits.roots st = .ok rs) : VisitFacts b st c.unit := by
  induction path with
  | root checked entry pos => exact pos.facts checked selected entry
  | predicate site | guard site | guardLet site => exact VisitFacts.atStatement site selected
  | returned site _ probe =>
    exact (VisitFacts.atStatement site selected).advance (((step _).actionCallAt _).progress probe)
  | seqFilter _ _ enter ih => exact ih.advance (Safe.enter.progress enter)
  | seqValue _ _ enter guard _ _ _ ih =>
    have start := ih.advance (Safe.enter.progress enter)
    cases guard with
    | absent => exact start
    | present checked => exact start.advance (exprProgress checked)
  | ifGuard _ _ start _ ih => exact ih.advance start.progress
  | ifElseTail _ _ _ first pos ih => exact ih.advance (pos.progress first)
  | ifThen _ _ _ first enter pos ih =>
    rw [pos.caller.1]
    exact ((ih.advance first.progress).advance (Safe.enter.progress enter)).advance pos.progress
  | blockChild _ _ enter pos ih =>
    rw [pos.caller.1]
    exact (ih.advance (Safe.enter.progress enter)).advance pos.progress
  | item _ _ pos ih => exact ih.advance pos.progress
  | argument _ _ pos _ _ _ ih => exact ih.advance pos.progress
  | heldField _ _ _ _ _ ih | guarded _ _ _ _ _ _ ih => exact ih
  | indexKey _ _ run _ _ _ ih => exact ih.advance (exprProgress run)
  | endpoint _ _ child ih =>
    rcases child with ⟨_,rfl⟩ | ⟨_,_,run⟩
    · exact ih
    · exact ih.advance (exprProgress run)
  | operand _ _ _ _ pos ih | compared _ _ _ _ pos ih
  | subset _ _ _ pos _ _ ih | typedOrder _ _ _ _ _ _ pos ih => exact ih.advance pos.progress
  | probe _ _ order ih => exact ih.advance order.progress.1
  | container _ _ order _ _ ih => exact ih.advance order.progress.2
  | memberBound _ _ order pos ih =>
    have start := ih.advance order.progress.2
    rcases pos with ⟨_,rfl⟩ | ⟨_,_,run⟩
    · exact start
    · exact start.advance (exprProgress run)
  | typedRight _ _ _ _ prev ih =>
    rcases prev with ⟨_,run⟩ | tree
    · exact ih.advance (exprProgress run)
    · exact ih.advance tree.progress
  | typedSibling _ _ _ prev ih =>
    cases prev with
    | head _ _ _ run => exact ih.advance (exprProgress run)
    | later _ tree => exact ih.advance tree.progress
  | arithRight _ _ _ _ tree ih | logicRight _ _ _ _ tree ih => exact ih.advance tree.progress
  | arm _ _ child _ _ _ row scope _ _ _ _ ih =>
    rw [scope.caller.1]
    exact (ih.advance (exprProgress child)).advance row.progress
  | _ => assumption

end

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
