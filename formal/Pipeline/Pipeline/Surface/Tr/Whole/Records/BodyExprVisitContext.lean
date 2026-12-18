import Pipeline.Surface.Tr.Whole.Records.BodyExprContext
import Pipeline.Surface.Tr.Whole.Records.BodyExprScope

/-! F0019, #440. A value path cannot select the atom branch of pathExprAt.
Only model constants allow bare atoms. Carry the context and active key from
the committed entry through the checker order, including flattened and reordered visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory (bindRun)

variable {st b a : St} {rs : BodyLimits.RequestRoots st} {c : Cx} {d n : Nat}

private def callerState (s : St) := (Check.ctxIsModelConst s.body.ctx, s.within)

private theorem lexicalCaller {s t : St} (keep : t.body = s.body ∧ t.within = s.within) :
    callerState t = callerState s := by
  unfold callerState
  rw [keep.1,keep.2]

private theorem Preserves.callerEq {s t} (keep : Preserves s t) :
    callerState t = callerState s :=
  lexicalCaller ⟨keep.1,keep.2.2.1⟩

private theorem atEntry {step r source} (entry : BodyEntry.Entry rs step r b c source) :
    callerState b = (false,some c.key) := by
  obtain ⟨_,_,committed,_,owner,_,_,entered,_⟩ := entry.block
  have ctx := entryContext committed entered
  cases entered
  exact Prod.ext ctx (owner.trans (congrArg some (requestedCaller entry.requested).2.2.symm))

private theorem headContext {step : Bool} {stmt}
    (head : (if step then Check.stepStmtAt d stmt else BodyStmt.binding d stmt).run b = .ok ((),a)) :
    a.body.ctx = b.body.ctx := by
  cases step <;> simp only [Bool.false_eq_true,↓reduceIte] at head
  · cases stmt with
    | let_ p ann v _ => exact letContext (n := d) (p := p) (ann := ann) (v := v) head
    | require | requireLet => contradiction
  · exact stepContext head

private theorem statementContext {tail step xs Γ} (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) :
    Check.ctxIsModelConst b.body.ctx = false := by
  induction path with
  | root entry _ => exact congrArg Prod.fst (atEntry entry)
  | suffix _ head _ ih => rwa [headContext head]

private theorem NameVisit.callerEq {tail w ss cx y t k}
    (pos : NameVisit d tail w c b ss n cx a y t k) : callerState a = callerState b := by
  induction pos with
  | tailValue => rfl
  | rhs _ read => exact (annotationPreserves read).callerEq
  | @later _ _ _ x q p ann e s _ _ _ _ _ _ _ head _ ih =>
    have ctx := headContext (step := false) (d := d)
      (stmt := .let_ (.mk (.path ⟨[x],q⟩) p) ann e s) head
    simp only [BodyStmt.binding] at head
    obtain ⟨_,_,read,rest⟩ := bindRun head
    obtain ⟨_,_,checked,pat⟩ := bindRun rest
    have owner := ((Lexical.step d).letPatternAt _ _ _ _ ⟨rfl,rfl⟩ pat).owner
    apply ih.trans
    unfold callerState
    rw [ctx,owner,(exprPreserves checked).2.2.1,(annotationPreserves read).2.2.1]

/-- Sibling checks restore the whole lexical body. The caller test
uses the context and owner, and shorthand also needs the scopes. -/
def lexicalState (s : St) := (s.body,s.within)

private theorem sameLexical {s t : St} (keep : t.body = s.body ∧ t.within = s.within) :
    lexicalState t = lexicalState s := Prod.ext keep.1 keep.2

private theorem Preserves.lexicalEq {s t : St} (keep : Preserves s t) :
    lexicalState t = lexicalState s :=
  sameLexical ⟨keep.1,keep.2.2.1⟩

private theorem callerOfLexical {s t : St} (eq : lexicalState t = lexicalState s) :
    callerState t = callerState s := lexicalCaller (Prod.mk.inj eq)

theorem Element.lexicalEq {xs ws e t m} (pos : Element d b xs ws n a e t m) :
    lexicalState a = lexicalState b := by
  induction pos with
  | here => rfl
  | later run _ ih => exact ih.trans (exprPreserves run).lexicalEq

private theorem RowPosition.lexicalEq {xs kw vw j e t} (pos : RowPosition d b xs kw vw j a e t) :
    lexicalState a = lexicalState b := by
  induction pos with
  | key => rfl
  | value run => exact (exprPreserves run).lexicalEq
  | later key value _ ih =>
    exact (ih.trans (exprPreserves value).lexicalEq).trans (exprPreserves key).lexicalEq

private theorem StepPosition.lexicalEq {xs pre is w j t} (pos : StepPosition d xs pre b is w j a t) :
    lexicalState a = lexicalState b := by
  induction pos with
  | here => rfl
  | next _ run _ ih => exact ih.trans (exprPreserves run).lexicalEq
  | skip _ _ ih => exact ih

private theorem ListPosition.lexicalEq {xs w j t} (pos : ListPosition d xs b w j a t) :
    lexicalState a = lexicalState b := by
  cases pos with
  | first => rfl
  | direct _ seen => exact seen.lexicalEq
  | later _ run seen => exact seen.lexicalEq.trans (exprPreserves run).lexicalEq

theorem PairPosition.lexicalEq {l r left e t} (pos : PairPosition d b l r left a e t) :
    lexicalState a = lexicalState b := by
  cases pos with
  | lhs | rhs => rfl
  | inferred _ run | sibling _ run => exact (exprPreserves run).lexicalEq

theorem MemberOrder.lexicalStates {l r j t u w} (order : MemberOrder d b l r j a t u w) :
    lexicalState a = lexicalState b ∧ lexicalState u = lexicalState b := by
  cases order with
  | bits _ run _ _ => exact ⟨rfl,(innerPreserves run).lexicalEq⟩
  | ints _ run _ | context _ _ run _ => exact ⟨rfl,(exprPreserves run).lexicalEq⟩
  | container _ _ run _ _ => exact ⟨(exprPreserves run).lexicalEq,rfl⟩

theorem Slot.lexicalEq {sp i kind w e t m} (pos : Slot c sp i b kind w n d a e t m) :
    lexicalState a = lexicalState b := by
  cases pos with
  | written field => exact (writtenPrefix field).2.lexicalEq
  | initializer run _ term _ found checked rest =>
    exact ((Initializers.cons found checked rest).before (recordPreserves run term)).lexicalEq
  | spread run _ term => exact (recordPreserves run ⟨_,term⟩).lexicalEq
  | fallback first _ pos => exact (pos.preserves first).lexicalEq
  | entry seen => exact seen.lexicalEq
  | seq seen | set seen _ => exact seen.lexicalEq
  | member order _ seen => exact seen.lexicalEq.trans order.lexicalStates.2

theorem Spine.lexicalEq {op j e} (tree : Spine op d j b e a) :
    lexicalState a = lexicalState b := by
  induction tree with
  | leaf _ run => exact (exprPreserves run).lexicalEq
  | branch _ _ run ih => exact (exprPreserves run).lexicalEq.trans ih

theorem ArithSpine.lexicalEq {op t j e v} (tree : ArithSpine op d t j b e v a) :
    lexicalState a = lexicalState b := by
  induction tree with
  | leaf _ run _ => exact (exprPreserves run).lexicalEq
  | branch _ run _ _ ih => exact (exprPreserves run).lexicalEq.trans ih

private theorem TypedOp.firstContext {op w l r v}
    (run : (TypedOp.first op d w l r).run b = .ok (v,a)) : lexicalState a = lexicalState b := by
  unfold TypedOp.first at run
  split at run
  · obtain ⟨_,_,left,rest⟩ := bindRun run
    obtain ⟨_,_,right,last⟩ := bindRun rest
    cases last
    exact (exprPreserves right).lexicalEq.trans (exprPreserves left).lexicalEq
  · exact sameLexical (((Lexical.step d).pairAt l r).run run)

private theorem TypedOp.nextContext {op w v r y}
    (run : (TypedOp.next op d w v r).run b = .ok (y,a)) : lexicalState a = lexicalState b := by
  unfold TypedOp.next at run
  split at run
  · obtain ⟨_,_,right,last⟩ := bindRun run
    cases last
    exact (exprPreserves right).lexicalEq
  · exact sameLexical (((Lexical.step d).pairRhsAt v r).run run)

theorem TypedOp.Spine.lexicalEq {op w e v} (tree : TypedOp.Spine op d w b e v a) :
    lexicalState a = lexicalState b := by
  induction tree with
  | start _ pair combine =>
    rw [sameLexical (((Lexical.step d).binaryValuesAt _ _ _ _).run combine)]
    exact TypedOp.firstContext pair
  | extend _ pair combine ih =>
    rw [sameLexical (((Lexical.step d).binaryValuesAt _ _ _ _).run combine)]
    exact (TypedOp.nextContext pair).trans ih

private theorem RowAt.callerEq {arms input target w p e u hint}
    (row : RowAt d arms input target b w p e u a hint) : callerState a = callerState b := by
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  obtain ⟨_,run⟩ := row.pattern
  have owner := ((Lexical.step d).patternAt _ _ _ _ ⟨rfl,rfl⟩ run).owner
  unfold callerState
  rw [patternContext run,owner]
  cases entered
  exact pre.restore.callerEq

/-- A path includes only children actually visited from a callable.
Constants checked internally by a lookup have their own declaration scope. -/
private theorem VisitPath.callSite {actual e w} (path : VisitPath rs c actual d b e w n) :
    callerState b = (false,some c.key) := by
  induction path with
  | root _ entry pos =>
    have start := atEntry entry
    cases pos with
    | returned _ _ probe => rwa [(probePreserves probe).callerEq]
    | _ => exact start
  | predicate site | guard site | guardLet site =>
    exact Prod.ext (statementContext site.path) site.frame.owner
  | returned site _ probe =>
    rw [(probePreserves probe).callerEq]
    exact Prod.ext (statementContext site.path) site.frame.owner
  | seqFilter _ _ enter ih => cases enter; exact ih
  | seqValue _ _ enter guard _ _ _ ih =>
    cases enter
    cases guard with
    | absent => exact ih
    | present checked => rwa [(exprPreserves checked).callerEq]
  | ifGuard _ _ start _ ih => rwa [start.preserves.callerEq]
  | ifElseTail _ _ _ first pos ih => rwa [(pos.preserves first).callerEq]
  | ifThen _ _ _ first enter pos ih =>
    cases enter
    rw [pos.callerEq,pos.caller.2]
    exact first.preserves.callerEq.trans ih
  | blockChild _ _ enter pos ih => cases enter; rwa [pos.callerEq,pos.caller.2]
  | item _ _ pos ih => rwa [callerOfLexical pos.lexicalEq]
  | argument _ _ pos _ _ _ ih => rwa [callerOfLexical pos.lexicalEq]
  | heldField _ _ _ _ _ ih | guarded _ _ _ _ _ _ ih => exact ih
  | indexKey _ _ run _ _ _ ih => rwa [(exprPreserves run).callerEq]
  | endpoint _ _ child ih =>
    rcases child with ⟨_,rfl⟩ | ⟨_,_,run⟩
    · exact ih
    · rwa [(exprPreserves run).callerEq]
  | operand _ _ _ _ pos ih | compared _ _ _ _ pos ih
  | subset _ _ _ pos _ _ ih | typedOrder _ _ _ _ _ _ pos ih => rwa [callerOfLexical pos.lexicalEq]
  | probe _ _ order ih => rwa [callerOfLexical order.lexicalStates.1]
  | container _ _ order _ _ ih => rwa [callerOfLexical order.lexicalStates.2]
  | memberBound _ _ order pos ih =>
    rcases pos with ⟨_,rfl⟩ | ⟨_,_,run⟩
    · rwa [callerOfLexical order.lexicalStates.2]
    · rwa [(exprPreserves run).callerEq,callerOfLexical order.lexicalStates.2]
  | typedRight _ _ _ _ prev ih =>
    rcases prev with ⟨_,run⟩ | tree
    · rwa [(exprPreserves run).callerEq]
    · rwa [callerOfLexical tree.lexicalEq]
  | typedSibling _ _ _ prev ih =>
    cases prev with
    | head _ _ _ run => rwa [(exprPreserves run).callerEq]
    | later _ tree => rwa [callerOfLexical tree.lexicalEq]
  | arithRight _ _ _ _ tree ih | logicRight _ _ _ _ tree ih => rwa [callerOfLexical tree.lexicalEq]
  | arm _ _ child _ _ _ row scope _ _ _ _ ih =>
    rwa [row.callerEq,(exprPreserves child).callerEq,scope.caller.2]
  | _ => assumption

theorem VisitPath.noModelConst {actual e w} (path : VisitPath rs c actual d b e w n) :
    Check.ctxIsModelConst b.body.ctx = false :=
  congrArg Prod.fst path.callSite

theorem VisitPath.owner {actual e w} (path : VisitPath rs c actual d b e w n) :
    b.within = some c.key :=
  congrArg Prod.snd path.callSite

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
