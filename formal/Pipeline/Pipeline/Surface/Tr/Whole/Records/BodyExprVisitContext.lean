import Pipeline.Surface.Tr.Whole.Records.BodyExprContext
import Pipeline.Surface.Tr.Whole.Records.BodyExprReach

/-! F0019, #440. A value path cannot select the atom branch of pathExprAt.
Only model constants allow bare atoms. Carry the context from the committed
entry through the checker order, including flattened and reordered visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory (bindRun)

variable {st b a : St} {rs : BodyLimits.RequestRoots st} {c : Cx} {d n : Nat}

private theorem atEntry {step r source} (entry : BodyEntry.Entry rs step r b c source) :
    Check.ctxIsModelConst b.body.ctx = false := by
  obtain ⟨_,_,committed,_,_,_,_,entered,_⟩ := entry.block
  exact entryContext committed entered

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
  | root entry _ => exact atEntry entry
  | suffix _ head _ ih => rwa [headContext head]

private theorem NameVisit.ctx {tail w ss cx y t k}
    (pos : NameVisit d tail w c b ss n cx a y t k) : a.body.ctx = b.body.ctx := by
  induction pos with
  | tailValue => rfl
  | rhs _ read => exact (annotationPreserves read).ctx
  | @later _ _ _ x q p ann e s _ _ _ _ _ _ _ head _ ih =>
    exact ih.trans (headContext (step := false) (d := d)
      (stmt := .let_ (.mk (.path ⟨[x],q⟩) p) ann e s) head)

private theorem Element.ctx {xs ws e t m} (pos : Element d b xs ws n a e t m) :
    a.body.ctx = b.body.ctx := by
  induction pos with
  | here => rfl
  | later run _ ih => exact ih.trans (exprPreserves run).ctx

private theorem RowPosition.ctx {xs kw vw j e t} (pos : RowPosition d b xs kw vw j a e t) :
    a.body.ctx = b.body.ctx := by
  induction pos with
  | key => rfl
  | value run => exact (exprPreserves run).ctx
  | later key value _ ih =>
    exact (ih.trans (exprPreserves value).ctx).trans (exprPreserves key).ctx

private theorem StepPosition.ctx {xs pre is w j t} (pos : StepPosition d xs pre b is w j a t) :
    a.body.ctx = b.body.ctx := by
  induction pos with
  | here => rfl
  | next _ run _ ih => exact ih.trans (exprPreserves run).ctx
  | skip _ _ ih => exact ih

private theorem ListPosition.ctx {xs w j t} (pos : ListPosition d xs b w j a t) :
    a.body.ctx = b.body.ctx := by
  cases pos with
  | first => rfl
  | direct _ seen => exact seen.ctx
  | later _ run seen => exact seen.ctx.trans (exprPreserves run).ctx

private theorem PairPosition.ctx {l r left e t} (pos : PairPosition d b l r left a e t) :
    a.body.ctx = b.body.ctx := by
  cases pos with
  | lhs | rhs => rfl
  | inferred _ run | sibling _ run => exact (exprPreserves run).ctx

private theorem MemberOrder.contexts {l r j t u w} (order : MemberOrder d b l r j a t u w) :
    a.body.ctx = b.body.ctx ∧ u.body.ctx = b.body.ctx := by
  cases order with
  | bits _ run _ _ => exact ⟨rfl,(innerPreserves run).ctx⟩
  | ints _ run _ | context _ _ run _ => exact ⟨rfl,(exprPreserves run).ctx⟩
  | container _ _ run _ _ => exact ⟨(exprPreserves run).ctx,rfl⟩

private theorem Slot.ctx {sp i kind w e t m} (pos : Slot c sp i b kind w n d a e t m) :
    a.body.ctx = b.body.ctx := by
  cases pos with
  | initializer run _ term _ found checked rest =>
    exact ((Initializers.cons found checked rest).before (recordPreserves run term)).ctx
  | spread run _ term => exact (recordPreserves run ⟨_,term⟩).ctx
  | fallback first _ pos => exact (pos.preserves first).ctx
  | entry seen => exact seen.ctx
  | seq seen | set seen _ => exact seen.ctx
  | member order _ seen => exact seen.ctx.trans order.contexts.2

private theorem Spine.ctx {op j e} (tree : Spine op d j b e a) :
    a.body.ctx = b.body.ctx := by
  induction tree with
  | leaf _ run => exact (exprPreserves run).ctx
  | branch _ _ run ih => exact (exprPreserves run).ctx.trans ih

private theorem ArithSpine.ctx {op t j e v} (tree : ArithSpine op d t j b e v a) :
    a.body.ctx = b.body.ctx := by
  induction tree with
  | leaf _ run _ => exact (exprPreserves run).ctx
  | branch _ run _ _ ih => exact (exprPreserves run).ctx.trans ih

private theorem TypedOp.firstContext {op w l r v}
    (run : (TypedOp.first op d w l r).run b = .ok (v,a)) : a.body.ctx = b.body.ctx := by
  unfold TypedOp.first at run
  split at run
  · obtain ⟨_,_,left,rest⟩ := bindRun run
    obtain ⟨_,_,right,last⟩ := bindRun rest
    cases last
    exact (exprPreserves right).ctx.trans (exprPreserves left).ctx
  · have body := (((Lexical.step d).pairAt l r).run run).1
    rw [body]

private theorem TypedOp.nextContext {op w v r y}
    (run : (TypedOp.next op d w v r).run b = .ok (y,a)) : a.body.ctx = b.body.ctx := by
  unfold TypedOp.next at run
  split at run
  · obtain ⟨_,_,right,last⟩ := bindRun run
    cases last
    exact (exprPreserves right).ctx
  · have body := (((Lexical.step d).pairRhsAt v r).run run).1
    rw [body]

private theorem TypedOp.Spine.ctx {op w e v} (tree : TypedOp.Spine op d w b e v a) :
    a.body.ctx = b.body.ctx := by
  induction tree with
  | start _ pair combine =>
    rw [(((Lexical.step d).binaryValuesAt _ _ _ _).run combine).1]
    exact TypedOp.firstContext pair
  | extend _ pair combine ih =>
    rw [(((Lexical.step d).binaryValuesAt _ _ _ _).run combine).1]
    exact (TypedOp.nextContext pair).trans ih

private theorem RowAt.ctx {arms input target w p e u hint}
    (row : RowAt d arms input target b w p e u a hint) : a.body.ctx = b.body.ctx := by
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  obtain ⟨_,run⟩ := row.pattern
  rw [patternContext run]
  cases entered
  exact pre.restore.ctx

/-- A path includes only children actually visited from a callable.
Constants checked internally by a lookup have their own declaration scope. -/
theorem VisitPath.noModelConst {actual e w} (path : VisitPath rs c actual d b e w n) :
    Check.ctxIsModelConst b.body.ctx = false := by
  induction path with
  | root _ entry pos =>
    have start := atEntry entry
    cases pos with
    | returned _ _ probe => rwa [(probePreserves probe).ctx]
    | _ => exact start
  | predicate site | guard site | guardLet site => exact statementContext site.path
  | returned site _ probe => rw [(probePreserves probe).ctx]; exact statementContext site.path
  | seqFilter _ _ enter ih => cases enter; exact ih
  | seqValue _ _ enter guard _ _ _ ih =>
    cases enter
    cases guard with
    | absent => exact ih
    | present checked => rwa [(exprPreserves checked).ctx]
  | ifGuard _ _ start _ ih => rwa [start.preserves.ctx]
  | ifElseTail _ _ _ first pos ih => rwa [(pos.preserves first).ctx]
  | ifThen _ _ _ first enter pos ih => cases enter; rwa [pos.ctx,first.preserves.ctx]
  | blockChild _ _ enter pos ih => cases enter; rwa [pos.ctx]
  | item _ _ pos ih => rwa [pos.ctx]
  | argument _ _ pos _ _ _ ih => rwa [pos.ctx]
  | heldField _ _ _ _ _ ih | guarded _ _ _ _ _ _ ih => exact ih
  | indexKey _ _ run _ _ _ ih => rwa [(exprPreserves run).ctx]
  | endpoint _ _ child ih =>
    rcases child with ⟨_,rfl⟩ | ⟨_,_,run⟩
    · exact ih
    · rwa [(exprPreserves run).ctx]
  | operand _ _ _ _ pos ih | compared _ _ _ _ pos ih
  | subset _ _ _ pos _ _ ih | typedOrder _ _ _ _ _ _ pos ih => rwa [pos.ctx]
  | probe _ _ order ih => rwa [order.contexts.1]
  | container _ _ order _ _ ih => rwa [order.contexts.2]
  | memberBound _ _ order pos ih =>
    rcases pos with ⟨_,rfl⟩ | ⟨_,_,run⟩
    · rwa [order.contexts.2]
    · rwa [(exprPreserves run).ctx,order.contexts.2]
  | typedRight _ _ _ _ prev ih =>
    rcases prev with ⟨_,run⟩ | tree
    · rwa [(exprPreserves run).ctx]
    · rwa [tree.ctx]
  | typedSibling _ _ _ prev ih =>
    cases prev with
    | head _ _ _ run => rwa [(exprPreserves run).ctx]
    | later _ tree => rwa [tree.ctx]
  | arithRight _ _ _ _ tree ih | logicRight _ _ _ _ tree ih => rwa [tree.ctx]
  | arm _ _ child _ _ _ row _ _ _ _ _ ih => rwa [row.ctx,(exprPreserves child).ctx]
  | _ => assumption

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
