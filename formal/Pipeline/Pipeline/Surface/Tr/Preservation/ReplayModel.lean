import Pipeline.Surface.Tr.Preservation.Front

/-!
# Experimental #249, the fixed part of the replay model

Trace.front keeps the initializer and predicates existential. Recover their
exact terms for this method family, using the same checker traversal and
the reads that survive model lowering. The next action remains arbitrary.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA Inventory
open Capture (start allowed safe comparison)
open Witness (fileOf select_methods)
open Witness.Action (context literal return_field)

private def zero : CoveredBody (start "val") :=
  .literal Capture.init rfl (sp := ⟨70,84⟩) rfl

private theorem zero_term {s id st hs last}
    (ready : LoopReady s id (start "val" :: hs) st)
    (body : Positions.BodyAt (start "val") (zero.finish id st) last)
    (plain : NamedLt.Plain last) (slot : last.types[id]? = some ⟨"S", Capture.state⟩) :
    stepActOf last .int (Capture.actionBehavior "val").init (fun _ => none) false =
      .ok (Ta.ret (Tm.intLit 0)) := by
  let cx := context false (start "val") last
  have hits := action_hits (next := false) ⟨rfl,rfl⟩ ready body
  have pair : cx.tyAtRec cx.unit ⟨72,82⟩ = some (.def_ id) ∧
      cx.tyAtRec cx.unit ⟨79,80⟩ = some .int := by
    constructor <;> apply hits.ty (by unfold Syntax.Inside; decide)
    all_goals
      simp only [zero, CoveredBody.finish, IntRecord.finish, IntRecord.written, Capture.init,
        saveType, enterBody, leaveBody, ready.scope.plain.cur,
        show Check.lawCopy (start "val").1 (start "val").2 = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert, beq_iff_eq] <;> simp
  unfold stepActOf stepIn
  generalize f : trBlockA 1000 = block
  have fname : (start "val").2.name.text = "start" := rfl
  have fb : (start "val").2.body = .mk [] (Witness.ret 72 82 (.mk (.int 0) ⟨79,80⟩)) ⟨70,84⟩ := rfl
  simp only [Capture.actionBehavior, Bool.false_eq_true, ↓reduceIte, fname, fb, pure_bind, Steps.act]
  rw [← f]
  exact return_field (Γ := fun _ => none) (cx := cx) (ownerName := "S") (key := "n")
    (field := Witness.ident "n" 76) 994 (Witness.path "S" 72) ⟨plain,slot⟩ rfl pair.1
    (literal 993 0 plain pair.2)

private theorem allowed_term {last} (plain : NamedLt.Plain last) :
    statePredFn last .int (fun _ => none) (allowed.2,0,"S::allowed") =
      .ok (Tm.boolLit true) := by
  refine Capture.pred_fn (name := "allowed") (e := .mk (.bool true) ⟨265,269⟩)
    (span := ⟨263,271⟩) plain.effects rfl rfl rfl rfl ?_
  have p : NamedLt.Plain (Capture.predCx last "allowed").st := plain
  rw [tr, p.want]
  rfl

variable {ss : List SStmt} {e : SExpr} {ps : TypeWrites} {xs : LocalWrites} {src : Source}

theorem fixed_selection {req : InputFile} (v : Valid (graphAt req ss e) req.key src) : src.init = ⟨["S","start"],(start "val").2⟩ ∧
    src.constraint = ⟨["S","allowed"],allowed.2⟩ ∧ src.invariant = ⟨["S","safe"],safe.2⟩ := by
  have readOk := (template v).1
  unfold read at readOk
  dsimp only [Witness.withMethods] at readOk
  simp only [List.filterMap_cons, List.filterMap_nil, Option.bind_eq_bind,
    Option.bind_eq_some_iff, pure, Option.some.injEq] at readOk
  obtain ⟨_,_,_,_,_,_,_,requests,_,_,rfl⟩ := readOk
  have selected := congrArg (Option.map (fun t => (t.1.init,t.1.constraint,t.1.invariant))) requests
  have eq := Prod.mk.inj (Option.some.inj selected.symm)
  exact ⟨eq.1,Prod.mk.inj eq.2⟩

private theorem fixed_terms {req : InputFile} (trace : Trace ss e ps xs) (v : Valid (graphAt req ss e) req.key src)
    {last} (front : Front.run (graphAt req ss e) req.key = .ok last) :
    stepActOf last .int src.init.resolved (fun _ => none) false = .ok (Ta.ret (Tm.intLit 0)) ∧
    statePredFn last .int (fun _ => none) src.constraint.resolved = .ok (Tm.boolLit true) ∧
    statePredFn last .int (fun _ => none) src.invariant.resolved = .ok Capture.safeTerm := by
  have sel := select_methods (i := implementation ss e) (template v)
  obtain ⟨f,mo,sp,us,ys,paths,id,st,p⟩ := prepare v
  have eq : f = sourceAt req (implementation ss e) := List.singleton_inj.mp p.file.symm
  subst f
  have order : (sourceAt req (implementation ss e)).ast.items.flatMap headers =
      [start "val",stepHeader ss e,allowed,safe] := rfl
  have ready := recording_start v p.file p.start
  rw [order] at ready
  have scalar := p.scalar "n" sel.fields
  obtain ⟨first,atStep⟩ := zero.advance ready scalar []
  have before := zero.keeps id st (ready.inputs _ (.head _)).1 (Nat.zero_le _)
  obtain ⟨step,tail,_,_,keepStep,_⟩ :=
    trace.advance atStep (scalar.transfer before.toStable) sel.state sel.fields []
  have through := before.trans (keepStep 0 (Nat.zero_le _))
  have permit : Extended allowed :=
    .inl ⟨.visit (.predicate rfl (outer := ⟨263,271⟩) (nest := .lit true ⟨265,269⟩) rfl)⟩
  obtain ⟨mid,allow,atSafe,_,_,frame,_⟩ :=
    permit.advance tail (scalar.transfer through.toStable) []
  have passed := through.trans (frame 0 (Nat.zero_le _))
  have cmp : ReceiverLt.Form comparison safe := ⟨⟨298,312⟩,rfl⟩
  obtain ⟨check,done⟩ := ReceiverLt.advance cmp atSafe (scalar.transfer passed.toStable) []
  have keep {cut : Nat} := ReceiverLt.keeps (cut := cut) cmp id mid (atSafe.inputs _ (.head _)).1
  let checked := ReceiverLt.finish comparison id safe mid
  have bodies : Check.defineCallables.run st = .ok ([],checked) := by
    rw [p.start.traversal,order,first,step,allow,check,bodyLoop_nil _ _ done.pending]
  have run := p.finish v bodies (passed.trans (keep (Nat.zero_le _))).toStable rfl rfl
  obtain rfl := Except.ok.inj (front.symm.trans run.front)
  have layout := scalar.transfer run.stable
  have slot := layout.slot sel.fields
  rw [sel.state] at slot
  have atStart := body_at (f := sourceAt req (implementation ss e)) (h := start "val")
    (by rw [order]; exact .head _)
    (((keepStep _ (by change 84 ≤ 89; decide)).trans (frame _ (by decide))).trans (keep (by decide)))
    run.lower.stable run.lower.reads
  have atEnd := body_at (f := sourceAt req (implementation ss e)) (h := safe)
    (by rw [order]; simp) (Earlier.refl _ checked) run.lower.stable run.lower.reads
  have selection := fixed_selection v
  rw [selection.1, selection.2.1, selection.2.2]
  exact ⟨zero_term ready atStart run.plain slot, allowed_term run.plain,
    ReceiverLt.translate cmp atSafe atEnd run.plain layout⟩

/-- Identify the initializer, true constraint and named invariant on the
same accepted model for every step admitting a Trace. -/
theorem Trace.replay_model {req : InputFile} (trace : Trace ss e ps xs) (v : Valid (graphAt req ss e) req.key src) :
    ∃ t next, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target next := by
  obtain ⟨t,c⟩ := trace.accepted v
  have copy := c
  obtain ⟨last,_,front,_,_,_,_,_,_,kept,ty,_⟩ := copy
  obtain ⟨init,allow,safeTerm⟩ := fixed_terms trace v front
  obtain ⟨i,n,a,b,first,_,permit,inv,model,_,_,names,_⟩ := kept
  rw [(select_methods (i := implementation ss e) (template v)).roles.safe.label] at names
  generalize t.model.S = S at ty i n a b first permit inv model
  subst S
  obtain rfl := Except.ok.inj (first.symm.trans init)
  obtain rfl := Except.ok.inj (permit.symm.trans allow)
  obtain rfl := Except.ok.inj (inv.symm.trans safeTerm)
  exact ⟨t,n,c,names,model⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
