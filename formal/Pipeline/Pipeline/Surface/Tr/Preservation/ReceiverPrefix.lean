import Pipeline.Surface.Tr.Preservation.ReceiverOperand
import Pipeline.Surface.Tr.Preservation.OrderFieldControl
import Pipeline.Surface.Tr.Preservation.ChoiceList

/-! # Experimental #249, deriving an action trace for receiver guards

Use the existing ordered scan even for an unreachable suffix. Source
placement gives disjoint write ranges and bounds the number of guards.
No checker table, assumed guard translation or input outcome is used.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.Receiver
open _root_.Surface _root_.Surface.Check Order ChoiceList
open Mixed (save write Reads)
open IntLet (inScope)

abbrev Guards := List (SExpr × Span)

def statements (gs : Guards) : List SStmt :=
  gs.map (fun (e,sp) => .require e sp) ++ fieldTail

def arms (gs : Guards) := [Expr.mk (.block (.mk (statements gs) useX ⟨116,181⟩)) ⟨116,181⟩,
  result 185 1, result 200 2, result 215 1]

variable {gs : Guards} {lo n : Nat} {ss : List SStmt} {ps qs : TypeWrites}
  {s : Schema} {e : SExpr} {sp : Span}

/-- Only the residual checker scope is popped. Type writes are in
reverse visit order and both x resolutions belong to the suffix. -/
structure Traversal (lo : Nat) (ss : List SStmt) (ps : TypeWrites) (count : Nat) : Prop where
  room : lo + count ≤ 168
  range : Mixed.Range ⟨lo,181⟩ ps
  run : ∀ {s h id st}, Recording.Slots s h id st ps → h.2.selfParam.isSome = true →
    ∃ out, (Recording.visitEnding 168 99968 id ss).run (inScope [] st) =
      .ok ((),inScope out (write id (headerKey h) st ps tailWrites.names))
  form : ∀ {id st k}, count + 44 ≤ k → Reads id (Capture.stepCx st) ps → Dispatch st →
    Mixed.Names (Capture.stepCx st) tailWrites.names →
      Preservation.Body id "n" (Capture.stepCx st) Γ 14 k ss useX

theorem finish (sites : PrefixSites lo 168 fieldTail) :
    Traversal lo fieldTail tailWrites.types 0 := by
  have bound : lo ≤ 153 := sites.bind.1.span.1
  refine ⟨by omega,?_,fun a _ => tail_frame a (by simp [Nested.Available]),
    fun fuel => tail_form (by omega)⟩
  constructor <;> simp [tailWrites,LocalTail.Writes.thenWrite,Levels.shiftWrites,localResult,returned,
    Syntax.Inside,Mixed.Distinct,List.pairwise_cons,Span.mk.injEq] <;> omega

theorem prepend {count} (test : Condition e ps n) (small : n ≤ 14)
    (start : 89 ≤ lo) (loc : Syntax.Located ⟨lo,168⟩ e)
    (tail : Traversal e.sp.hi ss qs count) :
    Traversal lo (.require e sp :: ss) (qs ++ ps) (count+1) := by
  obtain ⟨lower,len,upper⟩ := Mixed.within loc
  dsimp only at lower upper
  have room := tail.room
  refine ⟨by omega,?_,?_,?_⟩
  · exact (Mixed.join (sp := ⟨lo,181⟩) .flag (Mixed.arith_positions test.tree loc).1 tail.range
      ⟨lower,len,by dsimp; omega⟩ ⟨by dsimp; omega,by dsimp; omega,Nat.le_refl _⟩ (Nat.le_refl _)).2
  · intro s h id st slots self
    obtain ⟨before,after⟩ := slots.split
    have req : (stepStmtAt (99968+28) (.require e sp)).run (inScope [] st) =
        .ok ((),inScope [] (save id (headerKey h) st ps)) := by
      rw [stepStmtAt]
      have run := test.run (d := 99986) before.pushScope self (by omega) (by omega)
      simp only [StateT.run_bind,run,Recording.save_scope]
      rfl
    obtain ⟨out,last⟩ := tail.run after self
    refine ⟨out,?_⟩
    rw [← List.append_nil tailWrites.names,Mixed.write_append]
    unfold Recording.visitEnding at last ⊢
    simp only [List.forIn_cons,StateT.run_bind,req,Recording.ok_bind]
    exact last
  · intro id st k fuel hits dispatch names
    obtain ⟨k,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    obtain ⟨later,first⟩ := List.forall_mem_append.mp hits
    have site : Syntax.Located ⟨89,233⟩ e := by
      obtain ⟨d,p,visit,sub⟩ := loc
      exact ⟨d,p,visit,Syntax.Inside.trans (b := ⟨lo,168⟩) ⟨start,by dsimp; omega,by dsimp; decide⟩ sub⟩
    obtain ⟨_,guard⟩ := test.form (d := 14) (k := k) small (by omega) site first dispatch
    exact .require sp guard (tail.form (by omega) later dispatch names)

/-- The depth bound comes from the source expression check, in the
actual step header's receiver environment. Each guard keeps that scope. -/
theorem derive {input room o} (root : SExpr) (start : 89 ≤ lo)
    (sites : PrefixSites lo 168 (statements gs))
    (scan : walkAt input 14 room [] (statements gs) useX = some o)
    {f : BlockStep} {sizes : List Size} {final : Env × List Size}
    (check : ∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
      ∃ t, expr s true 14 env false (some .bool) e = some t ∧
        out = .yield (env,node [t.size] :: sizes))
    (loop : forIn (statements gs) ([("self",SortTy.state)],sizes) f = some final) :
    2 ≤ room ∧ ∃ ps, Traversal lo (statements gs) ps gs.length := by
  induction gs generalizing lo sizes o with
  | nil =>
    refine ⟨?_,_,finish sites⟩
    match room with
    | 0 | 1 =>
      simp [statements,fieldTail,Levels.shadow,Witness.path,walkAt] at scan
    | _+2 => omega
  | cons g gs ih =>
    rcases g with ⟨c,p⟩
    change PrefixSites lo 168 (.require c p :: statements gs) at sites
    obtain ⟨loc,rest⟩ := sites.check
    change walkAt input 14 room [] (.require c p :: statements gs) useX = some o at scan
    rw [walkAt] at scan
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at scan
    obtain ⟨_,test,_,next,_⟩ := scan
    obtain ⟨_,n,plan⟩ := condition test
    change forIn (.require c p :: statements gs) _ f = some final at loop
    simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at loop
    obtain ⟨_,first,later⟩ := loop
    obtain ⟨t,typed,rfl⟩ := check _ _ _ _ _ first
    have small : n ≤ 14 := (Mixed.arith_bound (s := s) (h := stepHeader [] root)
      (d := 14) (action := false) (want := some .bool) (t := t) plan.tree typed).1
    obtain ⟨left,len,_⟩ := Mixed.within loc
    dsimp only at left
    obtain ⟨space,_,tail⟩ := ih (lo := c.sp.hi) (by omega) rest next later
    exact ⟨space,_,prepend plan small start loc tail⟩

theorem Traversal.trace (plan : Traversal 116 (statements gs) ps gs.length) :
    Trace [] (choice (arms gs)) (siblings ++ ps) tailWrites.names := by
  have last : Mixed.Range ⟨185,230⟩ siblings := by
    constructor <;> simp [siblings,returned,Syntax.Inside,Mixed.Distinct,
      List.pairwise_cons,Span.mk.injEq]
  constructor
  · exact (Mixed.join .number plan.range last (by unfold Syntax.Inside; decide)
      (by unfold Syntax.Inside; decide) (by decide)).2
  · constructor <;> simp [tailWrites,LocalTail.Writes.thenWrite,Levels.shiftWrites,localResult,
      xNames,Syntax.Inside]
  · intro s id st slots
    apply Recording.sibling_block (ss := statements gs) (ps := ps) 99968 slots
    intro t a
    obtain ⟨out,run⟩ := plan.run a rfl
    rw [stepBlockAt]
    change (Check.scope (Recording.visitEnding 168 99968 id (statements gs))).run t = _
    rw [arm_scope]
    unfold inScope at run
    rw [run]
    rfl
  · intro id st hits disp names
    have len := plan.room
    exact sibling_form (ss := statements gs) (ps := ps) hits disp
      (plan.form (by omega) (List.forall_mem_append.mp hits).2 disp names)

variable {src : Source} {os : List (Option Int)}

theorem trace {req : InputFile} {input room} (v : Valid (graphAt req [] (choice (arms gs))) req.key src)
    (shape : (arms gs).mapM (walkAt input 15 room [] []) = some os) :
    2 ≤ room ∧ ∃ ps, Trace [] (choice (arms gs)) (siblings ++ ps) tailWrites.names := by
  have placed := (header_ranges v.2.1 (f := sourceAt req (implementation [] (choice (arms gs)))) rfl).1
    (stepHeader [] (choice (arms gs))) (.tail _ (.head _))
  have ranges := choice_ranges (p := ⟨114,230⟩) (es := arms gs)
    (placed.tail (stmts := []) (b := ⟨112,233⟩) rfl)
  have sites : PrefixSites 116 168 (statements gs) :=
    prefix_sites (p := ⟨116,181⟩) (ss := statements gs) (e := useX) (ranges.1 _ (.head _)).1
  obtain ⟨_,run,_⟩ := choice_size (ss := statements gs) (step_size v).2
  obtain ⟨_,_,_,_,check,loop,_⟩ := statement_loop run
  unfold arms at shape
  rw [List.mapM_cons] at shape
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at shape
  obtain ⟨_,first,_⟩ := shape
  rw [walkAt] at first
  obtain ⟨space,_,plan⟩ := derive (choice (arms gs)) (by decide) sites first check loop
  exact ⟨space,_,plan.trace⟩

open Pipeline.IR (lowerModel ctxOf)
open SpockIR (outs actionProg maxDepth)

/-- No traversal, type-write list, or translation witness is supplied
by the caller. The accepted model retains its original constraint. -/
theorem program {req : InputFile} {N input} (v : Valid (graphAt req [] (choice (arms gs))) req.key src)
    (fits : i64 input = true)
    (shape : (arms gs).mapM (walkAt (some input) 15 (N-1) [] []) = some os) :
    3 ≤ N ∧ ∃ ps t a p, Corresponds (name := req.key) (graphAt req [] (choice (arms gs))) src (siblings ++ ps) t ∧
      t.invNames = ["safe"] ∧ t.model.M = Capture.target a ∧
      NextAt (some input) src (arms gs) os t.model.M N (N-1) ∧
      Equivalent t.model.M (plainTarget a) ∧ lowerModel (plainTarget a) N = some p ∧
      Pipeline.IR.Lowers (plainTarget a) (ctxOf p) ∧
      outs (actionProg (ctxOf p) maxDepth p.model.next [.int input]) = (live os).map event := by
  obtain ⟨space,ps,run⟩ := trace v shape
  exact ⟨by omega,ps,run.receiver_program (N := N) v fits shape (by omega)⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.Receiver
