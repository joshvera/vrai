import Pipeline.Surface.Tr.Preservation.Reuse

/-! # Experimental F0019 / #249, sufficient source and translation budgets

Both consumers build the form from the checker readings and dispatch facts.
They compare each successful translation with the retained action, which
still uses fuel 1000. The bounds are sufficient for these two syntax trees.
The common shift and target uniqueness lemmas serve both consumers.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.NestedExample.Budget
open TypedTLA

-- The checker writes the guard first and visits children in source order.
-- Recorded keys are therefore read back from right to left.
def keys : TypeWrites :=
  ((marksAt (fun _ => 1) (.shift 198 (-1)) ++ marksAt (fun _ => 1) (.shift 178 (-2))) ++
    marksAt (fun _ => 1) (.shift 158 (-1))) ++ (Limit.add 1 1).marks 115

variable {src : Source} {id : Nat} {st : _root_.Surface.Check.St}

-- Field (2,3) and literal (1,1) share the arithmetic residual.
-- Addition costs (1,3) and the return adds (1,6).
theorem shiftedForm (p : Nat) (q : Int) (d k : Nat) (lo : 158 ≤ p) (hi : p ≤ 198)
    (hits : Mixed.Reads id (Capture.stepCx st) (marksAt (fun _ => 1) (.shift p q)))
    (disp : Dispatch st) :
    Body id "n" (Capture.stepCx st) Γ (d+4) (k+12) [] (shiftSite p 1 q) := by
  have base := hits _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  refine .ret _ _ rfl (hits _ (.head _))
    (.op _ true (.field (Δ := Γ) (Witness.ident "n" (p+12)) rfl rfl base) (.lit q ?_) ?_ ?_)
  all_goals apply disp; simp [Syntax.Inside, _root_.Surface.Expr.sp, Witness.field] <;> omega

-- The fixed translation pins a common observation for every source depth.
-- At the same depth, ordered source rows in turn determine the target.
theorem uniqueTarget {x : Raw} {a b : List Val × Bool}
    (ha : Same "n" x a) (hb : Same "n" x b) : a = b := by
  obtain ⟨ns,r,s,f⟩ := ha
  obtain ⟨ms,u,w,g⟩ := hb
  have eq : ns = ms := (List.map_inj_right (f := row "n") (by simp [row])).mp (r.symm.trans u)
  subst ms
  exact Prod.ext (s.trans w.symm) (f.symm.trans g)

-- Inner choice (5,14), test (4,9), require (5,15), block (6,17),
-- outer choice (7,19). Sufficient constructor indices only.
theorem construct (hits : Mixed.Reads id (Capture.stepCx st) keys) (disp : Dispatch st)
    (d k : Nat) (hd : 7 ≤ d) (hk : 19 ≤ k) :
    Body id "n" (Capture.stepCx st) Γ d k [] (choice steps) := by
  obtain ⟨d,rfl⟩ : ∃ a, d = a+7 := ⟨d-7,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+19 := ⟨k-19,by omega⟩
  unfold keys at hits
  obtain ⟨cs,test⟩ := List.forall_mem_append.mp hits
  obtain ⟨later,first⟩ := List.forall_mem_append.mp cs
  obtain ⟨third,second⟩ := List.forall_mem_append.mp later
  have base := test _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have guard : ∃ t, Guard id (Capture.stepCx st) "n" Γ (d+5) (k+13)
      ((Limit.add 1 1).term 115) t := by
    refine ⟨_,.lt _ (.op _ true (.field (Δ := Γ) (Witness.ident "n" 127) rfl rfl base)
      (.lit 1 ?_) ?_ ?_) (.lit 1 ?_) ?_ ?_⟩
    all_goals apply disp; unfold Syntax.Inside; decide
  obtain ⟨_,g⟩ := guard
  refine .any _ steps ?_
  intro x h
  simp only [steps,List.mem_singleton] at h
  subst x
  refine .block _ _ (.require _ g (.any _ children ?_))
  intro y m
  simp only [children,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact shiftedForm 158 (-1) d k (by decide) (by decide) first disp
  · exact shiftedForm 178 (-2) d k (by decide) (by decide) second disp
  · exact shiftedForm 198 (-1) d k (by decide) (by decide) third disp

/-- The traversal still constructs Trace.form internally. Only the checker
projections are consumed here. The model comes from the request pass. -/
theorem budgetBody {req : InputFile} (v : Valid (graphAt req [] (choice steps)) req.key src) :
    ∃ last id t, Front.run (graphAt req [] (choice steps)) req.key = .ok last ∧
      last.stateTy = some (.def_ id) ∧ Recorded id last keys ∧
      Witness.Action.Layout id (Capture.stepCx last) ∧ Layout src.layout id (Capture.stepCx last) "n" ∧
      accept (graphAt req [] (choice steps)) req.key = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src last t ∧ t.model.S = .int ∧
      ∀ d k, 7 ≤ d → 19 ≤ k → Body id "n" (Capture.stepCx last) Γ d k [] (choice steps) := by
  have shape := CheckedBranches.guard (w := fun _ => 1) 115 225 (.add 1 1)
    (.leaf (.shift 158 (-1)) (.leaf (.shift 178 (-2)) (.leaf (.shift 198 (-1)) .nil))) .nil
  have trace : Trace [] (choice steps) keys := checked_traversal shape v
  obtain ⟨last,id,front,state,layout,reads,terms,ty,acc,disp,_,_,_,requests⟩ := trace.front v
  have sel := Witness.select_methods (i := implementation [] (choice steps)) (template v)
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields,⟨layout.plain,?_⟩,rfl⟩
    rw [sel.state]
    exact layout.slot
  obtain ⟨t,full,typed,kept⟩ := requests.retention_iff.mpr terms
  have names : t.invNames = [src.invariant.decl.name.text] := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,names,_⟩ := kept
    exact names
  have int := (Prod.mk.inj (Except.ok.inj ((requests.full_layout full names).1.symm.trans ty))).2
  exact ⟨last,id,t,front,state,reads,layout,l,acc.trans full,typed,kept,int,construct reads.1 disp⟩

def Agrees (s : Schema) (last : _root_.Surface.Check.St) (t : TFull) (d k : Nat) : Prop :=
  ∃ a : Step, blockTr Γ (Capture.stepCx last) k [] (choice steps) = .ok a ∧
    ∀ {ρ η}, RelatedEnv "n" (Capture.stepCx last) ρ η →
      Same "n" (execute s d ρ [] (choice steps)) (evalActionM elabCfg η a.a) ∧
      evalActionM elabCfg η a.a = evalActionM t.model.M.cfg η t.model.M.next

theorem caller {req : InputFile} (v : Valid (graphAt req [] (choice steps)) req.key src) :
    ∃ last id t, Front.run (graphAt req [] (choice steps)) req.key = .ok last ∧ Recorded id last keys ∧
      Layout src.layout id (Capture.stepCx last) "n" ∧ accept (graphAt req [] (choice steps)) req.key = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧
      (∀ e ∈ steps, Body id "n" (Capture.stepCx last) Γ 15 998 [] e) ∧
      ∀ d k, 7 ≤ d → 19 ≤ k →
        Preserves src.layout d k Γ (Capture.stepCx last) "n" [] (choice steps) ∧
        Agrees src.layout last t d k := by
  obtain ⟨last,id,t,front,_,reads,layout,l,acc,typed,kept,ty,forms⟩ := budgetBody v
  refine ⟨last,id,t,front,reads,l,acc,typed,kept,?_,?_⟩
  · cases forms 16 1000 (by decide) (by decide) with
    | any _ _ arms => exact arms
  intro d k hd hk
  have now := (forms d k hd hk).preserves l
  refine ⟨now,?_⟩
  obtain ⟨a,hit,agree⟩ := now
  obtain ⟨b,built,fixed⟩ := (forms d 1000 hd (by decide)).preserves l
  have decl := next_decl (ss := []) (e := choice steps) v
  have picked : stepActOf last .int src.next.resolved Γ true = .ok b := by
    rw [selected_block (st := last) (i := implementation [] (choice steps))
      (ss := []) (e := choice steps) (sp := ⟨112,233⟩) (template v) (by rw [decl]; rfl)
      (by rw [decl]) layout.plain.effects]
    exact built
  refine ⟨a,hit,fun {ρ η} env => ⟨agree env,?_⟩⟩
  obtain ⟨i,n,p,r,_,matchNext,_,_,model,_⟩ := kept
  generalize t.model.S = S at ty i n p r matchNext model
  subst S
  obtain rfl := Except.ok.inj (matchNext.symm.trans picked)
  rw [model]
  exact uniqueTarget (agree env) (fixed env)

open SpockIR (i64min)

def mixedRun (s : Schema) (d : Nat) : Raw :=
  execute s d (receiver "n" (i64min+1)) [] (choice steps)

-- The outer children each reach MIN. Subtracting two in the middle fails.
def mixedRows : Raw := ([i64min,i64min].map (row "n"),true)
def mixedVals : List Val × Bool := ([Val.int i64min,Val.int i64min],true)

def CheckAt (s : Schema) (last : _root_.Surface.Check.St) (t : TFull) (d k : Nat) : Prop :=
  mixedRun s d = mixedRows ∧ ∃ a : Step,
    blockTr Γ (Capture.stepCx last) k [] (choice steps) = .ok a ∧
    evalActionM elabCfg (targetEnv (i64min+1)) a.a = mixedVals ∧
    evalActionM t.model.M.cfg (targetEnv (i64min+1)) t.model.M.next = mixedVals

theorem tested {s last t d k} (a : Agrees s last t d k) (h : mixedRun s d = mixedRows) :
    CheckAt s last t d k := by
  obtain ⟨act,built,agree⟩ := a
  obtain ⟨rel,eq⟩ := agree (RelatedEnv.start "n" (i64min+1) last)
  have want : Same "n" (mixedRun s d) mixedVals := by
    rw [h]
    exact ⟨[i64min,i64min],rfl,rfl,rfl⟩
  have ok := uniqueTarget rel want
  exact ⟨h,act,built,ok,eq.symm.trans ok⟩

theorem mixedControl :
    ∃ src last t, Valid request "demo" src ∧ Front.run request "demo" = .ok last ∧
      accept request "demo" = .ok t ∧ Retains src last t ∧
      CheckAt src.layout last t 7 19 ∧ CheckAt src.layout last t 7 1000 ∧
      CheckAt src.layout last t 16 19 ∧ CheckAt src.layout last t 16 1000 := by
  have parts : (bounded request "demo").map (fun s => [mixedRun s.layout 7,mixedRun s.layout 16]) =
      some [mixedRows,mixedRows] := by decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  have v := bounded_iff.mp bound
  simp only [List.cons.injEq] at hits
  obtain ⟨low,high,_⟩ := hits
  obtain ⟨last,id,t,front,_,_,acc,_,kept,_,proofs⟩ := caller v
  exact ⟨src,last,t,v,front,acc,kept,
    tested (proofs 7 19 (by decide) (by decide)).2 low,
    tested (proofs 7 1000 (by decide) (by decide)).2 low,
    tested (proofs 16 19 (by decide) (by decide)).2 high,
    tested (proofs 16 1000 (by decide) (by decide)).2 high⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.NestedExample.Budget

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.FlatBudget
open TypedTLA
open NestedExample.Budget (shiftedForm uniqueTarget)

def steps := [result 115 7,shiftSite 158 1 (-2),result 178 2,result 188 7,shiftSite 198 1 (-1)]
def request := graph [] (choice steps)
def keys : TypeWrites :=
  (((marksAt (fun _ => 1) (.shift 198 (-1)) ++ returned 188) ++ returned 178) ++
    marksAt (fun _ => 1) (.shift 158 (-2))) ++ returned 115

variable {src : Source} {id : Nat} {st : _root_.Surface.Check.St}

-- The sibling maximum is (4,12), including the two field reads.
-- The outer choice adds (1,2) once, independently of the number of arms.
theorem construct (hits : Mixed.Reads id (Capture.stepCx st) keys) (disp : Dispatch st)
    (d k : Nat) (hd : 5 ≤ d) (hk : 14 ≤ k) :
    Body id "n" (Capture.stepCx st) Γ d k [] (choice steps) := by
  obtain ⟨d,rfl⟩ : ∃ a, d = a+5 := ⟨d-5,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+14 := ⟨k-14,by omega⟩
  unfold keys at hits
  obtain ⟨xs,a⟩ := List.forall_mem_append.mp hits
  obtain ⟨ys,b⟩ := List.forall_mem_append.mp xs
  obtain ⟨zs,c⟩ := List.forall_mem_append.mp ys
  obtain ⟨e,f⟩ := List.forall_mem_append.mp zs
  refine .any _ steps ?_
  intro x h
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact .ret _ _ rfl (a _ (.head _)) (.lit 7 (disp _ (by unfold Syntax.Inside; decide)))
  · exact shiftedForm 158 (-2) d k (by decide) (by decide) b disp
  · exact .ret _ _ rfl (c _ (.head _)) (.lit 2 (disp _ (by unfold Syntax.Inside; decide)))
  · exact .ret _ _ rfl (f _ (.head _)) (.lit 7 (disp _ (by unfold Syntax.Inside; decide)))
  · exact shiftedForm 198 (-1) d k (by decide) (by decide) e disp

-- checked_traversal also constructs its original form internally.
-- Only the checker fields survive here. Reuse.retained_arms will consume
-- our specialization at 16/1000, and its arms at 15/998.
theorem rebuilt {req : InputFile} (v : Valid (graphAt req [] (choice steps)) req.key src) : Trace [] (choice steps) keys := by
  have shape := CheckedBranches.leaf (w := fun _ => 1) (.lit 115 7)
    (.leaf (.shift 158 (-2)) (.leaf (.lit 178 2) (.leaf (.lit 188 7) (.leaf (.shift 198 (-1)) .nil))))
  have checked : Trace [] (choice steps) keys := checked_traversal shape v
  exact ⟨checked.positions,checked.paths,checked.run,fun hits disp _ =>
    construct hits disp 16 1000 (by decide) (by decide)⟩

theorem uniqueSource {x y : Raw} {a : List Val × Bool}
    (hx : Same "n" x a) (hy : Same "n" y a) : x = y := by
  obtain ⟨ns,r,s,f⟩ := hx
  obtain ⟨ms,u,w,g⟩ := hy
  have eq : ns = ms := (List.map_inj_right (f := Val.int) (by simp)).mp (s.symm.trans w)
  subst ms
  exact Prod.ext (r.trans u.symm) (f.trans g.symm)

-- One translated step per k works at every sufficient d. All source
-- observations agree with depth 16 and all target observations agree
-- with the retained action, including duplicates and the error bit.
def Stable (s : Schema) (last : _root_.Surface.Check.St) (t : TFull) : Prop :=
  ∀ k, 14 ≤ k → ∃ a : Step, blockTr Γ (Capture.stepCx last) k [] (choice steps) = .ok a ∧
    ∀ {ρ η}, RelatedEnv "n" (Capture.stepCx last) ρ η →
      evalActionM elabCfg η a.a = evalActionM t.model.M.cfg η t.model.M.next ∧
      ∀ d, 5 ≤ d →
        execute s d ρ [] (choice steps) = execute s 16 ρ [] (choice steps) ∧
        Same "n" (execute s d ρ [] (choice steps)) (evalActionM elabCfg η a.a)

theorem caller {req : InputFile} (v : Valid (graphAt req [] (choice steps)) req.key src) :
    ∃ last id t as, Front.run (graphAt req [] (choice steps)) req.key = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Recorded id last keys ∧ Layout src.layout id (Capture.stepCx last) "n" ∧
      accept (graphAt req [] (choice steps)) req.key = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src last t ∧
      t.model.M.next = .any as ∧ Reuse.Arms src.layout t.model.M.cfg steps as ∧
      (∀ d k, 5 ≤ d → 14 ≤ k → Body id "n" (Capture.stepCx last) Γ d k [] (choice steps)) ∧
      Stable src.layout last t := by
  have trace := rebuilt v
  obtain ⟨last,id,front,state,layout,reads,_,_,_,disp,_⟩ := trace.front v
  obtain ⟨t,as,c,next,arms⟩ := Reuse.retained_arms trace v
  obtain ⟨other,_,run,_,_,_,_,acc,typed,kept,ty,_⟩ := c
  have ident : other = last := Except.ok.inj (run.symm.trans front)
  subst other
  have sel := Witness.select_methods (i := implementation [] (choice steps)) (template v)
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields,⟨layout.plain,?_⟩,rfl⟩
    rw [sel.state]
    exact layout.slot
  have forms := construct reads.1 disp
  refine ⟨last,id,t,as,front,state,reads,l,acc,typed,kept,next,arms,forms,?_⟩
  obtain ⟨b,built,fixed⟩ := (forms 16 1000 (by decide) (by decide)).preserves l
  have decl := next_decl (ss := []) (e := choice steps) v
  have picked : stepActOf last .int src.next.resolved Γ true = .ok b := by
    rw [selected_block (st := last) (i := implementation [] (choice steps))
      (ss := []) (e := choice steps) (sp := ⟨112,233⟩) (template v) (by rw [decl]; rfl)
      (by rw [decl]) layout.plain.effects]
    exact built
  obtain ⟨i,n,p,r,_,matchNext,_,_,model,_⟩ := kept
  generalize t.model.S = S at ty i n p r matchNext model
  subst S
  have chosen : n = b := Except.ok.inj (matchNext.symm.trans picked)
  subst n
  unfold Stable
  rw [model]
  intro k hk
  obtain ⟨a,hit,atK⟩ := (forms 16 k (by decide) hk).preserves l
  refine ⟨a,hit,fun {ρ η} env => ?_⟩
  have eq := uniqueTarget (atK env) (fixed env)
  refine ⟨eq,fun d hd => ?_⟩
  obtain ⟨other,tr,atD⟩ := (forms d 1000 hd (by decide)).preserves l
  have sameStep : other = b := Except.ok.inj (tr.symm.trans built)
  subst other
  refine ⟨uniqueSource (atD env) (fixed env),?_⟩
  rw [eq]
  exact atD env

open SpockIR (i64min)

def lowN : Int := i64min + 1

theorem readRows {x : Raw} {y : List Val × Bool} {ns : List Int} {err : Bool}
    (agree : Same "n" x y) (seen : x = (ns.map (row "n"),err)) :
    y = (ns.map Val.int,err) := by
  apply NestedExample.Budget.uniqueTarget agree
  rw [seen]
  exact ⟨ns,rfl,rfl,rfl⟩

def Sees (s : Schema) (last : _root_.Surface.Check.St) (t : TFull)
    (n : Int) (ns : List Int) (err : Bool) : Prop :=
  (∀ d, 5 ≤ d → execute s d (receiver "n" n) [] (choice steps) = (ns.map (row "n"),err)) ∧
  evalActionM t.model.M.cfg (targetEnv n) t.model.M.next = (ns.map Val.int,err) ∧
  ∀ k, 14 ≤ k → ∃ a : Step,
    blockTr Γ (Capture.stepCx last) k [] (choice steps) = .ok a ∧
    evalActionM elabCfg (targetEnv n) a.a = (ns.map Val.int,err)

theorem observe {s last t n ns err} (h : Stable s last t)
    (seen : execute s 16 (receiver "n" n) [] (choice steps) = (List.map (row "n") ns,err)) :
    Sees s last t n ns err := by
  obtain ⟨_,_,fixed⟩ := h 14 (by decide)
  obtain ⟨eq,depth⟩ := fixed (RelatedEnv.start "n" n last)
  refine ⟨fun d hd => (depth d hd).1.trans seen,
    eq.symm.trans (readRows (depth 16 (by decide)).2 seen),?_⟩
  intro k hk
  obtain ⟨a,built,agree⟩ := h k hk
  exact ⟨a,built,readRows (((agree (RelatedEnv.start "n" n last)).2 16 (by decide)).2) seen⟩

-- Replace just the underflowing arm with an empty choice in the evaluator.
def mutant (as : List TypedTLA.Action) : TypedTLA.Action := .any (as.set 1 (.any []))

theorem control :
    ∃ src last t as, Valid request "demo" src ∧ Front.run request "demo" = .ok last ∧
      accept request "demo" = .ok t ∧ Retains src last t ∧ t.model.M.next = .any as ∧
      Sees src.layout last t lowN [7,2,7,i64min] true ∧
      Sees src.layout last t 0 [7,-2,2,7,-1] false ∧
      evalActionsM t.model.M.cfg (targetEnv lowN) ((as.drop 1).take 1) = ([],true) ∧
      evalActionM t.model.M.cfg (targetEnv lowN) (mutant as) =
        ([.int 7,.int 2,.int 7,.int i64min],false) ∧
      ∀ d, 5 ≤ d → ¬ Same "n" (execute src.layout d (receiver "n" lowN) [] (choice steps))
        (evalActionM t.model.M.cfg (targetEnv lowN) (mutant as)) := by
  have parts : (bounded request "demo").map (fun s =>
      [execute s.layout 16 (receiver "n" lowN) [] (choice steps),
       execute s.layout 16 (receiver "n" 0) [] (choice steps),
       Reuse.segment s.layout lowN (steps.take 1),
       Reuse.segment s.layout lowN ((steps.drop 1).take 1),
       Reuse.segment s.layout lowN (steps.drop 2)]) =
      some [([7,2,7,i64min].map (row "n"),true),([7,-2,2,7,-1].map (row "n"),false),
        ([7].map (row "n"),false),(([] : List Int).map (row "n"),true),
        ([2,7,i64min].map (row "n"),false)] := by decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  have v := bounded_iff.mp bound
  simp only [List.cons.injEq] at hits
  obtain ⟨dirty,clean,pre,mid,post,_⟩ := hits
  obtain ⟨last,id,t,as,front,_,_,_,acc,_,kept,next,arms,_,stable⟩ := caller v
  have mixed := observe stable dirty
  have left := readRows (arms.cuts.2 lowN 1).1 pre
  have right := readRows (arms.cuts.2 lowN 2).2 post
  have bad : evalActionM t.model.M.cfg (targetEnv lowN) (mutant as) =
      ([.int 7,.int 2,.int 7,.int i64min],false) := by
    have len : as.length = 5 := arms.cuts.1
    rcases as with _ | ⟨a,_ | ⟨b,rest⟩⟩
    · contradiction
    · contradiction
    open Pipeline.SymEval in
      simp [evalActionsM_cons,evalActionsM_nil] at left
    simp only [List.drop_succ_cons,List.drop_zero] at right
    open Pipeline.SymEval in
      simp [mutant,List.set,evalActionM_any,evalActionsM_cons,evalActionsM_nil,
        left.1,left.2,right]
  refine ⟨src,last,t,as,v,front,acc,kept,next,mixed,observe stable clean,
    readRows (arms.slice lowN 1 1) mid,bad,?_⟩
  rintro d hd ⟨_,_,_,flag⟩
  rw [mixed.1 d hd,bad] at flag
  contradiction

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.FlatBudget
