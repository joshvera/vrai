import Pipeline.Surface.Tr.Preservation.BudgetConsumers

/-! # Experimental F0019, sufficient budgets for guarded scalar choices

A forest prices the enclosing choice. Siblings share the incoming budgets,
and a guard spends fuel before its child choice. An out-of-range label
records an arithmetic error. The bounds concern Body construction, not
the minimum fuel needed by the executable translator.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.ChoiceOutcomes
open SpockIR (i64max)

def gate (n q b : Int) (children : List Int) : List Int :=
  if i64 (n + q) then (if n + q < b then children else []) else [n + q]

inductive Forest : List SExpr → Labels → Nat → Nat → Prop where
  | nil : Forest [] (fun _ => []) 1 3
  | lit {es f d k} (p : Nat) (b : Int) (fits : i64 b = true) (rest : Forest es f d k) :
      Forest (result p b :: es) (fun n => b :: f n) (max 3 d) (max 9 k)
  | shift {es f d k} (p : Nat) (q : Int) (fits : i64 q = true) (rest : Forest es f d k) :
      Forest (shiftSite p 1 q :: es) (fun n => (n + q) :: f n) (max 5 d) (max 14 k)
  | guarded {cs es g f dc kc d k} (p r : Nat) (q b : Int)
      (offset : i64 q = true) (bound : i64 b = true) (nonempty : cs ≠ [])
      (inside : Forest cs g dc kc) (rest : Forest es f d k) :
      Forest (guardedAt p r (.add q b) cs :: es) (fun n => gate n q b (g n) ++ f n)
        (max (max 4 dc + 2) d) (max (max 11 (kc + 1) + 4) k)

def Forms : Prop :=
  ∀ {es f D K} {src : Source}, Forest es f D K → Valid (graph [] (choice es)) "demo" src →
    D ≤ 16 → K ≤ 1000 →
    ∃ ps, CheckedBranches (fun _ => 1) es ps f ∧
      ∀ {id : Nat} {st : _root_.Surface.Check.St}, Recorded id st ps → Dispatch st →
        ∀ d k, D ≤ d → K ≤ k → Body id "n" (Capture.stepCx st) Γ d k [] (choice es)

private def Sites (id : Nat) (st : _root_.Surface.Check.St) (ps : TypeWrites) : Prop :=
  ∀ w ∈ ps, (Capture.stepCx st).tyAtRec (Capture.stepCx st).unit w.1 = some (w.2.ty id) ∧
    bvAt (Capture.stepCx st) w.1 = none

-- Price the enclosing any at (d+1,k+3). Its alternatives share (d,k+1).
private def Rebuild (es : List SExpr) (ps : TypeWrites) (D K : Nat) : Prop :=
  ∀ {id : Nat} {st : _root_.Surface.Check.St}, Sites id st ps →
    ∀ d k, D ≤ d+1 → K ≤ k+3 → ∀ e ∈ es, Body id "n" (Capture.stepCx st) Γ d (k+1) [] e

private theorem addTest {id st p q b} (d k : Nat)
    (test : Sites id st ((Limit.add q b).marks p)) :
    ∃ t, Guard id (Capture.stepCx st) "n" Γ (d+4) (k+9) ((Limit.add q b).term p) t := by
  have rhs := (test _ (.tail _ (.head _))).2
  have sum := (test _ (.tail _ (.tail _ (.head _)))).2
  have lit := (test _ (.tail _ (.tail _ (.tail _ (.head _))))).2
  have field := (test _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).2
  have base := (test _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).1
  exact ⟨_, .lt _ (.op _ true (.field (Δ := Γ) (Witness.ident "n" (p+12)) rfl rfl base)
    (.lit q lit) field lit) (.lit b rhs) sum rhs⟩

/-- Checker writes run backwards in the list. The tail gets the whole sibling
budget, the inner choice spends (2,5) and the strict test spends (2,6). -/
private theorem guardedCons {cs es qs ps dc kc D K} (p r : Nat) (q b : Int)
    (child : Rebuild cs qs dc kc) (sibling : Rebuild es ps D K) :
    Rebuild (guardedAt p r (.add q b) cs :: es) (ps ++ (qs ++ (Limit.add q b).marks p))
      (max (max 4 dc + 2) D) (max (max 11 (kc + 1) + 4) K) := by
  intro id st hits d k hd hk e mem
  unfold Sites at hits
  obtain ⟨later,earlier⟩ := List.forall_mem_append.mp hits
  obtain ⟨sub,test⟩ := List.forall_mem_append.mp earlier
  rcases List.mem_cons.mp mem with rfl | m
  · obtain ⟨d,rfl⟩ : ∃ x, d = x+5 := ⟨d-5,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ x, k = x+12 := ⟨k-12,by omega⟩
    obtain ⟨_,g⟩ := addTest (id := id) (st := st) (p := p) (q := q) (b := b) d k test
    exact .block _ _ (.require _ g (.any _ cs
      (child sub (d+3) (k+7) (by omega) (by omega))))
  · exact sibling later d k (by omega) (by omega) e m

private theorem buildForest {es f D K} (h : Forest es f D K) :
    ∃ ps, CheckedBranches (fun _ => 1) es ps f ∧ Rebuild es ps D K := by
  induction h with
  | nil =>
    refine ⟨[], .nil, ?_⟩
    intro _ _ _ _ _ _ _ _ mem
    exact False.elim (List.not_mem_nil mem)
  | @lit es f D K p b _ _ ih =>
    obtain ⟨ps,shape,rest⟩ := ih
    refine ⟨ps ++ returned p, .leaf (.lit p b) shape, ?_⟩
    intro id st hits d k hd hk e mem
    unfold Sites at hits
    obtain ⟨later,one⟩ := List.forall_mem_append.mp hits
    rcases List.mem_cons.mp mem with rfl | m
    · obtain ⟨d,rfl⟩ : ∃ x, d = x+2 := ⟨d-2,by omega⟩
      obtain ⟨k,rfl⟩ : ∃ x, k = x+6 := ⟨k-6,by omega⟩
      exact .ret _ _ rfl (one _ (.head _)).1 (.lit b (one _ (.tail _ (.head _))).2)
    · exact rest later d k (by omega) (by omega) e m
  | @shift es f D K p q _ _ ih =>
    obtain ⟨ps,shape,rest⟩ := ih
    refine ⟨ps ++ marksAt (fun _ => 1) (.shift p q), .leaf (.shift p q) shape, ?_⟩
    intro id st hits d k hd hk e mem
    unfold Sites at hits
    obtain ⟨later,one⟩ := List.forall_mem_append.mp hits
    rcases List.mem_cons.mp mem with rfl | m
    · obtain ⟨d,rfl⟩ : ∃ x, d = x+4 := ⟨d-4,by omega⟩
      obtain ⟨k,rfl⟩ : ∃ x, k = x+11 := ⟨k-11,by omega⟩
      have lit := (one _ (.tail _ (.tail _ (.head _)))).2
      have field := (one _ (.tail _ (.tail _ (.tail _ (.head _))))).2
      have base := (one _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).1
      exact .ret _ _ rfl (one _ (.head _)).1
        (.op _ true (.field (Δ := Γ) (Witness.ident "n" (p+12)) rfl rfl base) (.lit q lit) field lit)
    · exact rest later d k (by omega) (by omega) e m
  | @guarded cs es g f dc kc D K p r q b _ _ _ _ _ inner tail =>
    obtain ⟨qs,left,child⟩ := inner
    obtain ⟨ps,right,rest⟩ := tail
    refine ⟨ps ++ (qs ++ (Limit.add q b).marks p), ?_, guardedCons p r q b child rest⟩
    have eq : (fun n => gate n q b (g n) ++ f n) =
        (fun n => (Limit.add q b).choose n (g n) ++ f n) := by
      funext n
      by_cases fit : i64 (n+q) = true <;> by_cases lt : n+q < b <;>
        simp [gate, Limit.choose, Limit.status, Limit.sum, Gated.select, fit, lt]
    rw [eq]
    exact .guard p r (.add q b) left right

/-- The sole placement input comes from independent validity of the root.
Only the positions projection of checked_traversal is needed. -/
theorem forestLift : Forms := by
  intro es f D K src h v _ _
  obtain ⟨ps,shape,rebuild⟩ := buildForest h
  have ranges := (checked_traversal shape v).positions
  refine ⟨ps,shape,?_⟩
  intro id st recorded dispatch d k hd hk
  have sites : Sites id st ps :=
    fun w m => ⟨recorded.1 w m, dispatch _ (ranges.inside w m)⟩
  have lower : 1 ≤ D ∧ 3 ≤ K := by cases h <;> omega
  obtain ⟨d,rfl⟩ : ∃ x, d = x+1 := ⟨d-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ x, k = x+3 := ⟨k-3,by omega⟩
  exact .any _ es (rebuild sites d k hd hk)

-- At MAX-1 the false guard masks a child overflow. At MAX it fails before
-- visiting that child. In both cases the two literal siblings still run.
def liftSteps :=
  [guardedAt 115 180 (.add 1 1) [shiftSite 158 1 2], result 185 7, result 206 7]

private theorem liftShape :
    Forest liftSteps (fun n => gate n 1 1 [n+2] ++ [7,7]) 7 19 := by
  have child := Forest.shift 158 2 (by decide) .nil
  have rest := Forest.lit 185 7 (by decide) (.lit 206 7 (by decide) .nil)
  exact Forest.guarded 115 180 1 1 (by decide) (by decide) (by simp) child rest

private theorem fieldCost {id cx d k op p rhs sp t}
    (num : Number id cx "n" Γ d k (.mk (.binary op (Witness.field p) rhs) sp) t) :
    3 ≤ d ∧ 6 ≤ k := by
  cases num with
  | op _ _ lhs _ _ _ =>
    cases lhs with
    | field => omega

-- Invert the constructors at the common sibling budget. The guard and its
-- nested choice impose separate lower bounds, even if the guard is false.
private theorem armCosts {es f D K} (forest : Forest es f D K) {id : Nat} {cx : Cx} :
    ∀ d k : Nat, (∀ a ∈ es, Body id "n" cx Γ d (k+1) [] a) →
      D ≤ d+1 ∧ K ≤ k+3 := by
  induction forest with
  | nil => intro d k _; omega
  | lit p b _ _ ih =>
    intro d k arms
    have rest := ih d k (fun a m => arms a (.tail _ m))
    cases arms _ (.head _) with
    | ret _ _ _ _ num =>
      cases num with
      | lit => omega
  | shift p q _ _ ih =>
    intro d k arms
    have rest := ih d k (fun a m => arms a (.tail _ m))
    cases arms _ (.head _) with
    | ret _ _ _ _ num =>
      have cost := fieldCost num
      omega
  | guarded p r q b _ _ _ _ _ child sibling =>
    intro d k arms
    have rest := sibling d k (fun a m => arms a (.tail _ m))
    cases arms _ (.head _) with
    | block _ _ body =>
      cases body with
      | require _ test tail =>
        cases tail with
        | any _ _ inside =>
          have nested := child _ _ inside
          cases test with
          | lt _ sum _ _ _ =>
            have cost := fieldCost sum
            omega

private theorem forestMinimum {es f D K} (forest : Forest es f D K) {id cx d k}
    (body : Body id "n" cx Γ d k [] (choice es)) : D ≤ d ∧ K ≤ k := by
  cases body with
  | any _ _ arms => exact armCosts forest _ _ arms

/-- The source and translation budgets of the retained request suffice.
The existing traversal supplies the fixed form without any budget premise. -/
theorem forestFits {es f D K} {src : Source} (forest : Forest es f D K)
    (v : Valid (graph [] (choice es)) "demo" src) : D ≤ 16 ∧ K ≤ 1000 := by
  obtain ⟨ps,shape,_⟩ := buildForest forest
  have trace := checked_traversal shape v
  obtain ⟨last,id,_,_,_,reads,_,_,_,dispatch,locals,_⟩ := trace.front v
  exact forestMinimum forest (trace.form reads.1 dispatch locals)

theorem forestControl :
    ∃ src st id, Valid (graph [] (choice liftSteps)) "demo" src ∧
      Front.run (graph [] (choice liftSteps)) "demo" = .ok st ∧
      st.stateTy = some (.def_ id) ∧
      Body id "n" (Capture.stepCx st) Γ 7 19 [] (choice liftSteps) ∧
      ¬ Body id "n" (Capture.stepCx st) Γ 6 19 [] (choice liftSteps) ∧
      ¬ Body id "n" (Capture.stepCx st) Γ 7 18 [] (choice liftSteps) ∧
      i64 (i64max-1+2) = false ∧
      successors src (row "n" (-1)) = ([1,7,7].map (row "n"),false) ∧
      successors src (row "n" (i64max-1)) = ([7,7].map (row "n"),false) ∧
      successors src (row "n" i64max) = ([7,7].map (row "n"),true) := by
  have parts : (bounded (graph [] (choice liftSteps)) "demo").map (fun s =>
      [successors s (row "n" (-1)), successors s (row "n" (i64max-1)), successors s (row "n" i64max)]) =
      some [([1,7,7].map (row "n"),false),([7,7].map (row "n"),false),
        ([7,7].map (row "n"),true)] := by decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  simp only [List.cons.injEq] at hits
  obtain ⟨active,masked,failed,_⟩ := hits
  have v := bounded_iff.mp bound
  obtain ⟨ps,shape,build⟩ := forestLift liftShape v (by decide) (by decide)
  obtain ⟨st,id,front,state,_,recorded,_,_,_,dispatch,_⟩ := (checked_traversal shape v).front v
  exact ⟨src,st,id,v,front,state,build recorded dispatch 7 19 (by decide) (by decide),
    fun h => (by decide : ¬ 7 ≤ 6) (forestMinimum liftShape h).1,
    fun h => (by decide : ¬ 19 ≤ 18) (forestMinimum liftShape h).2, by decide, active, masked, failed⟩

open TypedTLA

/-- A single set of checker records works for every sufficient budget pair.
For each translation fuel the same action works at every sufficient source
depth, with the ordered rows and error bit of the retained step. -/
theorem forestPreserves (supply : Forms) {es f D K} {src : Source}
    (forest : Forest es f D K) (v : Valid (graph [] (choice es)) "demo" src)
    (depth : D ≤ 16) (fuel : K ≤ 1000) :
    ∃ ps last id t, CheckedBranches (fun _ => 1) es ps f ∧
      Front.run (graph [] (choice es)) "demo" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Recorded id last ps ∧ Dispatch last ∧ Layout src.layout id (Capture.stepCx last) "n" ∧
      accept (graph [] (choice es)) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src last t ∧ t.model.S = .int ∧
      (∀ d k, D ≤ d → K ≤ k →
        Body id "n" (Capture.stepCx last) Γ d k [] (choice es) ∧
        Preserves src.layout d k Γ (Capture.stepCx last) "n" [] (choice es)) ∧
      ∀ k, K ≤ k → ∃ a : Step, blockTr Γ (Capture.stepCx last) k [] (choice es) = .ok a ∧
        ∀ n : Int, evalActionM elabCfg (targetEnv n) a.a = t.model.M.evA (targetEnv n) t.model.M.next ∧
          ∀ d, D ≤ d →
            execute src.layout d (receiver "n" n) [] (choice es) = successors src (row "n" n) ∧
            Same "n" (execute src.layout d (receiver "n" n) [] (choice es))
              (evalActionM elabCfg (targetEnv n) a.a) := by
  obtain ⟨ps,shape,build⟩ := supply forest v depth fuel
  have trace := checked_traversal shape v
  obtain ⟨last,id,front,state,layout,reads,_,_,_,disp,_⟩ := trace.front v
  obtain ⟨t,c⟩ := trace.accepted v
  obtain ⟨other,_,run,_,_,_,_,acc,typed,kept,ty,retained⟩ := c
  have ident : other = last := Except.ok.inj (run.symm.trans front)
  subst other
  have sel := Witness.select_methods (i := implementation [] (choice es)) v
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields,⟨layout.plain,?_⟩,rfl⟩
    rw [sel.state]
    exact layout.slot
  have forms := build reads disp
  refine ⟨ps,last,id,t,shape,front,state,reads,disp,l,acc,typed,kept,ty,?_,?_⟩
  · intro d k hd hk
    have form := forms d k hd hk
    exact ⟨form,form.preserves l⟩
  intro k hk
  obtain ⟨a,hit,atK⟩ := (forms 16 k depth hk).preserves l
  refine ⟨a,hit,?_⟩
  intro n
  have env := RelatedEnv.start "n" n last
  have fixed := atK env
  rw [← selected_execute (ss := []) (e := choice es) v n] at fixed
  refine ⟨NestedExample.Budget.uniqueTarget fixed (retained n),?_⟩
  intro d hd
  obtain ⟨b,tr,atD⟩ := (forms d k hd hk).preserves l
  have eq : b = a := Except.ok.inj (tr.symm.trans hit)
  subst b
  exact ⟨FlatBudget.uniqueSource (atD env) fixed,atD env⟩

/-- One checker run and accepted model for all sufficient budget pairs. -/
theorem forestJoint {es f D K} {src : Source}
    (forest : Forest es f D K) (v : Valid (graph [] (choice es)) "demo" src)
    (depth : D ≤ 16) (fuel : K ≤ 1000) :
    ∃ ps last id t, CheckedBranches (fun _ => 1) es ps f ∧
      Front.run (graph [] (choice es)) "demo" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Recorded id last ps ∧ Dispatch last ∧ Layout src.layout id (Capture.stepCx last) "n" ∧
      accept (graph [] (choice es)) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src last t ∧ t.model.S = .int ∧
      (∀ d k, D ≤ d → K ≤ k →
        Body id "n" (Capture.stepCx last) Γ d k [] (choice es) ∧
        Preserves src.layout d k Γ (Capture.stepCx last) "n" [] (choice es)) ∧
      ∀ k, K ≤ k → ∃ a : Step, blockTr Γ (Capture.stepCx last) k [] (choice es) = .ok a ∧
        ∀ n : Int, evalActionM elabCfg (targetEnv n) a.a = t.model.M.evA (targetEnv n) t.model.M.next ∧
          ∀ d, D ≤ d →
            execute src.layout d (receiver "n" n) [] (choice es) = successors src (row "n" n) ∧
            Same "n" (execute src.layout d (receiver "n" n) [] (choice es))
              (evalActionM elabCfg (targetEnv n) a.a) :=
  forestPreserves forestLift forest v depth fuel

/-- Independent validity and the indexed syntax alone give the retained
model and preservation at every sufficient pair. The converse bounds
are exact for Body, not a minimum fuel claim about blockTr. -/
theorem forestAll {es f D K} {src : Source}
    (forest : Forest es f D K) (v : Valid (graph [] (choice es)) "demo" src) :
    ∃ ps last id t, CheckedBranches (fun _ => 1) es ps f ∧
      Front.run (graph [] (choice es)) "demo" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Recorded id last ps ∧ Dispatch last ∧ Layout src.layout id (Capture.stepCx last) "n" ∧
      accept (graph [] (choice es)) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src last t ∧ t.model.S = .int ∧
      (∀ d k, Body id "n" (Capture.stepCx last) Γ d k [] (choice es) ↔ D ≤ d ∧ K ≤ k) ∧
      (∀ d k, D ≤ d → K ≤ k →
        Preserves src.layout d k Γ (Capture.stepCx last) "n" [] (choice es)) ∧
      ∀ k, K ≤ k → ∃ a : Step, blockTr Γ (Capture.stepCx last) k [] (choice es) = .ok a ∧
        ∀ n : Int, evalActionM elabCfg (targetEnv n) a.a = t.model.M.evA (targetEnv n) t.model.M.next ∧
          ∀ d, D ≤ d →
            execute src.layout d (receiver "n" n) [] (choice es) = successors src (row "n" n) ∧
            Same "n" (execute src.layout d (receiver "n" n) [] (choice es))
              (evalActionM elabCfg (targetEnv n) a.a) := by
  obtain ⟨depth,fuel⟩ := forestFits forest v
  obtain ⟨ps,last,id,t,shape,front,state,reads,disp,layout,acc,typed,kept,ty,forms,stable⟩ :=
    forestJoint forest v depth fuel
  refine ⟨ps,last,id,t,shape,front,state,reads,disp,layout,acc,typed,kept,ty,?_,?_,stable⟩
  · intro d k
    exact ⟨fun h => forestMinimum forest h,fun h => (forms d k h.1 h.2).1⟩
  · exact fun d k hd hk => (forms d k hd hk).2

/-- For a valid root, the unindexed syntax describes exactly the indexed
forests. In particular, the caller need not provide the label function,
the costs, literal range proofs or proofs that the child lists are nonempty. -/
theorem forestSyntax {es} {src : Source} (v : Valid (graph [] (choice es)) "demo" src) :
    AddChoices (fun _ => 1) es ↔ ∃ f D K, Forest es f D K := by
  constructor
  · intro shape
    refine shape.induct_valid (P := fun xs => ∃ f D K, Forest xs f D K) v
      ⟨_,_,_,Forest.nil⟩ ?_ ?_
    · intro xs a fit rest
      obtain ⟨_,_,_,tail⟩ := rest
      cases a with
      | lit p b => exact ⟨_,_,_,Forest.lit p b fit tail⟩
      | shift p q => exact ⟨_,_,_,Forest.shift p q fit tail⟩
    · intro ys xs p r q b offset bound nonempty inside rest
      obtain ⟨_,_,_,child⟩ := inside
      obtain ⟨_,_,_,tail⟩ := rest
      exact ⟨_,_,_,Forest.guarded p r q b offset bound nonempty child tail⟩
  · rintro ⟨f,D,K,forest⟩
    clear v
    induction forest with
    | nil => exact .nil
    | lit p b _ _ ih => exact .leaf (.lit p b) ih
    | shift p q _ _ ih => exact .leaf (.shift p q) ih
    | guarded p r q b _ _ _ _ _ child tail => exact .guard p r q b child tail

/-- Transfer the three source observations from forestControl to one action
per fuel. The false guard masks an overflowing child, while guard overflow
keeps both equal siblings and sets the error bit. -/
theorem forestJointControl :
    ∃ src last t, Valid (graph [] (choice liftSteps)) "demo" src ∧
      Front.run (graph [] (choice liftSteps)) "demo" = .ok last ∧
      accept (graph [] (choice liftSteps)) "demo" = .ok t ∧ Retains src last t ∧
      ∀ k, 19 ≤ k → ∃ a : Step,
        blockTr Γ (Capture.stepCx last) k [] (choice liftSteps) = .ok a ∧
        evalActionM elabCfg (targetEnv (-1)) a.a = ([.int 1,.int 7,.int 7],false) ∧
        evalActionM elabCfg (targetEnv (i64max-1)) a.a = ([.int 7,.int 7],false) ∧
        evalActionM elabCfg (targetEnv i64max) a.a = ([.int 7,.int 7],true) ∧
        ∀ n : Int, evalActionM elabCfg (targetEnv n) a.a = t.model.M.evA (targetEnv n) t.model.M.next := by
  obtain ⟨src,_,_,v,_,_,_,_,_,_,active,masked,failed⟩ := forestControl
  obtain ⟨_,last,_,t,_,front,_,_,_,_,acc,_,kept,_,_,_,stable⟩ :=
    forestAll liftShape v
  refine ⟨src,last,t,v,front,acc,kept,?_⟩
  intro k hk
  obtain ⟨a,hit,agree⟩ := stable k hk
  have see (n : Int) (ns : List Int) (err : Bool)
      (seen : successors src (row "n" n) = (ns.map (row "n"),err)) :
      evalActionM elabCfg (targetEnv n) a.a = (ns.map Val.int,err) := by
    obtain ⟨orig,rel⟩ := (agree n).2 7 (by decide)
    exact FlatBudget.readRows rel (orig.trans seen)
  exact ⟨a,hit,see (-1) [1,7,7] false active,see (i64max-1) [7,7] false masked,
    see i64max [7,7] true failed,fun n => (agree n).1⟩

-- At MAX-1 the child overflows. At MAX the strict test masks it.
-- The two equal siblings occupy separate sites and must both survive.
def sampleArms :=
  [guardedAt 115 180 (.add (-i64max) 0) [shiftSite 158 1 2],result 185 7,result 206 7]

example :
    ∃ src, Valid (graph [] (choice sampleArms)) "demo" src ∧
      Forest sampleArms (fun n => gate n (-i64max) 0 [n+2] ++ [7,7]) 7 19 ∧
      execute src.layout 7 (receiver "n" (i64max-1)) [] (choice sampleArms) =
        ([7,7].map (row "n"),true) ∧
      execute src.layout 7 (receiver "n" i64max) [] (choice sampleArms) =
        ([7,7].map (row "n"),false) ∧
      execute src.layout 7 (receiver "n" 0) [] (choice sampleArms) =
        ([2,7,7].map (row "n"),false) ∧
      (∃ last t, ∃ a : Step,
        Front.run (graph [] (choice sampleArms)) "demo" = .ok last ∧
        accept (graph [] (choice sampleArms)) "demo" = .ok t ∧
        blockTr Γ (Capture.stepCx last) 19 [] (choice sampleArms) = .ok a ∧
        evalActionM elabCfg (targetEnv (i64max-1)) a.a = ([.int 7,.int 7],true) ∧
        evalActionM elabCfg (targetEnv i64max) a.a = ([.int 7,.int 7],false) ∧
        evalActionM elabCfg (targetEnv 0) a.a = ([.int 2,.int 7,.int 7],false) ∧
        t.model.M.evA (targetEnv (i64max-1)) t.model.M.next = ([.int 7,.int 7],true) ∧
        t.model.M.evA (targetEnv i64max) t.model.M.next = ([.int 7,.int 7],false) ∧
        t.model.M.evA (targetEnv 0) t.model.M.next = ([.int 2,.int 7,.int 7],false)) := by
  have child := Forest.shift 158 2 (by decide) .nil
  have rest := Forest.lit 185 7 (by decide) (.lit 206 7 (by decide) .nil)
  have shape : Forest sampleArms (fun n => gate n (-i64max) 0 [n+2] ++ [7,7]) 7 19 :=
    Forest.guarded (cs := [shiftSite 158 1 2]) 115 180 (-i64max) 0
      (by decide) (by decide) (by simp) child rest
  have parts : (bounded (graph [] (choice sampleArms)) "demo").map (fun s =>
      [execute s.layout 7 (receiver "n" (i64max-1)) [] (choice sampleArms),
       execute s.layout 7 (receiver "n" i64max) [] (choice sampleArms),
       execute s.layout 7 (receiver "n" 0) [] (choice sampleArms)]) =
      some [([7,7].map (row "n"),true),([7,7].map (row "n"),false),
        ([2,7,7].map (row "n"),false)] := by decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  have v := bounded_iff.mp bound
  simp only [List.cons.injEq] at hits
  obtain ⟨active,masked,normal,_⟩ := hits
  refine ⟨src,v,shape,active,masked,normal,?_⟩
  obtain ⟨_,last,_,t,_,front,_,_,_,_,acc,_,_,_,_,_,stable⟩ :=
    forestAll shape v
  obtain ⟨a,hit,agree⟩ := stable 19 (by decide)
  obtain ⟨eqA,runA⟩ := agree (i64max-1)
  obtain ⟨eqM,runM⟩ := agree i64max
  obtain ⟨eqN,runN⟩ := agree 0
  have aRows := FlatBudget.readRows (runA 7 (by decide)).2 active
  have mRows := FlatBudget.readRows (runM 7 (by decide)).2 masked
  have nRows := FlatBudget.readRows (runN 7 (by decide)).2 normal
  exact ⟨last,t,a,front,acc,hit,aRows,mRows,nRows,
    eqA.symm.trans aRows,eqM.symm.trans mRows,eqN.symm.trans nRows⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.ChoiceOutcomes
