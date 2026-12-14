import Pipeline.Surface.Tr.Preservation.ScalarCapture

/-! # Experimental #249, the strict three-arm source capture

Retain every location and the unary negation of 1. The executable test
compares the entire exported graph with this term using Surface's codec.
-/
namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open _root_.Surface BlockAt ChoiceList Pipeline.Lowering

private def outside : Outer :=
  { Outer.standard with
    specSpan := ⟨368,418⟩, behavior := 373
    init := ⟨384,⟨391,394,⟨391,399⟩⟩,⟨384,400⟩⟩
    next := ⟨401,⟨408,411,⟨408,415⟩⟩,⟨401,416⟩⟩
    modelSpan := ⟨419,535⟩, demo := 425, target := 443, targetSpan := ⟨436,452⟩
    constraints := ⟨457,⟨472,475,⟨472,482⟩⟩,⟨457,484⟩⟩, constraintSeq := ⟨471,483⟩
    invariants := ⟨489,⟨503,506,⟨503,510⟩⟩,⟨489,512⟩⟩, invariantSeq := ⟨502,511⟩
    deadlock := 517, flag := ⟨528,532⟩, setting := ⟨517,533⟩ }

private def methods : Surround :=
  { Surround.standard with
    extent := ⟨37,367⟩
    constraint := ⟨⟨291,324⟩,294,302,311,⟨316,324⟩⟩, truth := ⟨318,322⟩
    invariant := ⟨⟨329,365⟩,332,337,346,⟨351,365⟩⟩
    base := ⟨353,357⟩, field := 358, projection := ⟨353,359⟩
    two := ⟨362,363⟩, comparison := ⟨353,363⟩ }

private def step : MethodSites := ⟨⟨89,286⟩,96,101,110⟩

private def sites : ActionSites :=
  ⟨126,⟨122,146⟩,⟨130,134⟩,135,⟨130,136⟩,⟨139,140⟩,⟨130,140⟩,⟨143,145⟩,⟨130,145⟩,
   173,⟨197,245⟩,⟨213,217,224,⟨221,222⟩,⟨217,222⟩,⟨209,223⟩,⟨207,227⟩,
     ⟨230,231⟩,⟨207,231⟩,⟨199,232⟩⟩,233,259⟩

private def returns : Returns :=
  ⟨⟨183,173,177⟩,⟨180,181⟩,⟨243,233,237⟩,240,⟨269,259,263⟩,266⟩

private def unary (k : Int) : SExpr :=
  .mk (.binary .add sites.part (.mk (.unary .neg (.mk (.int k) ⟨144,145⟩)) sites.offset)) sites.total

private def init := unary 1

/-- Vary the operand at the same AST site. Only k = 1 is the captured file. -/
def family (k : Int) : Graph := outside.graph (step.threshold 2 42 methods ⟨112,286⟩
  [bindSite sites.binder sites.stmt (unary k)] (anyAt ⟨155,280⟩ (returns.arms sites 1 2)))

def graph : Graph := family 1

theorem valid : ∃ src, Valid graph "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

/-- The additional unary operand is a source node, even though the
translator returns the same model for both graphs. -/
theorem sizes :
    (bounded graph "demo").map (fun s => (s.size.nodes,s.size.depth)) = some (74,14) ∧
    (bounded input "demo").map (fun s => (s.size.nodes,s.size.depth)) = some (73,14) := by
  decide +kernel

theorem distinct : graph ≠ input := by
  intro h
  have bad := sizes.1
  rw [h,sizes.2] at bad
  contradiction

private abbrev u : Span := ⟨112,286⟩
private abbrev z : Span := ⟨155,280⟩
private abbrev bindingAt (k : Int) := bindSite sites.binder sites.stmt (unary k)
private abbrev binding := bindingAt 1
private abbrev choice := anyAt z (returns.arms sites 1 2)
private abbrev marks := returns.writes sites

/- Negation writes both the outer span and the positive operand.
The intermediate left sum is flattened. -/
private abbrev start : TypeWrites :=
  [(sites.total,.number),(sites.offset,.number),(⟨144,145⟩,.number),
    (sites.one,.number),(sites.projection,.number),(sites.base,.state)]

def writes : TypeWrites := marks.types ++ start

/-- Only the three arms use this placement certificate. The initializer
is checked separately with its own syntax, size and writes. -/
private theorem placement : returns.Within sites step.extent z (-1) 1 2 := by
  refine ⟨⟨16,sites.total,rfl,?_⟩,?_,⟨?_,?_⟩,?_,⟨16,sites.test.cmp,rfl,?_⟩,
    ⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
  all_goals first | decide | unfold Syntax.Inside; decide

variable {k : Int} {src : Source}

theorem operand_bounds (v : Valid (family k) "demo" src) :
    0 ≤ k ∧ i64 k = true ∧ i64 (-k) = true := by
  obtain ⟨_,_,_,_,arg,_⟩ := Returns.inferred (d := outside) (o := 42) (h := methods)
    (m := step) (limit := 2) (u := u) (x := sites.binder) (stmt := sites.stmt)
    (e := unary k) (tail := choice) v
  unfold unary at arg
  obtain ⟨_,depth,_,_,_,rhs,_⟩ := sum_input (.inl rfl) arg
  cases depth with
  | zero => contradiction
  | succ d =>
    rw [expr] at rhs
    change (do guard (0 ≤ k && i64 k && i64 (-k))
               return ⟨.int,node [leaf]⟩ : Option Typed) = _ at rhs
    by_cases ok : (decide (0 ≤ k) && i64 k && i64 (-k)) = true
    · simpa [and_assoc] using ok
    · simp only [guard,ok] at rhs
      contradiction

theorem traversal_at (k : Int) : MethodSites.Traversal step u [bindingAt k] choice writes marks.names := by
  refine ⟨⟨?_,?_⟩,placement.ranges.2,?_⟩
  · unfold Syntax.Inside
    decide +kernel
  · letI : DecidableEq Span := fun a b =>
      decidable_of_iff (a.lo = b.lo ∧ a.hi = b.hi) (by cases a; cases b; simp)
    unfold Mixed.Distinct
    decide
  intro s id st slots
  let h := step.header u [bindingAt k] choice
  have left : Mixed.ArithFlat s h sites.part
      [(sites.one,.number),(sites.projection,.number),(sites.base,.state)] [] 3 :=
    Recording.field_add_flat sites.base sites.projection sites.inner (Witness.ident "n" sites.field)
      rfl slots.fields (by decide) (Mixed.number 1 sites.one)
  have run : Mixed.IntegerRun s h (unary k) start [] 4 :=
    Mixed.longer sites.total (.inl rfl) rfl
      (Mixed.more_flat (op := .add) sites.total (.inl rfl) rfl left
        (Mixed.negative k ⟨144,145⟩ sites.offset))
  exact Returns.bind_choice (p := sites) (z := z) u placement.branches
    (.more _ (.inl rfl) rfl (.pair _ (.inl rfl) rfl (.field .receiver _ _ _) (.lit 1 _))
      (.negative k _ _)) run slots

theorem traversal : MethodSites.Traversal step u [binding] choice writes marks.names :=
  traversal_at 1

open TypedTLA
open Capture (stepCx)

private theorem build {k : Int} (fit : i64 k = true) {s : Schema} {id st} (hits : Mixed.Reads id (stepCx st) writes)
    (disp : MethodSites.DispatchIn step.extent st)
    (names : Mixed.Names (stepCx st) marks.names)
    (layout : Layout s id (stepCx st) "n") :
    ∃ next : Step, blockTr Γ (stepCx st) 1000 [bindingAt k] choice = .ok next ∧
      (∀ n, Same "n" (execute s 16 (receiver "n" n) [bindingAt k] choice)
        (evalActionM elabCfg (targetEnv n) next.a)) ∧
      OrderedFrom (unary k) s (returns.arms sites 1 2) elabCfg next.a ∧
      MethodSites.thresholdModel 2 next = targetAt (-k) := by
  obtain ⟨reads,first⟩ := List.forall_mem_append.mp hits
  have num : Number id (stepCx st) "n" Γ 16 997 (unary k)
      (Tm.add (Tm.add Capture.selfTerm (Tm.intLit 1)) (Tm.intLit (-k))) := by
    refine .op _ true (.op _ true (.field (Witness.ident "n" sites.field) rfl rfl
      (first (sites.base,.state) (by simp [start]))) (.lit 1 ?_) ?_ ?_)
      (.negative k fit ?_) ?_ ?_
    all_goals apply disp; unfold Syntax.Inside; try simp only [Expr.sp]
    all_goals decide
  obtain ⟨a,tr,agree,order⟩ := composeChoice z sites.binder sites.stmt layout num
    (placement.preserves_arms reads disp names layout)
  have eq := Except.ok.inj (tr.symm.trans (translate_adjusted (c := -k) sites returns z reads names layout num))
  subst a
  exact ⟨_,tr,agree,order,rfl⟩

/-- The checker visits both unary sites before the binding. Keep the actual
resolutions and the precise translated model in addition to ordered events. -/
theorem agreement_at (v : Valid (family k) "demo" src) :
    ∃ t, ThresholdAgreement 2 outside 42 methods step u z sites.binder sites.stmt
      start (unary k) (returns.arms sites 1 2) marks src t ∧ t.model.M = targetAt (-k) := by
  obtain ⟨t,next,c,label,model,⟨order,eq⟩,resolved⟩ := MethodSites.realize_threshold
    (k := 2) (o := 42) (p := methods) (d := outside) (traversal_at k) v
    (cert := fun a => OrderedFrom (unary k) src.layout (returns.arms sites 1 2) elabCfg a.a ∧
      MethodSites.thresholdModel 2 a = targetAt (-k)) (build (operand_bounds v).2.1)
  obtain ⟨global,paths,safe⟩ := MethodSites.CorrespondsIn.safety_threshold c v model
  refine ⟨t,⟨resolved,c,?_,global,paths,safe,label,next,model⟩,model.trans eq⟩
  rw [model]
  exact order

/-- The accepted model and all-state agreement use the same graph and
the same actual checker run, including the inner and restored local reads. -/
theorem agreement {src} (v : Valid graph "demo" src) :
    ∃ t, MethodSites.CorrespondsIn step.extent graph src writes t ∧
      t.invNames = ["safe"] ∧ t.model.M = target ∧
      OrderedFrom init src.layout (returns.arms sites 1 2) t.model.M.cfg t.model.M.next ∧
      ReachTransport src t.model.M ∧ (SourceSafe src ↔ Pipeline.SafeC t.model.M) := by
  obtain ⟨t,a,eq⟩ := agreement_at (k := 1) v
  exact ⟨t,a.accepted,a.label,eq,a.ordered,a.paths,a.safety⟩

/-- Close the safety implication on the accepted graph using the
strict decoded tree. The changed tree fails for this same target. -/
theorem checked :
    ∃ src t, Valid graph "demo" src ∧ accept graph "demo" = .ok t ∧ t.invNames = ["safe"] ∧
      checkLowering (Dump.ctx .lt) t.model.M = true ∧ checkLowering (Dump.ctx .le) t.model.M = false ∧
      IRSafe (Dump.ctx .lt) ∧ Pipeline.SafeC t.model.M ∧ SourceSafe src := by
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,c,label,eq,_,_,safety⟩ := agreement v
  obtain ⟨_,_,_,_,_,_,_,accepted,_⟩ := c
  have pass : checkLowering (Dump.ctx .lt) t.model.M = true := by rw [eq]; exact Dump.compared
  have safe := checkLowering_sound pass Dump.safe_ir
  exact ⟨src,t,v,accepted,label,pass,by rw [eq]; exact Dump.refused,Dump.safe_ir,safe,safety.mpr safe⟩

theorem recognized {s} (ok : Dump.recognize s = some .lt) :
    ∃ p c src t, ScalarDemo.Export.decode s = .ok p ∧ SpockIR.Ctx.load p = .ok c ∧
      Valid graph "demo" src ∧ accept graph "demo" = .ok t ∧ t.invNames = ["safe"] ∧
      checkLowering c t.model.M = true ∧ IRSafe c ∧ Pipeline.SafeC t.model.M ∧ SourceSafe src := by
  obtain ⟨src,t,v,a,label,pass,_,rest⟩ := checked
  exact ⟨_,_,src,t,Dump.exact_decode.mp ok,Dump.loaded .lt,v,a,label,pass,rest⟩

/-- The range comes from the independent syntax check, including the
positive operand. A representable result alone would allow -2^63. -/
theorem window (k : Int) :
    (∃ src, Valid (family k) "demo" src) ↔ 0 ≤ k ∧ k ≤ SpockIR.i64max := by
  constructor
  · rintro ⟨_,v⟩
    obtain ⟨lo,fit,_⟩ := operand_bounds v
    exact ⟨lo,(show -9223372036854775808 ≤ k ∧ k ≤ 9223372036854775807 by
      simpa [i64] using fit).2⟩
  · rintro ⟨lo,hi⟩
    have size (s : Schema) (req : Requests) :
        functionSize s req true (step.header u [bindingAt k] choice).2 =
        functionSize s req true (step.header u [bindingAt 1] choice).2 := by
      have same (env : Env) (want : Option SortTy) :
          expr s true 16 env false want (unary k) = expr s true 16 env false want (unary 1) := by
        have neg (w : Option SortTy) :
            expr s true 15 env false w (.mk (.unary .neg (.mk (.int k) ⟨144,145⟩)) sites.offset) =
            expr s true 15 env false w (.mk (.unary .neg (.mk (.int 1) ⟨144,145⟩)) sites.offset) := by
          rw [expr]
          change (do guard (0 ≤ k && i64 k && i64 (-k))
                     return ⟨.int,node [leaf]⟩ : Option Typed) = _
          have ok : (decide (0 ≤ k) && i64 k && i64 (-k)) = true := by
            unfold SpockIR.i64max at hi
            simp [i64]; omega
          rw [ok]
          rfl
        unfold unary
        conv => lhs; rw [expr]
        conv => rhs; rw [expr]
        simp only [neg]
        rfl
      simp only [functionSize,MethodSites.header,Witness.step,Witness.receiver,block,
        bindingAt,bindSite,List.forIn_cons,List.forIn_nil,same]
      rfl
    obtain ⟨src,v⟩ := valid
    have wf : wellFormed (family k) := v.2.1
    have eq : (bounded (family k) "demo").isSome = (bounded (family 1) "demo").isSome := by
      have items (a : Int) : (step.threshold 2 42 methods u [bindingAt a] choice).items =
          [methods.start.2,(step.header u [bindingAt a] choice).2,methods.allowed.2,
            (methods.safeAt 2).2] := rfl
      unfold bounded
      rw [wf,show wellFormed (family 1) = true from v.2.1]
      unfold family
      rw [outside.read_eq,outside.read_eq]
      simp only [Witness.withMethods,read,List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
        List.mapM_cons,List.mapM_nil,Option.bind_some,pure,items,size,Option.isSome_filter,
        Option.any_bind,Function.comp_def,Option.any_some]
      rfl
    obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp (eq.trans (by
      change (bounded graph "demo").isSome = true
      rw [bounded_iff.mpr v]; rfl))
    exact ⟨a,bounded_iff.mp hit⟩

/-- Only source evaluation can erase the unary site. The operand must
succeed before negation and the two additions still check separately. -/
theorem rows_at (v : Valid (family k) "demo" src) (n : Int) :
    successors src (row "n" n) =
      if i64 (n+1) && i64 (n+1 + -k) then
        if i64 (n+1 + -k + 1) then
          ((if n+1 + -k + 1 < 2 then [1,n+1 + -k,n+1 + -k] else [1,n+1 + -k]).map (row "n"),false)
        else ([1,n+1 + -k].map (row "n"),true)
      else ([],true) := by
  obtain ⟨_,fit,neg⟩ := operand_bounds v
  obtain ⟨_,fields,_,_,_,method⟩ := MethodSites.selection_threshold
    (d := outside) (o := 42) (p := methods) (m := step) (k := 2) (b := u)
    (ss := [bindingAt k]) (e := choice) v
  rw [← Returns.execute_adjusted (q := 1) (b := 2) src.layout n neg (by decide) (by decide),
    successors,Preservation.run,method,← fields]
  let layout := src.layout
  have eq : value layout true 16 (receiver "n" n) none (unary k) =
      value layout true 16 (receiver "n" n) none (adjusted (-k)) := by
    have lit (w : Option SortTy) :
        value layout true 15 (receiver "n" n) w
            (.mk (.unary .neg (.mk (.int k) ⟨144,145⟩)) sites.offset) = Preservation.checked (-k) := by
      simp only [value,show Preservation.checked k = some (.scalar (.int k)) by simp [Preservation.checked,fit],
        Option.bind_eq_bind,Option.bind_some]
    unfold unary
    rw [value]
    simp only [lit]
    rfl
  change execute layout 16 (receiver "n" n) [bindAt (unary k)] (choiceOf (pureArms 1 2)) =
    execute layout 16 (receiver "n" n) [bindAt (adjusted (-k))] (choiceOf (pureArms 1 2))
  unfold execute bindAt
  simp only [statements,bindLocal,Option.mapM_none,Option.bind_eq_bind,Option.bind_some,pure,eq]

open ScalarDemo (sourceReach typedReach admitted)

/-- On every complete expansion the restored last arm advances by
1 - k. The fixed Int64 interval forces that stride to vanish. -/
theorem stationary_at (v : Valid (family k) "demo" src)
    (clean : ∀ n, sourceReach src (row "n" n) → expansion (successors src (row "n" n)) ≠ none) :
    k = 1 := by
  obtain ⟨reset,_,_,preds⟩ := MethodSites.threshold_fixed
    (d := outside) (o := 42) (h := methods) (m := step) (limit := 2)
    (b := u) (ss := [bindingAt k]) (e := choice) v
  have zero : 1 + -k = 0 := by
    apply bounded_stride (lo := SpockIR.i64min) (hi := SpockIR.i64max)
      (R := fun n => sourceReach src (row "n" n))
    · apply Reachable.init
      rw [reset]
      exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
    intro n path
    have done := clean n path
    rw [← Int.add_assoc]
    suffices h : admitted src (successors src (row "n" n)) (row "n" (n+1 + -k)) ∧
        i64 (n+1 + -k) = true from
      ⟨.step path (.inl h.1),by simpa [i64,SpockIR.i64min,SpockIR.i64max] using h.2⟩
    rw [rows_at v] at done ⊢
    split at done
    · rename_i hit
      rw [ite_eq_left hit]
      refine ⟨⟨?_,(preds _).1⟩,(Bool.and_eq_true _ _).mp hit |>.2⟩
      split at done
      · rename_i guardOK
        rw [ite_eq_left guardOK]
        split <;> simp [expansion]
      · exact False.elim (done rfl)
    · exact False.elim (done rfl)
  omega

/-- The only safe operand is exactly the captured one. For every other
valid operand some complete path reaches a failing expansion. -/
theorem classified (v : Valid (family k) "demo" src) :
    ∃ t, ThresholdAgreement 2 outside 42 methods step u z sites.binder sites.stmt
        start (unary k) (returns.arms sites 1 2) marks src t ∧ t.model.M = targetAt (-k) ∧
      (SourceSafe src ↔ k = 1) ∧ (Pipeline.SafeC t.model.M ↔ k = 1) ∧
      ((∃ n, sourceReach src (row "n" n) ∧ typedReach t.model.M (.int n) ∧
        expansion (successors src (row "n" n)) = none ∧
        (t.model.M.evA (targetEnv n) t.model.M.next).2 = true) ↔ k ≠ 1) := by
  obtain ⟨t,a,model⟩ := agreement_at v
  have safe : SourceSafe src ↔ k = 1 := by
    constructor
    · intro ok
      apply stationary_at v
      intro n path
      obtain ⟨_,done,_⟩ := (ok _ path).2
      rw [done]; simp
    · rintro rfl
      obtain ⟨_,_,other,_,_,_,_,_,_,ok⟩ := checked
      exact Option.some.inj (other.1.symm.trans v.1) ▸ ok
  refine ⟨t,a,model,safe,a.safety.symm.trans safe,?_⟩
  constructor
  · rintro ⟨n,path,_,err,_⟩ eq
    obtain ⟨_,done,_⟩ := (safe.mpr eq _ path).2
    rw [err] at done
    contradiction
  · intro ne
    have fail : ∃ n, sourceReach src (row "n" n) ∧ expansion (successors src (row "n" n)) = none := by
      apply Classical.byContradiction
      intro no
      exact ne (stationary_at v (fun n path err => no ⟨n,path,err⟩))
    obtain ⟨n,path,err⟩ := fail
    obtain ⟨j,eq,target⟩ := a.paths.forward _ path
    have nj : n = j := by simpa [row] using eq
    subst j
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,same⟩ := a.accepted
    obtain ⟨_,_,_,flag⟩ := same n
    refine ⟨n,path,target,err,?_⟩
    rw [← flag]
    simpa [expansion] using err

/-- A different valid operand changes the two restored values at reset.
Its global failure is not detectable from the clean reset alone. -/
theorem two :
    ∃ src t, Valid (family 2) "demo" src ∧ accept (family 2) "demo" = .ok t ∧
      t.invNames = ["safe"] ∧ successors src (row "n" 0) = ([1,-1,-1].map (row "n"),false) ∧
      t.model.M.evA (targetEnv 0) t.model.M.next = ([1,-1,-1].map Val.int,false) ∧
      ¬ SourceSafe src ∧ ¬ Pipeline.SafeC t.model.M := by
  obtain ⟨src,v⟩ := (window 2).mpr (by decide)
  obtain ⟨t,a,_,s,b,_⟩ := classified v
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := a.accepted
  have rows : successors src (row "n" 0) = ([1,-1,-1].map (row "n"),false) := rows_at v 0
  exact ⟨src,t,v,ok,a.label,rows,a.outcome rows,fun h => (by decide : (2:Int) ≠ 1) (s.mp h),
    fun h => (by decide : (2:Int) ≠ 1) (b.mp h)⟩


/-- The second arm remains enabled throughout the descent. Each source
step uses a complete expansion and an admitted destination. -/
theorem descend (v : Valid (family 2) "demo" src) :
    sourceReach src (row "n" SpockIR.i64min) ∧
    predicate src.layout src.invariant (row "n" SpockIR.i64min) = some true ∧
    successors src (row "n" SpockIR.i64min) = ([],true) := by
  have v2 := v
  unfold family at v2
  obtain ⟨reset,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed v2
  have roweq (n : Int) (lo : SpockIR.i64min < n) (hi : n ≤ 0) :
      successors src (row "n" n) = ([1,n-1,n-1].map (row "n"),false) := by
    rw [rows_at v]
    unfold SpockIR.i64min at lo
    have a : i64 (n+1) = true := by simp [i64]; omega
    have b : i64 (n-1) = true := by simp [i64]; omega
    have d : i64 n = true := by simp [i64]; omega
    simp [a,show n+1 + -2 = n-1 by omega,b,d,show n < 2 by omega]
  have path (i : Nat) (lim : (i:Int) ≤ 9223372036854775808) :
      sourceReach src (row "n" (-(i:Int))) := by
    induction i with
    | zero =>
      apply TypedTLA.Reachable.init
      rw [reset]
      exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
    | succ i ih =>
      refine .step (ih (by omega)) (.inl ⟨?_,(preds _).1⟩)
      rw [roweq _ (by unfold SpockIR.i64min; omega) (by omega),
        show -((i.succ:Nat):Int) = -(i:Int)-1 by omega]
      exact ⟨_,rfl,.tail _ (.head _)⟩
  exact ⟨path 9223372036854775808 (by decide),(preds _).2,rows_at v _⟩

open ScalarDemo.Export (state)

/-- At k = 2 the exact accepted instance matches its loaded IR. The named
invariant holds throughout IR reachability, but the step at MIN underflows.
The source and typed safety failures follow from the independent family
classification. No converse of lowering soundness is needed. -/
theorem underflow :
    ∃ src t, Valid (family 2) "demo" src ∧ accept (family 2) "demo" = .ok t ∧
      t.invNames = ["safe"] ∧ t.model.M = targetAt (-2) ∧
      SpockIR.Ctx.load Dump.Descent.program = .ok Dump.Descent.c ∧
      checkLowering Dump.Descent.c t.model.M = true ∧
      checkLowering (Dump.ctx .lt) t.model.M = false ∧
      sourceReach src (row "n" SpockIR.i64min) ∧ typedReach t.model.M (.int SpockIR.i64min) ∧
      predicate src.layout src.invariant (row "n" SpockIR.i64min) = some true ∧
      successors src (row "n" SpockIR.i64min) = ([],true) ∧
      t.model.M.evA (targetEnv SpockIR.i64min) t.model.M.next = ([],true) ∧
      Dump.Descent.c.prog.model.invariants = [1] ∧
      Dump.Descent.c.prog.fns.toList.map (·.name) = ["S::allowed","S::safe"] ∧
      (∀ v, IRReach Dump.Descent.c v → Dump.Descent.c.predicate 1 v = .ok true) ∧
      IRReach Dump.Descent.c (state SpockIR.i64min) ∧
      Dump.Descent.c.successors (state SpockIR.i64min) =
        .error (.undefined "integer overflow: -9223372036854775809") ∧
      ¬ SourceSafe src ∧ ¬ Pipeline.SafeC t.model.M ∧ ¬ IRSafe Dump.Descent.c := by
  obtain ⟨src,v⟩ := (window 2).mpr (by decide)
  obtain ⟨reach,pred,rows⟩ := descend v
  obtain ⟨t,a,eq,safe,typed,_⟩ := classified v
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := a.accepted
  obtain ⟨j,same,tr⟩ := a.paths.forward _ reach
  have nj : SpockIR.i64min = j := by simpa [row] using same
  subst j
  obtain ⟨_,pass,_,cross⟩ := Dump.Descent.pairs
  have ne : (2:Int) ≠ 1 := by decide
  exact ⟨src,t,v,ok,a.label,eq,Dump.Descent.loaded,eq.symm ▸ pass,eq.symm ▸ cross,
    reach,tr,pred,rows,a.outcome (ns := []) rows,rfl,rfl,fun _ => Dump.Descent.invariant,
    Dump.Descent.hit,Dump.Descent.failed,fun h => ne (safe.mp h),fun h => ne (typed.mp h),
    Dump.Descent.direct⟩


/-- Collection preserves the full ordered list when clean. A source error
corresponds to an actual checked overflow, even with surviving returns. -/
theorem expansions (v : Valid (family k) "demo" src) (n : Int) :
    (∃ ns : List Int, expansion (successors src (row "n" n)) = some (ns.map (row "n")) ∧
      (Dump.Unary.run k).successors (state n) = .ok (ns.map state)) ∨
    (expansion (successors src (row "n" n)) = none ∧
      ∃ i, i64 i = false ∧ (Dump.Unary.run k).successors (state n) = .error (Ordered.overflow i)) := by
  obtain ⟨_,fit,neg⟩ := operand_bounds v
  rw [rows_at v,Dump.Unary.successors fit neg]
  cases a : i64 (n+1)
  · exact .inr ⟨rfl,_,a,rfl⟩
  cases b : i64 (n+1 + -k)
  · exact .inr ⟨rfl,_,b,rfl⟩
  cases d : i64 (n+1 + -k + 1)
  · exact .inr ⟨rfl,_,d,rfl⟩
  exact .inl ⟨if n+1 + -k + 1 < 2 then [1,n+1 + -k,n+1 + -k] else [1,n+1 + -k],rfl,rfl⟩

/-- Only complete source expansions advance the path. The actual IR
constraint admits every destination and source stuttering adds no edge. -/
theorem ir_path (v : Valid (family k) "demo" src) {n : Int}
    (path : sourceReach src (row "n" n)) : IRReach (Dump.Unary.run k) (state n) := by
  have v2 := v
  unfold family at v2
  obtain ⟨reset,_,_,_⟩ := MethodSites.threshold_fixed v2
  suffices cover : ∀ r, sourceReach src r →
      ∃ m, r = row "n" m ∧ IRReach (Dump.Unary.run k) (state m) by
    obtain ⟨m,eq,hit⟩ := cover _ path
    have same : n = m := by simpa [row] using eq
    exact same.symm ▸ hit
  intro r h
  induction h with
  | init init =>
    obtain ⟨⟨rows,done,mem⟩,_⟩ := init
    rw [reset] at done
    obtain rfl := Option.some.inj done.symm
    exact ⟨0,List.mem_singleton.mp mem,.init (Dump.Unary.start k) (.head _) (Dump.Unary.permit _ _)⟩
  | step _ edge ih =>
    rcases edge with next | rfl
    · obtain ⟨m,rfl,hit⟩ := ih
      obtain ⟨⟨rows,done,mem⟩,_⟩ := next
      rcases expansions v m with ⟨ns,clean,eq⟩ | ⟨err,_⟩
      · obtain rfl := Option.some.inj (done.symm.trans clean)
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
        refine ⟨j,rfl,.step hit eq (List.mem_map.mpr ⟨j,hj,rfl⟩) ?_⟩
        rw [SpockIR.Ctx.inModel,Dump.Unary.permit]
        rfl
      · rw [err] at done; contradiction
    · exact ih

/-- Exact classification for the independently valid unary family. The
named invariant alone misses all the expansion failures at k > 1.
Only the k = 1 direction uses a positive IR safety proof. -/
theorem classified_ir (v : Valid (family k) "demo" src) :
    ∃ t, accept (family k) "demo" = .ok t ∧ t.invNames = ["safe"] ∧
      t.model.M = targetAt (-k) ∧
      SpockIR.Ctx.load (Dump.Unary.program k) = .ok (Dump.Unary.run k) ∧
      checkLowering (Dump.Unary.run k) t.model.M = true ∧
      (Dump.Unary.run k).prog.model.invariants = [1] ∧
      (Dump.Unary.run k).prog.fns.toList.map (·.name) = ["S::allowed","S::safe"] ∧
      (SourceSafe src ↔ k = 1) ∧ (Pipeline.SafeC t.model.M ↔ k = 1) ∧
      (IRSafe (Dump.Unary.run k) ↔ k = 1) ∧
      ((∀ s, IRReach (Dump.Unary.run k) s → (Dump.Unary.run k).predicate 1 s = .ok true) ↔ 0 < k) ∧
      ((∃ n i, sourceReach src (row "n" n) ∧ typedReach t.model.M (.int n) ∧
        IRReach (Dump.Unary.run k) (state n) ∧ expansion (successors src (row "n" n)) = none ∧
        (t.model.M.evA (targetEnv n) t.model.M.next).2 = true ∧
        i64 i = false ∧ (Dump.Unary.run k).successors (state n) = .error (Ordered.overflow i)) ↔
          k ≠ 1) := by
  obtain ⟨lo,fit,neg⟩ := operand_bounds v
  obtain ⟨t,a,eq,safe,typed,fail⟩ := classified v
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := a.accepted
  have pass : checkLowering (Dump.Unary.run k) t.model.M = true := eq.symm ▸ Dump.Unary.compared fit
  refine ⟨t,ok,a.label,eq,Dump.Unary.loaded k,pass,rfl,rfl,safe,typed,?_,
    Dump.Unary.invariant lo fit neg,?_⟩
  · constructor
    · exact fun good => typed.mp (checkLowering_sound pass good)
    · rintro rfl
      exact Dump.safe_ir
  · constructor
    · rintro ⟨n,_,path,tr,_,err,flag,_⟩
      exact fail.mp ⟨n,path,tr,err,flag⟩
    · intro ne
      obtain ⟨n,path,tr,err,flag⟩ := fail.mpr ne
      rcases expansions v n with ⟨_,done,_⟩ | ⟨_,i,out,fault⟩
      · rw [err] at done; contradiction
      · exact ⟨n,i,path,tr,ir_path v path,err,flag,out,fault⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
