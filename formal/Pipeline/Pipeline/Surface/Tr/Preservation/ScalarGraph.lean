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

/-- Vary the file and the operand independently. The step sites remain
fixed. The exterior supplies the selected model name. -/
def requestAt (f : FileSites) (k : Int) : Graph :=
  f.exterior.graph (step.threshold 2 f.owner f.methods ⟨112,286⟩
    [bindSite sites.binder sites.stmt (unary k)] (anyAt ⟨155,280⟩ (returns.arms sites 1 2)))

def captured : FileSites := ⟨outside, 42, methods⟩

/-- Only the original sites at k = 1 describe the captured file. -/
def family := requestAt captured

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

variable {f : FileSites} {k : Int} {src : Source}

theorem operand_bounds (v : Valid (requestAt f k) f.exterior.selection.key src) :
    0 ≤ k ∧ i64 k = true ∧ i64 (-k) = true := by
  obtain ⟨_,_,_,_,arg,_⟩ := Returns.inferred (d := f.exterior) (o := f.owner) (h := f.methods)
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

private theorem build {k : Int} (fit : i64 k = true) (neg : i64 (-k) = true)
    {s : Schema} {id st} (hits : Mixed.Reads id (stepCx st) writes)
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
    have folded : negIntLit (Φ := .empty) (Γ := Γ) k = Tm.intLit (-k) := by
      simp [negIntLit, show inI64b k = true from fit, show inI64b (-k) = true from neg]
    rw [← folded]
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
theorem agreement_at (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, ThresholdAgreement 2 f.exterior f.owner f.methods step u z sites.binder sites.stmt
      start (unary k) (returns.arms sites 1 2) marks src t ∧ t.model.M = targetAt (-k) := by
  obtain ⟨t,next,c,label,model,⟨order,eq⟩,resolved⟩ := MethodSites.realize_threshold
    (k := 2) (o := f.owner) (p := f.methods) (d := f.exterior) (traversal_at k) v
    (cert := fun a => OrderedFrom (unary k) src.layout (returns.arms sites 1 2) elabCfg a.a ∧
      MethodSites.thresholdModel 2 a = targetAt (-k)) (build (operand_bounds v).2.1 (operand_bounds v).2.2)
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
theorem window_at (base : ∃ src, Valid (requestAt f 1) f.exterior.selection.key src) (k : Int) :
    (∃ src, Valid (requestAt f k) f.exterior.selection.key src) ↔ 0 ≤ k ∧ k ≤ SpockIR.i64max := by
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
    obtain ⟨src,v⟩ := base
    have wf : wellFormed (requestAt f k) := v.2.1
    have eq : (bounded (requestAt f k) f.exterior.selection.key).isSome = (bounded (requestAt f 1) f.exterior.selection.key).isSome := by
      have items (a : Int) : (step.threshold 2 f.owner f.methods u [bindingAt a] choice).items =
          [f.methods.start.2,(step.header u [bindingAt a] choice).2,f.methods.allowed.2,
            (f.methods.safeAt 2).2] := rfl
      unfold bounded
      rw [wf,show wellFormed (requestAt f 1) = true from v.2.1]
      unfold requestAt
      rw [f.exterior.read_eq,f.exterior.read_eq]
      simp only [Witness.withMethods,read,List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
        List.mapM_cons,List.mapM_nil,Option.bind_some,pure,items,size,Option.isSome_filter,
        Option.any_bind,Function.comp_def,Option.any_some]
      rfl
    obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp (eq.trans (by
      change (bounded (requestAt f 1) f.exterior.selection.key).isSome = true
      rw [bounded_iff.mpr v]; rfl))
    exact ⟨a,bounded_iff.mp hit⟩

theorem window (k : Int) :
    (∃ src, Valid (family k) "demo" src) ↔ 0 ≤ k ∧ k ≤ SpockIR.i64max :=
  window_at (f := captured) valid k

/-- Only source evaluation can erase the unary site. The operand must
succeed before negation and the two additions still check separately. -/
theorem rows_at (v : Valid (requestAt f k) f.exterior.selection.key src) (n : Int) :
    successors src (row "n" n) =
      if i64 (n+1) && i64 (n+1 + -k) then
        if i64 (n+1 + -k + 1) then
          ((if n+1 + -k + 1 < 2 then [1,n+1 + -k,n+1 + -k] else [1,n+1 + -k]).map (row "n"),false)
        else ([1,n+1 + -k].map (row "n"),true)
      else ([],true) := by
  obtain ⟨_,fit,neg⟩ := operand_bounds v
  obtain ⟨_,fields,_,_,_,method⟩ := MethodSites.selection_threshold
    (d := f.exterior) (o := f.owner) (p := f.methods) (m := step) (k := 2) (b := u)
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
theorem stationary_at (v : Valid (requestAt f k) f.exterior.selection.key src)
    (clean : ∀ n, sourceReach src (row "n" n) → expansion (successors src (row "n" n)) ≠ none) :
    k = 1 := by
  obtain ⟨reset,_,_,preds⟩ := MethodSites.threshold_fixed
    (d := f.exterior) (o := f.owner) (h := f.methods) (m := step) (limit := 2)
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
theorem classified (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, ThresholdAgreement 2 f.exterior f.owner f.methods step u z sites.binder sites.stmt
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
      apply a.safety.mpr
      rw [model]
      exact checkLowering_sound Dump.compared Dump.safe_ir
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
theorem descend (v : Valid (requestAt f 2) f.exterior.selection.key src) :
    sourceReach src (row "n" SpockIR.i64min) ∧
    predicate src.layout src.invariant (row "n" SpockIR.i64min) = some true ∧
    successors src (row "n" SpockIR.i64min) = ([],true) := by
  have v2 := v
  unfold requestAt at v2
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
theorem expansions (v : Valid (requestAt f k) f.exterior.selection.key src) (n : Int) :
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
theorem ir_path (v : Valid (requestAt f k) f.exterior.selection.key src) {n : Int}
    (path : sourceReach src (row "n" n)) : IRReach (Dump.Unary.run k) (state n) := by
  have v2 := v
  unfold requestAt at v2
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
theorem classified_ir (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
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

open SpockIR (i64max)

/-- Reflect every constrained IR state, including an origin where the
next expansion fails. Only incoming edges must have collected cleanly. -/
theorem ir_reflect (v : Valid (requestAt f k) f.exterior.selection.key src) {s} (h : IRReach (Dump.Unary.run k) s) :
    ∃ n, s = state n ∧ sourceReach src (row "n" n) := by
  have v2 := v
  unfold requestAt at v2
  obtain ⟨reset,_,_,preds⟩ := MethodSites.threshold_fixed v2
  induction h with
  | init eq mem _ =>
    obtain rfl := Except.ok.inj (eq.symm.trans (Dump.Unary.start k))
    refine ⟨0,List.mem_singleton.mp mem,.init ?_⟩
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
  | step _ eq mem _ ih =>
    obtain ⟨n,rfl,path⟩ := ih
    rcases expansions v n with ⟨ns,clean,done⟩ | ⟨_,_,_,err⟩
    · obtain rfl := Except.ok.inj (eq.symm.trans done)
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
      exact ⟨j,rfl,.step path (.inl ⟨⟨_,clean,List.mem_map_of_mem hj⟩,(preds j).1⟩)⟩
    · rw [err] at eq; contradiction

theorem ir_iff (v : Valid (requestAt f k) f.exterior.selection.key src) (n : Int) :
    IRReach (Dump.Unary.run k) (state n) ↔ sourceReach src (row "n" n) := by
  refine ⟨fun h => ?_,ir_path v⟩
  obtain ⟨j,eq,path⟩ := ir_reflect v h
  have same : n = j := by simpa [state] using eq
  exact same.symm ▸ path

/-- The only raw survivors of a dirty choice occur at zero adjustment
and MAX-1. The initializer can fail too, but leaves no candidates. -/
private theorem dirty (v : Valid (requestAt f k) f.exterior.selection.key src) {n j : Int}
    (err : (successors src (row "n" n)).2 = true)
    (mem : row "n" j ∈ (successors src (row "n" n)).1) :
    k = 0 ∧ n = i64max-1 ∧ (j = 1 ∨ j = i64max) := by
  have lo := (operand_bounds v).1
  rw [rows_at v] at err mem
  split at err
  · rename_i ok
    rw [ite_eq_left ok] at mem
    obtain ⟨first,second⟩ := (Bool.and_eq_true _ _).mp ok
    split at err
    · contradiction
    rename_i miss
    rw [ite_eq_right miss] at mem
    simp [row] at mem
    simp [i64] at first second miss
    unfold i64max
    omega
  · rename_i bad
    rw [ite_eq_right bad] at mem
    cases mem

private theorem upto (v : Valid (requestAt f 0) f.exterior.selection.key src) :
    sourceReach src (row "n" (i64max-1)) ∧ sourceReach src (row "n" 1) := by
  have v2 := v
  unfold requestAt at v2
  obtain ⟨reset,_,_,preds⟩ := MethodSites.threshold_fixed v2
  have path (i : Nat) (lim : (i:Int) < i64max) : sourceReach src (row "n" i) := by
    induction i with
    | zero =>
      apply Reachable.init
      rw [reset]
      exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
    | succ i ih =>
      refine .step (ih (by omega)) (.inl ⟨?_,(preds _).1⟩)
      have a : i64 ((i:Int)+1) = true := by unfold i64max at lim; simp [i64]; omega
      have b : i64 ((i:Int)+1+1) = true := by unfold i64max at lim; simp [i64]; omega
      rw [rows_at v]
      simp [a,b,show ¬ (i:Int)+1+1 < 2 by omega]
      exact ⟨_,rfl,.tail _ (.head _)⟩
  exact ⟨path 9223372036854775806 (by decide),path 1 (by decide)⟩

/-- No clean successor at k = 0 is MAX. Its guard would have checked
MAX + 1, so the evaluator would have refused to collect that list. -/
theorem max_excluded : ¬ IRReach (Dump.Unary.run 0) (state i64max) := by
  intro h
  obtain ⟨src,v⟩ := (window 0).mpr (by decide)
  cases h with
  | init eq mem _ =>
    obtain rfl := Except.ok.inj (eq.symm.trans (Dump.Unary.start 0))
    simp [state,i64max] at mem
  | step path eq mem _ =>
    obtain ⟨n,rfl,_⟩ := ir_reflect v path
    rw [Dump.Unary.successors (by decide) (by decide)] at eq
    repeat' first | contradiction | split at eq
    all_goals
      cases eq
      simp [state,i64max] at mem
      rename_i _ _ ok _
      simp [i64] at ok
      omega

/-- Typed NextC uses raw membership. A step from a failed expansion
can add MAX at k = 0. That state has no raw successor of its own. -/
private theorem typed_cover (v : Valid (requestAt f k) f.exterior.selection.key src) {m : Pipeline.Model}
    (model : m = targetAt (-k))
    (agree : ∀ n, Same "n" (successors src (row "n" n)) (m.evA (targetEnv n) m.next))
    {s} (h : typedReach m s) :
    (∃ n, s = .int n ∧ sourceReach src (row "n" n)) ∨ (k = 0 ∧ s = .int i64max) := by
  have v2 := v
  unfold requestAt at v2
  obtain ⟨reset,_,_,preds⟩ := MethodSites.threshold_fixed v2
  induction h with
  | init init =>
    have mem := init.1
    rw [model] at mem
    change _ ∈ [Val.int 0] at mem
    refine .inl ⟨0,List.mem_singleton.mp mem,.init ?_⟩
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
  | step _ edge ih =>
    rcases edge with next | rfl
    · have mem := next.1
      rcases ih with ⟨n,rfl,path⟩ | ⟨rfl,rfl⟩
      · obtain ⟨ns,rows,vals,_⟩ := agree n
        change _ ∈ (m.evA (targetEnv n) m.next).1 at mem
        rw [vals] at mem
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
        have raw : row "n" j ∈ (successors src (row "n" n)).1 := by
          rw [rows]; exact List.mem_map_of_mem hj
        by_cases bad : (successors src (row "n" n)).2 = true
        · obtain ⟨rfl,_,one | top⟩ := dirty v bad raw
          · exact .inl ⟨1,by rw [one],(upto v).2⟩
          · exact .inr ⟨rfl,by rw [top]⟩
        · exact .inl ⟨j,rfl,.step path (.inl ⟨⟨_,ite_eq_right bad,raw⟩,(preds j).1⟩)⟩
      · obtain ⟨ns,rows,vals,_⟩ := agree i64max
        have nil : successors src (row "n" i64max) = ([],true) := rows_at v _
        rw [nil] at rows
        have empty : ns = [] := by simpa using rows.symm
        change _ ∈ (m.evA (targetEnv i64max) m.next).1 at mem
        rw [vals,empty] at mem
        cases mem
    · exact ih

/-- Sharp boundary for ordinary typed reachability. The extra typed
state is real, even though no complete source or IR edge leads to it. -/
theorem typed_iff (v : Valid (requestAt f k) f.exterior.selection.key src) {t}
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (s : Val) :
    typedReach t.model.M s ↔
      (∃ n, s = .int n ∧ IRReach (Dump.Unary.run k) (state n)) ∨
        (k = 0 ∧ s = .int i64max) := by
  obtain ⟨u,a,model⟩ := agreement_at v
  obtain ⟨_,_,_,_,_,_,_,accepted,_,_,_,agree⟩ := a.accepted
  have equal : t = u := Except.ok.inj (ok.symm.trans accepted)
  subst t
  have forward (n) (path : sourceReach src (row "n" n)) : typedReach u.model.M (.int n) := by
    obtain ⟨j,eq,hit⟩ := a.paths.forward _ path
    have same : n = j := by simpa [row] using eq
    exact same.symm ▸ hit
  constructor
  · intro h
    rcases typed_cover v model agree h with ⟨n,rfl,path⟩ | extra
    · exact .inl ⟨n,rfl,ir_path v path⟩
    · exact .inr extra
  · rintro (⟨n,rfl,h⟩ | ⟨rfl,rfl⟩)
    · exact forward n ((ir_iff v n).mp h)
    · have raw : successors src (row "n" (i64max-1)) = ([1,i64max].map (row "n"),true) :=
        rows_at v _
      refine .step (forward _ (upto v).1) (.inl ⟨?_,by rw [model]; rfl⟩)
      change Val.int i64max ∈ (u.model.M.evA (targetEnv (i64max-1)) u.model.M.next).1
      rw [a.outcome raw]
      exact .tail _ (.head _)

/-- Classify failing origins separately from clean destinations.
Every reachable IR state has both a source row and an accepted typed
state. The extra typed state also fails on expansion. -/
theorem reachable (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
      t.model.M = targetAt (-k) ∧ checkLowering (Dump.Unary.run k) t.model.M = true ∧
      (∀ s, IRReach (Dump.Unary.run k) s ↔
        ∃ n, s = state n ∧ sourceReach src (row "n" n) ∧ typedReach t.model.M (.int n)) ∧
      (∀ n,
        let irFail := IRReach (Dump.Unary.run k) (state n) ∧
          ∃ i, i64 i = false ∧ (Dump.Unary.run k).successors (state n) = .error (Ordered.overflow i)
        (irFail ↔ sourceReach src (row "n" n) ∧ expansion (successors src (row "n" n)) = none) ∧
        ((typedReach t.model.M (.int n) ∧ (t.model.M.evA (targetEnv n) t.model.M.next).2 = true) ↔
          irFail ∨ (k = 0 ∧ n = i64max))) := by
  obtain ⟨t,a,model⟩ := agreement_at v
  obtain ⟨_,_,_,_,_,_,_,ok,_,_,_,agree⟩ := a.accepted
  have pass := Dump.Unary.compared (operand_bounds v).2.1
  refine ⟨t,ok,a.label,model,model.symm ▸ pass,?_,?_⟩
  · intro s
    constructor
    · intro h
      obtain ⟨n,rfl,path⟩ := ir_reflect v h
      exact ⟨n,rfl,path,(typed_iff v ok _).mpr (.inl ⟨n,rfl,h⟩)⟩
    · rintro ⟨n,rfl,path,_⟩
      exact ir_path v path
  · intro n
    obtain ⟨_,_,_,flag⟩ := agree n
    have failed : (∃ i, i64 i = false ∧
        (Dump.Unary.run k).successors (state n) = .error (Ordered.overflow i)) ↔
        expansion (successors src (row "n" n)) = none := by
      rcases expansions v n with ⟨_,clean,done⟩ | ⟨err,fault⟩
      · simp [clean,done]
      · exact ⟨fun _ => err,fun _ => fault⟩
    dsimp only
    rw [failed,ir_iff v,← flag]
    refine ⟨Iff.rfl,?_⟩
    rw [typed_iff v ok]
    constructor
    · rintro ⟨(⟨j,eq,h⟩ | ⟨zero,eq⟩),err⟩
      · cases eq
        exact .inl ⟨(ir_iff v _).mp h,by simp [expansion,err]⟩
      · exact .inr ⟨zero,Val.int.inj eq⟩
    · rintro (⟨path,err⟩ | ⟨rfl,rfl⟩)
      · exact ⟨.inl ⟨n,rfl,ir_path v path⟩,by simpa [expansion] using err⟩
      · exact ⟨.inr ⟨rfl,rfl⟩,congrArg Prod.snd (rows_at v i64max)⟩

/-- Closed counterexample to unrestricted three-way equality. The
origin is shared. Only the typed relation follows the last raw return. -/
theorem zero_boundary :
    ∃ src t, Valid (family 0) "demo" src ∧ accept (family 0) "demo" = .ok t ∧
      sourceReach src (row "n" (i64max-1)) ∧ typedReach t.model.M (.int (i64max-1)) ∧
      IRReach (Dump.Unary.run 0) (state (i64max-1)) ∧
      successors src (row "n" (i64max-1)) = ([1,i64max].map (row "n"),true) ∧
      t.model.M.evA (targetEnv (i64max-1)) t.model.M.next = ([.int 1,.int i64max],true) ∧
      (Dump.Unary.run 0).successors (state (i64max-1)) = .error (Ordered.overflow (i64max+1)) ∧
      typedReach t.model.M (.int i64max) ∧ t.model.M.evA (targetEnv i64max) t.model.M.next = ([],true) ∧
      ¬ sourceReach src (row "n" i64max) ∧ ¬ IRReach (Dump.Unary.run 0) (state i64max) := by
  obtain ⟨src,v⟩ := (window 0).mpr (by decide)
  obtain ⟨t,a,_⟩ := agreement_at v
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := a.accepted
  have raw : successors src (row "n" (i64max-1)) = ([1,i64max].map (row "n"),true) := rows_at v _
  have hit := ir_path v (upto v).1
  have endRows : successors src (row "n" i64max) = ([],true) := rows_at v _
  exact ⟨src,t,v,ok,(upto v).1,(typed_iff v ok _).mpr (.inl ⟨_,rfl,hit⟩),hit,raw,a.outcome raw,
    Dump.Unary.successors (k := 0) (by decide) (by decide) (i64max-1),
    (typed_iff v ok _).mpr (.inr ⟨rfl,rfl⟩),a.outcome (ns := []) endRows,
    fun h => max_excluded (ir_path v h),max_excluded⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
