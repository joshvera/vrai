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

private def init : SExpr :=
  .mk (.binary .add sites.part (.mk (.unary .neg (.mk (.int 1) ⟨144,145⟩)) sites.offset)) sites.total

def graph : Graph := outside.graph (step.threshold 2 42 methods ⟨112,286⟩
  [bindSite sites.binder sites.stmt init] (anyAt ⟨155,280⟩ (returns.arms sites 1 2)))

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
private abbrev binding := bindSite sites.binder sites.stmt init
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

theorem traversal : MethodSites.Traversal step u [binding] choice writes marks.names := by
  refine ⟨⟨?_,?_⟩,placement.ranges.2,?_⟩
  · unfold Syntax.Inside
    decide +kernel
  · letI : DecidableEq Span := fun a b =>
      decidable_of_iff (a.lo = b.lo ∧ a.hi = b.hi) (by cases a; cases b; simp)
    unfold Mixed.Distinct
    decide
  intro s id st slots
  let h := step.header u [binding] choice
  have left : Mixed.ArithFlat s h sites.part
      [(sites.one,.number),(sites.projection,.number),(sites.base,.state)] [] 3 :=
    Recording.field_add_flat sites.base sites.projection sites.inner (Witness.ident "n" sites.field)
      rfl slots.fields (by decide) (Mixed.number 1 sites.one)
  have run : Mixed.IntegerRun s h init start [] 4 :=
    Mixed.longer sites.total (.inl rfl) rfl
      (Mixed.more_flat (op := .add) sites.total (.inl rfl) rfl left
        (Mixed.negative 1 ⟨144,145⟩ sites.offset))
  exact Returns.bind_choice (p := sites) (z := z) u placement.branches
    (.more _ (.inl rfl) rfl (.pair _ (.inl rfl) rfl (.field .receiver _ _ _) (.lit 1 _))
      (.negative 1 _ _)) run slots

open TypedTLA
open Capture (stepCx)

private theorem build {s : Schema} {id st} (hits : Mixed.Reads id (stepCx st) writes)
    (disp : MethodSites.DispatchIn step.extent st)
    (names : Mixed.Names (stepCx st) marks.names)
    (layout : Layout s id (stepCx st) "n") :
    ∃ next : Step, blockTr Γ (stepCx st) 1000 [binding] choice = .ok next ∧
      (∀ n, Same "n" (execute s 16 (receiver "n" n) [binding] choice)
        (evalActionM elabCfg (targetEnv n) next.a)) ∧
      OrderedFrom init s (returns.arms sites 1 2) elabCfg next.a ∧
      MethodSites.thresholdModel 2 next = target := by
  obtain ⟨reads,first⟩ := List.forall_mem_append.mp hits
  have num : Number id (stepCx st) "n" Γ 16 997 init
      (Tm.add (Tm.add Capture.selfTerm (Tm.intLit 1)) (Tm.intLit (-1))) := by
    refine .op _ true (.op _ true (.field (Witness.ident "n" sites.field) rfl rfl
      (first (sites.base,.state) (by simp [start]))) (.lit 1 ?_) ?_ ?_)
      (.negative 1 (by decide) ?_) ?_ ?_
    all_goals apply disp; unfold Syntax.Inside; decide
  obtain ⟨a,tr,agree,order⟩ := composeChoice z sites.binder sites.stmt layout num
    (placement.preserves_arms reads disp names layout)
  have eq := Except.ok.inj (tr.symm.trans (translate_choice sites returns z reads names layout num))
  subst a
  exact ⟨_,tr,agree,order,rfl⟩

/-- The accepted model and all-state agreement use the same graph and
the same actual checker run, including the inner and restored local reads. -/
theorem agreement {src} (v : Valid graph "demo" src) :
    ∃ t, MethodSites.CorrespondsIn step.extent graph src writes t ∧
      t.invNames = ["safe"] ∧ t.model.M = target ∧
      OrderedFrom init src.layout (returns.arms sites 1 2) t.model.M.cfg t.model.M.next ∧
      ReachTransport src t.model.M ∧ (SourceSafe src ↔ Pipeline.SafeC t.model.M) := by
  obtain ⟨t,next,c,label,model,⟨order,eq⟩,_⟩ := MethodSites.realize_threshold
    (k := 2) (o := 42) (p := methods) (d := outside) traversal v
    (cert := fun a => OrderedFrom init src.layout (returns.arms sites 1 2) elabCfg a.a ∧
      MethodSites.thresholdModel 2 a = target) build
  obtain ⟨_,paths,safe⟩ := MethodSites.CorrespondsIn.safety_threshold c v model
  refine ⟨t,c,label,model.trans eq,?_,paths,safe⟩
  rw [model]
  exact order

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

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
