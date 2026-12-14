import Pipeline.Surface.Tr.Preservation.PureTraversal

/-! # Experimental #249, whole-model preservation of a pure shadow

The lexical lifetime ends at the closing delimiter in the comparison.
Neither the arm's return nor the next sibling sees the temporary value.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open _root_.Surface TypedTLA ChoiceList
open ScalarDemo (sourceReach)
open SpockIR (i64max)

variable {q b : Int} {s : Schema} {src : Source} {id : Nat} {st : Check.St}

private theorem pack {ss e d k Δ cx p}
    (proof : Preserves s d k Δ cx "n" ss e) :
    Preserves s (d+1) (k+2) Δ cx "n" [] (blockAt p (ss,e)) := by
  obtain ⟨a,tr,agree⟩ := proof
  refine ⟨a,?_,agree⟩
  unfold blockTr blockAt
  rw [trBlockA.eq_def]
  simp only [trA.eq_def]
  exact tr

private theorem arms (p : GuardSites) (q b : Int)
    (loc : Syntax.Located ⟨153,185⟩ (p.condition q b))
    (hits : Mixed.Reads id (Capture.stepCx st) p.writes.types)
    (dispatch : Dispatch st) (names : Mixed.Names (Capture.stepCx st) p.writes.names)
    (layout : Layout s id (Capture.stepCx st) "n") :
    ∀ e ∈ p.arms q b, Preserves s 15 996 (localEnv st) (localCx st) "n" [] e := by
  have ext : Layout s id (localCx st) "n" :=
    ⟨layout.fields,⟨layout.target.plain,layout.target.slot⟩,layout.self⟩
  have first : Body id "n" (localCx st) (localEnv st) 15 996 [] (result 143 1) :=
    .ret _ _ rfl (hits (⟨143,153⟩,.state) (by
      simp [GuardSites.writes,GuardSites.marks,LocalTail.Writes.thenWrite,returned]))
      (.lit 1 (dispatch _ (by unfold Syntax.Inside; decide)))
  have localHits : Mixed.Names (localCx st) p.writes.names := names
  have last : Body id "n" (localCx st) (localEnv st) 15 996 [] (readX 198) :=
    .ret _ _ rfl (hits _ (.head _)) (.read (Witness.ident "x" 205) (localHits _ (.head _)) rfl rfl)
  intro e mem
  simp only [GuardSites.arms,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact first.preserves ext
  · exact pack (p.block_arm q b loc layout dispatch
      (fun p hp => names p (.tail _ hp)) (hits _ (.tail _ (.tail _ (.head _)))))
  · exact last.preserves ext

def SourceSafe (src : Source) : Prop :=
  ∀ r, sourceReach src r → predicate src.layout src.invariant r = some true ∧
    ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []

/-- All observations concern the very model returned for this initializer. -/
structure BoundAgreement (e : SExpr) (es : List SExpr) (w : LocalTail.Writes)
    (src : Source) (t : TFull) : Prop where
  names : ∃ last, Front.run (graph [bindAt e] (choiceOf es)) "demo" = .ok last ∧
    Mixed.Names (Capture.stepCx last) w.names
  accepted : Corresponds (graph [bindAt e] (choiceOf es)) src (w.types ++ sumWrites) t
  ordered : OrderedFrom e src.layout es t.model.M.cfg t.model.M.next
  global : t.model.M.GlobalC
  paths : ReachTransport src t.model.M
  safety : SourceSafe src ↔ Pipeline.SafeC t.model.M
  label : t.invNames = ["safe"]
  exactModel : ∃ next, t.model.M = Capture.target next

private theorem close {e es} {w : LocalTail.Writes} (v : Valid (graph [bindAt e] (choiceOf es)) "demo" src)
    (walk : BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [bindAt e] (choiceOf es)
      (w.types ++ sumWrites) w.names)
    (make : ∀ {id st}, Mixed.Reads id (Capture.stepCx st) (w.types ++ sumWrites) →
      Dispatch st → Mixed.Names (Capture.stepCx st) w.names →
      Layout src.layout id (Capture.stepCx st) "n" →
      ∃ next : Step, blockTr Γ (Capture.stepCx st) 1000 [bindAt e] (choiceOf es) = .ok next ∧
        (∀ n, Same "n" (execute src.layout 16 (receiver "n" n) [bindAt e] (choiceOf es))
          (evalActionM elabCfg (targetEnv n) next.a)) ∧ OrderedFrom e src.layout es elabCfg next.a) :
    ∃ t, BoundAgreement e es w src t := by
  obtain ⟨t,next,c,label,exactModel,ordered,resolved⟩ := BlockAt.MethodSites.realize_file
    (d := .standard) (o := 42) (p := .standard) walk v
    (cert := fun a => OrderedFrom e src.layout es elabCfg a.a) make
  have corr : Corresponds (graph [bindAt e] (choiceOf es)) src (w.types ++ sumWrites) t := c
  obtain ⟨global,paths,safe⟩ := corr.scalar_safety (ss := [bindAt e])
    (e := choiceOf es) v exactModel
  refine ⟨t,resolved,corr,?_,global,paths,safe,label,next,exactModel⟩
  rw [exactModel]
  exact ordered

/-- No placement or checker premise beyond independent validity. -/
theorem GuardSites.accepted {p : GuardSites} {c : Int} (v : Valid (p.model c q b) "demo" src) :
    ∃ t, BoundAgreement (adjusted c) (p.arms q b) p.writes src t := by
  have loc := GuardSites.location v
  apply close v (p.traversal c q b loc)
  intro id st hits dispatch names layout
  obtain ⟨reads,start⟩ := List.forall_mem_append.mp hits
  have base := start (⟨128,132⟩,.state) (by simp [sumWrites,flatWrites])
  have init : ∃ t, Number id (Capture.stepCx st) "n" Γ 16 997 (adjusted c) t := by
    refine ⟨_,.op _ true (.op _ true (.field (Δ := Γ) (Witness.ident "n" 133) rfl rfl base)
      (.lit 1 ?_) ?_ ?_) (.lit c ?_) ?_ ?_⟩
    all_goals apply dispatch; simp [Syntax.Inside,Expr.sp,Witness.field] <;> decide
  obtain ⟨_,form⟩ := init
  exact composeFrom layout form (LexicalGuard.arms p q b loc reads dispatch names layout)

/-- Vary only the final literal of the outer sum. At c = 1 this
specializes to the original three-arm request. -/
theorem adjusted_accepted {c : Int} (v : Valid (adjustedModel c q b) "demo" src) :
    ∃ t, BoundAgreement (adjusted c) (pureArms q b) pureWrites src t :=
  GuardSites.accepted (p := .standard) (c := c) (q := q) (b := b) v

/-- Both literals are symbolic. The fixed sites give the required
placement and depth, and Valid enforces the source limits. All checker
tables and the retained step are obtained from the request itself. -/
theorem pure_accepted (v : Valid (model (pureArms q b)) "demo" src) :
    ∃ t, Agreement src (pureArms q b) pureWrites t ∧ t.invNames = ["safe"] ∧
      ∃ next, t.model.M = Capture.target next := by
  obtain ⟨t,a⟩ := adjusted_accepted (c := 1) (q := q) (b := b) v
  exact ⟨t,⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety⟩,a.label,a.exactModel⟩

private theorem fields {es} (v : Valid (model es) "demo" src) :
    src.layout.fields = [("n",.int)] :=
  (Witness.select_methods (i := implementation [lexicalLet] (choiceOf es)) v).fields

/-- The original Trace exclusion still holds. At reset, moving the let
into the comparison changes the second candidate from 1 to 2.
At 1 the comparison is false and the final arm still sees 3. -/
theorem restored :
    let es := pureArms (-1) 2
    ∃ src t, Valid (model es) "demo" src ∧ Agreement src es pureWrites t ∧
      (∀ ps xs, ¬ Trace [lexicalLet] (choiceOf es) ps xs) ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 2],false),([.int 2],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([],false),([.int 3],false)] ∧
      ∃ other u, Valid (model (actionArms (-1) 2)) "demo" other ∧
        Agreement other (actionArms (-1) 2) writes u ∧
        after u.model.M.cfg 0 u.model.M.next =
          some [([.int 1],false),([.int 1],false),([.int 2],false)] := by
  intro es
  obtain ⟨src,v,_,outside⟩ := block_boundary
  obtain ⟨t,a,_⟩ := pure_accepted v
  obtain ⟨other,u,valid,old,atZero,_⟩ := visible
  refine ⟨src,t,v,a,outside,snapshot a ?_,snapshot a ?_,other,u,valid,old,atZero⟩
  all_goals
    have f := fields v
    generalize src.layout = s at f ⊢
    obtain ⟨_,_,fs⟩ := s
    change fs = _ at f
    subst fs
  · exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[2],rfl,rfl,rfl⟩ (.cons ⟨[2],rfl,rfl,rfl⟩ .nil))
  · exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[],rfl,rfl,rfl⟩ (.cons ⟨[3],rfl,rfl,rfl⟩ .nil))

/-- At 1 the strict initializer fails before the shadow can be used.
The final arm still emits the outer x. The raw successes cannot extend
a source path through this failed expansion. -/
theorem pure_failed :
    let es := pureArms (i64max-2) 2
    ∃ src t, Valid (model es) "demo" src ∧ Agreement src es pureWrites t ∧
      sourceReach src (row "n" 1) ∧ ScalarDemo.typedReach t.model.M (.int 1) ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([],true),([.int 3],false)] ∧
      after t.model.M.cfg i64max t.model.M.next = some [([],true)] ∧
      expansion (successors src (row "n" 1)) = none ∧ ¬ Pipeline.SafeC t.model.M := by
  intro es
  have start : observed (model es) 0 ([row "n" 1,row "n" 2],false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,first⟩ := start
  obtain ⟨t,a,_⟩ := pure_accepted v
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := [lexicalLet]) (e := choiceOf es) v
  have zero : sourceReach src (row "n" 0) := by
    apply Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
  have one : sourceReach src (row "n" 1) := by
    refine .step zero (.inl ?_)
    rw [first]
    exact ⟨⟨[row "n" 1,row "n" 2],rfl,.head _⟩,(pred 1).1⟩
  obtain ⟨n,eq,typed⟩ := a.paths.forward _ one
  have same : n = 1 := by simpa [row,eq_comm] using eq
  subst n
  have stop : expansion (successors src (row "n" 1)) = none := by
    have dirty : observed (model es) 1 ([row "n" 1,row "n" 3],true) := by
      rw [observed_iff]; decide +kernel
    obtain ⟨other,u,last⟩ := dirty
    obtain rfl := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr u))
    rw [last]
    rfl
  refine ⟨src,t,v,a,one,typed,snapshot a ?_,snapshot a ?_,stop,?_⟩
  · have f := fields v
    generalize src.layout = s at f ⊢
    obtain ⟨_,_,fs⟩ := s
    change fs = _ at f
    subst fs
    exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[],rfl,rfl,rfl⟩ (.cons ⟨[3],rfl,rfl,rfl⟩ .nil))
  · exact .cons ⟨[],rfl,rfl,rfl⟩ .nil
  · intro safe
    obtain ⟨_,ok,_⟩ := (a.safety.mpr safe _ one).2
    rw [stop] at ok
    contradiction

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
