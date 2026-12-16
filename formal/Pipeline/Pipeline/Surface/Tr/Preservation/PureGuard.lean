import Pipeline.Surface.Tr.Preservation.BlockSafety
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

theorem Returns.Within.preserves_arms {region z : Span} {r : Returns} {p : ActionSites} {c : Int} (a : r.Within p region z c q b)
    (hits : Mixed.Reads id (Capture.stepCx st) (r.writes p).types)
    (dispatch : BlockAt.MethodSites.DispatchIn region st) (names : Mixed.Names (Capture.stepCx st) (r.writes p).names)
    (layout : Layout s id (Capture.stepCx st) "n") :
    ∀ e ∈ r.arms p q b, Preserves s 15 996 (localEnv st) (localCx st) "n" [] e := by
  have ext : Layout s id (localCx st) "n" :=
    ⟨layout.fields,⟨layout.target.plain,layout.target.slot⟩,layout.self⟩
  have first : Body id "n" (localCx st) (localEnv st) 15 996 [] (r.first.literal p.first r.literal) := by
    have lit := a.ranges.1.inside (r.literal,.number) (by
      simp [Returns.writes,LocalTail.Writes.thenWrite,RecordSite.types])
    exact .ret _ _ rfl (hits (⟨p.first,r.first.hi⟩,.state) (by
      simp [Returns.writes,LocalTail.Writes.thenWrite,RecordSite.types])) (.lit 1 (dispatch _ lit))
  have localHits : Mixed.Names (localCx st) (r.writes p).names := names
  have last : Body id "n" (localCx st) (localEnv st) 15 996 [] (r.last.read p.last r.sibling) :=
    .ret _ _ rfl (hits _ (.head _)) (.read (Witness.ident "x" r.sibling) (localHits _ (.head _)) rfl rfl)
  intro e mem
  simp only [Returns.arms,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact first.preserves ext
  · exact pack (p.test.block_read_in r.middle p.arm.lo p.restored r.restored q b
      a.condition a.room layout dispatch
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

/-- Retain the actual binding site and initializer writes along with
the ordered choice. The site arguments specialize to the old contract. -/
structure SiteAgreement (x : Nat) (stmt : Span) (ps : TypeWrites) (e : SExpr) (es : List SExpr) (w : LocalTail.Writes)
    (src : Source) (t : TFull) : Prop where
  names : ∃ last, Front.run (graph [bindSite x stmt e] (choiceOf es)) "demo" = .ok last ∧
    Mixed.Names (Capture.stepCx last) w.names
  accepted : Corresponds (graph [bindSite x stmt e] (choiceOf es)) src (w.types ++ ps) t
  ordered : OrderedFrom e src.layout es t.model.M.cfg t.model.M.next
  global : t.model.M.GlobalC
  paths : ReachTransport src t.model.M
  safety : SourceSafe src ↔ Pipeline.SafeC t.model.M
  label : t.invNames = ["safe"]
  exactModel : ∃ next, t.model.M = Capture.target next

theorem SiteAgreement.original {e es w t}
    (a : SiteAgreement 122 ⟨118,142⟩ sumWrites e es w src t) : BoundAgreement e es w src t :=
  ⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩

/-- Checker, translation and reachability all refer to the supplied choice span. -/
structure ChoiceAgreement (z : Span) (x : Nat) (stmt : Span) (ps : TypeWrites) (e : SExpr) (es : List SExpr) (w : LocalTail.Writes)
    (src : Source) (t : TFull) : Prop where
  names : ∃ last, Front.run (graph [bindSite x stmt e] (anyAt z es)) "demo" = .ok last ∧
    Mixed.Names (Capture.stepCx last) w.names
  accepted : Corresponds (graph [bindSite x stmt e] (anyAt z es)) src (w.types ++ ps) t
  ordered : OrderedFrom e src.layout es t.model.M.cfg t.model.M.next
  global : t.model.M.GlobalC
  paths : ReachTransport src t.model.M
  safety : SourceSafe src ↔ Pipeline.SafeC t.model.M
  label : t.invNames = ["safe"]
  exactModel : ∃ next, t.model.M = Capture.target next

/-- All observations use the graph with the supplied method body and choice. -/
structure BodyAgreement (u z : Span) (x : Nat) (stmt : Span) (ps : TypeWrites) (e : SExpr) (es : List SExpr) (w : LocalTail.Writes)
    (src : Source) (t : TFull) : Prop where
  names : ∃ last, Front.run (BlockAt.input u [bindSite x stmt e] (anyAt z es)) "demo" = .ok last ∧
    Mixed.Names (Capture.stepCx last) w.names
  accepted : Corresponds (BlockAt.input u [bindSite x stmt e] (anyAt z es)) src (w.types ++ ps) t
  ordered : OrderedFrom e src.layout es t.model.M.cfg t.model.M.next
  global : t.model.M.GlobalC
  paths : ReachTransport src t.model.M
  safety : SourceSafe src ↔ Pipeline.SafeC t.model.M
  label : t.invNames = ["safe"]
  exactModel : ∃ next, t.model.M = Capture.target next

/-- Exact recordings and the dispatch interval travel with the method declaration. -/
structure MethodAgreement (m : BlockAt.MethodSites) (u z : Span) (x : Nat) (stmt : Span) (ps : TypeWrites) (e : SExpr) (es : List SExpr) (w : LocalTail.Writes)
    (src : Source) (t : TFull) : Prop where
  names : ∃ last, Front.run (m.input u [bindSite x stmt e] (anyAt z es)) "demo" = .ok last ∧
    Mixed.Names (Capture.stepCx last) w.names
  accepted : BlockAt.MethodSites.CorrespondsIn m.extent (m.input u [bindSite x stmt e] (anyAt z es)) src (w.types ++ ps) t
  ordered : OrderedFrom e src.layout es t.model.M.cfg t.model.M.next
  global : t.model.M.GlobalC
  paths : ReachTransport src t.model.M
  safety : SourceSafe src ↔ Pipeline.SafeC t.model.M
  label : t.invNames = ["safe"]
  exactModel : ∃ next, t.model.M = Capture.target next

/-- The checker and translator use the supplied file, owner and method sites. -/
structure FileAgreement (d : BlockAt.Outer) (o : Nat) (h : BlockAt.Surround)
    (m : BlockAt.MethodSites) (u z : Span) (x : Nat) (stmt : Span) (ps : TypeWrites) (e : SExpr) (es : List SExpr) (w : LocalTail.Writes)
    (src : Source) (t : TFull) : Prop where
  names : ∃ last, Front.run (d.graph (m.ownedDecl o h u [bindSite x stmt e] (anyAt z es))) d.selection.key = .ok last ∧
    Mixed.Names (Capture.stepCx last) w.names
  accepted : BlockAt.MethodSites.CorrespondsIn (name := d.selection.key) m.extent
    (d.graph (m.ownedDecl o h u [bindSite x stmt e] (anyAt z es))) src (w.types ++ ps) t
  ordered : OrderedFrom e src.layout es t.model.M.cfg t.model.M.next
  global : t.model.M.GlobalC
  paths : ReachTransport src t.model.M
  safety : SourceSafe src ↔ Pipeline.SafeC t.model.M
  label : t.invNames = ["safe"]
  exactModel : ∃ next, t.model.M = Capture.target next

/-- The same ordered traversal, with the actual translated comparison. -/
structure ThresholdAgreement (limit : Int) (d : BlockAt.Outer) (o : Nat) (h : BlockAt.Surround)
    (m : BlockAt.MethodSites) (u z : Span) (x : Nat) (stmt : Span) (ps : TypeWrites) (e : SExpr) (es : List SExpr) (w : LocalTail.Writes)
    (src : Source) (t : TFull) : Prop where
  names : ∃ last, Front.run (d.graph (m.threshold limit o h u [bindSite x stmt e] (anyAt z es))) d.selection.key = .ok last ∧
    Mixed.Names (Capture.stepCx last) w.names
  accepted : BlockAt.MethodSites.CorrespondsIn (name := d.selection.key) m.extent
    (d.graph (m.threshold limit o h u [bindSite x stmt e] (anyAt z es))) src (w.types ++ ps) t
  ordered : OrderedFrom e src.layout es t.model.M.cfg t.model.M.next
  global : t.model.M.GlobalC
  paths : ReachTransport src t.model.M
  safety : SourceSafe src ↔ Pipeline.SafeC t.model.M
  label : t.invNames = ["safe"]
  exactModel : ∃ next, t.model.M = BlockAt.MethodSites.thresholdModel limit next

variable {d : BlockAt.Outer} {o : Nat} {h : BlockAt.Surround}

theorem FileAgreement.standard {m u z x stmt ps e es w t}
    (a : FileAgreement .standard 42 .standard m u z x stmt ps e es w src t) :
    MethodAgreement m u z x stmt ps e es w src t :=
  ⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩

theorem ThresholdAgreement.two {m u z x stmt ps e es w t}
    (a : ThresholdAgreement 2 d o h m u z x stmt ps e es w src t) :
    FileAgreement d o h m u z x stmt ps e es w src t :=
  ⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩

variable {limit : Int}

private theorem close {m : BlockAt.MethodSites} {u z x stmt ps e es} {w : LocalTail.Writes}
    (v : Valid (d.graph (m.threshold limit o h u [bindSite x stmt e] (anyAt z es))) d.selection.key src)
    (walk : BlockAt.MethodSites.Traversal m u [bindSite x stmt e] (anyAt z es)
      (w.types ++ ps) w.names)
    (make : ∀ {id st}, Mixed.Reads id (Capture.stepCx st) (w.types ++ ps) →
      BlockAt.MethodSites.DispatchIn m.extent st → Mixed.Names (Capture.stepCx st) w.names →
      Layout src.layout id (Capture.stepCx st) "n" →
      ∃ next : Step, blockTr Γ (Capture.stepCx st) 1000 [bindSite x stmt e] (anyAt z es) = .ok next ∧
        (∀ n, Same "n" (execute src.layout 16 (receiver "n" n) [bindSite x stmt e] (anyAt z es))
          (evalActionM elabCfg (targetEnv n) next.a)) ∧ OrderedFrom e src.layout es elabCfg next.a) :
    ∃ t, ThresholdAgreement limit d o h m u z x stmt ps e es w src t := by
  obtain ⟨t,next,c,label,exactModel,ordered,resolved⟩ := BlockAt.MethodSites.realize_threshold
    (d := d) (o := o) (p := h) walk v
    (cert := fun a => OrderedFrom e src.layout es elabCfg a.a) make
  obtain ⟨global,paths,safe⟩ := BlockAt.MethodSites.CorrespondsIn.safety_threshold
    (m := m) (b := u) (ss := [bindSite x stmt e]) (e := anyAt z es) c v exactModel
  refine ⟨t,resolved,c,?_,global,paths,safe,label,next,exactModel⟩
  rw [exactModel]
  exact ordered

theorem Returns.accepted_threshold {m : BlockAt.MethodSites} {u z : Span} {r : Returns} {p : ActionSites} {c : Int}
    (v : Valid (r.atThreshold limit d o h m u z p c q b) d.selection.key src) :
    ∃ t, ThresholdAgreement limit d o h m u z p.binder p.stmt p.totals (p.init c) (r.arms p q b) (r.writes p) src t := by
  obtain ⟨_,_,_,a⟩ := Returns.threshold_room v
  apply close v (a.traverse_decl (m := m) u)
  intro id st hits dispatch names layout
  obtain ⟨reads,start⟩ := List.forall_mem_append.mp hits
  have base := start (p.base,.state) (by simp [ActionSites.totals,ActionSites.flat])
  have sub := a.init_room
  have first := a.start.binary.1
  have init : ∃ t, Number id (Capture.stepCx st) "n" Γ 16 997 (p.init c) t := by
    exact ⟨_,.op _ true (.op _ true (.field (Δ := Γ) (Witness.ident "n" p.field) rfl rfl base)
      (.lit 1 (dispatch _ (sub.trans first.binary.2.1.span)))
      (dispatch _ (sub.trans first.binary.1.span)) (dispatch _ (sub.trans first.binary.2.1.span)))
      (.lit c (dispatch _ (sub.trans a.start.binary.2.1.span)))
      (dispatch _ (sub.trans first.span)) (dispatch _ (sub.trans a.start.binary.2.1.span))⟩
  obtain ⟨_,form⟩ := init
  exact composeChoice z p.binder p.stmt layout form (a.preserves_arms reads dispatch names layout)

theorem Returns.accepted_file {m : BlockAt.MethodSites} {u z : Span} {r : Returns} {p : ActionSites} {c : Int}
    (v : Valid (r.atFile d o h m u z p c q b) d.selection.key src) :
    ∃ t, FileAgreement d o h m u z p.binder p.stmt p.totals (p.init c) (r.arms p q b) (r.writes p) src t := by
  obtain ⟨t,a⟩ := Returns.accepted_threshold (limit := 2) (d := d) (o := o) (h := h)
    (m := m) (u := u) (z := z) (r := r) (p := p) (c := c) (q := q) (b := b) v
  exact ⟨t,a.two⟩

theorem Returns.accepted_decl {m : BlockAt.MethodSites} {u z : Span} {r : Returns} {p : ActionSites} {c : Int} (v : Valid (r.atDecl m u z p c q b) "demo" src) :
    ∃ t, MethodAgreement m u z p.binder p.stmt p.totals (p.init c) (r.arms p q b) (r.writes p) src t := by
  obtain ⟨t,a⟩ := Returns.accepted_file (d := .standard) (o := 42) (h := .standard)
    (m := m) (u := u) (z := z) (r := r) (p := p) (c := c) (q := q) (b := b) v
  exact ⟨t,a.standard⟩

theorem Returns.accepted_body {u z : Span} {r : Returns} {p : ActionSites} {c : Int} (v : Valid (r.atBody u z p c q b) "demo" src) :
    ∃ t, BodyAgreement u z p.binder p.stmt p.totals (p.init c) (r.arms p q b) (r.writes p) src t := by
  obtain ⟨t,a⟩ := Returns.accepted_decl (m := .standard) (u := u) (z := z)
    (r := r) (p := p) (c := c) (q := q) (b := b) v
  exact ⟨t,a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩

theorem Returns.accepted_at {z : Span} {r : Returns} {p : ActionSites} {c : Int} (v : Valid (r.atSpan z p c q b) "demo" src) :
    ∃ t, ChoiceAgreement z p.binder p.stmt p.totals (p.init c) (r.arms p q b) (r.writes p) src t := by
  obtain ⟨t,a⟩ := Returns.accepted_body (u := ⟨112,233⟩) (z := z)
    (r := r) (p := p) (c := c) (q := q) (b := b) v
  exact ⟨t,a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩

theorem Returns.accepted {r : Returns} {p : ActionSites} {c : Int} (v : Valid (r.model p c q b) "demo" src) :
    ∃ t, SiteAgreement p.binder p.stmt p.totals (p.init c) (r.arms p q b) (r.writes p) src t := by
  obtain ⟨t,a⟩ := Returns.accepted_at (z := ⟨142,230⟩) (r := r) (p := p) (c := c) (q := q) (b := b) v
  exact ⟨t,a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩

theorem ActionSites.accepted {p : ActionSites} {c : Int} (v : Valid (p.model c q b) "demo" src) :
    ∃ t, SiteAgreement p.binder p.stmt p.totals (p.init c) (p.arms q b) p.writes src t :=
  Returns.accepted (r := .standard p) (p := p) (c := c) (q := q) (b := b) v

/-- No placement or checker premise beyond independent validity. -/
theorem GuardSites.accepted {p : GuardSites} {c : Int} (v : Valid (p.model c q b) "demo" src) :
    ∃ t, BoundAgreement (adjusted c) (p.arms q b) p.writes src t := by
  obtain ⟨t,a⟩ := ActionSites.accepted (p := .original p) (c := c) (q := q) (b := b) v
  exact ⟨t,a.original⟩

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

/-- The scoped comparison now admits a Trace. At reset, moving the let
into the comparison changes the second candidate from 1 to 2.
At 1 the comparison is false and the final arm still sees 3. -/
theorem restored :
    let es := pureArms (-1) 2
    ∃ src t, Valid (model es) "demo" src ∧ Agreement src es pureWrites t ∧
      Trace [lexicalLet] (choiceOf es) (pureWrites.types ++ sumWrites) pureWrites.names ∧
      (∀ legacy, choiceTrace legacy [("x",.int),("self",.state)] 15 es = none) ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 2],false),([.int 2],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([],false),([.int 3],false)] ∧
      ∃ other u, Valid (model (actionArms (-1) 2)) "demo" other ∧
        Agreement other (actionArms (-1) 2) writes u ∧
        after u.model.M.cfg 0 u.model.M.next =
          some [([.int 1],false),([.int 1],false),([.int 2],false)] := by
  intro es
  obtain ⟨src,v,_,trace,outside⟩ := block_boundary
  obtain ⟨t,a,_⟩ := pure_accepted v
  obtain ⟨other,u,valid,old,atZero,_⟩ := visible
  refine ⟨src,t,v,a,trace,outside,snapshot a ?_,snapshot a ?_,other,u,valid,old,atZero⟩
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
