import Pipeline.Surface.Tr.Preservation.PureGuard

/-! # Experimental #249, a safe pure shadow and its one-literal neighbor

At 1 the inner x is one larger than the outer x. The enabled middle
arm must return the outer value. The trace uses actual admitted edges,
including the self-loop, without relying on reflexive reachability.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open TypedTLA (Val)
open ScalarDemo (sourceReach typedReach admitted)
open Pipeline (SafeC isTraceCB)
open Pipeline.Witness (clean replayNamedInvC)

variable {src : Source} {t : TFull}

/-- The two exhibited edges end at 1 and then k. Both traversed
origins expand completely and the named check reads the endpoint. -/
structure RestoredPath (src : Source) (t : TFull) (k : Int) : Prop where
  first : admitted src (successors src (row "n" 0)) (row "n" 1)
  second : admitted src (successors src (row "n" 1)) (row "n" k)
  reached : sourceReach src (row "n" k)
  typed : typedReach t.model.M (.int k)
  path : isTraceCB t.model.M [.int k,.int 1,.int 0] = true
  complete : clean t.model.M [.int k,.int 1,.int 0] = true
  named : replayNamedInvC t.model.M [.int k,.int 1,.int 0] 0 = decide (¬ k < 2)

/-- The endpoint test uses the invariant from the selected request. -/
structure ThresholdPath (limit : Int) (src : Source) (t : TFull) (k : Int) : Prop where
  first : admitted src (successors src (row "n" 0)) (row "n" 1)
  second : admitted src (successors src (row "n" 1)) (row "n" k)
  reached : sourceReach src (row "n" k)
  typed : typedReach t.model.M (.int k)
  path : isTraceCB t.model.M [.int k,.int 1,.int 0] = true
  complete : clean t.model.M [.int k,.int 1,.int 0] = true
  named : replayNamedInvC t.model.M [.int k,.int 1,.int 0] 0 = decide (¬ k < limit)

theorem ThresholdPath.two {k} (p : ThresholdPath 2 src t k) : RestoredPath src t k :=
  ⟨p.first,p.second,p.reached,p.typed,p.path,p.complete,p.named⟩

variable {limit : Int}
variable {d : BlockAt.Outer} {o : Nat} {h : BlockAt.Surround}

theorem MethodAgreement.asFile {m u z x stmt ps e es w}
    (a : MethodAgreement m u z x stmt ps e es w src t) :
    FileAgreement .standard 42 .standard m u z x stmt ps e es w src t :=
  ⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩

theorem ThresholdAgreement.outcome {m u z x stmt ps e es w n ns err}
    (a : ThresholdAgreement limit d o h m u z x stmt ps e es w src t)
    (source : successors src (row "n" n) = (List.map (row "n") ns,err)) :
    t.model.M.evA (targetEnv n) t.model.M.next = (ns.map TypedTLA.Val.int,err) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,agree⟩ := a.accepted
  obtain ⟨xs,rows,values,errors⟩ := agree n
  rw [source] at rows errors
  have eq : ns = xs := (List.map_inj_right (f := row "n") (by simp [row])).mp rows
  exact Prod.ext (eq.symm ▸ values) errors.symm

theorem ThresholdAgreement.two_steps {m : BlockAt.MethodSites} {u z x stmt ps e es w j k}
    (a : ThresholdAgreement limit d o h m u z x stmt ps e es w src t)
    (v : Valid (d.graph (m.threshold limit o h u [bindSite x stmt e] (ChoiceList.anyAt z es))) d.selection.key src)
    (zero : successors src (row "n" 0) = ([1,j,j].map (row "n"),false))
    (one : successors src (row "n" 1) = ([1,k,k].map (row "n"),false)) :
    ThresholdPath limit src t k := by
  obtain ⟨reset,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed (d := d) (o := o) (h := h) (m := m) (b := u) (ss := [bindSite x stmt e]) (e := ChoiceList.anyAt z es) v
  have start : sourceReach src (row "n" 0) := by
    apply TypedTLA.Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
  have first : admitted src (successors src (row "n" 0)) (row "n" 1) := by
    rw [zero]
    exact ⟨⟨_,rfl,.head _⟩,(preds 1).1⟩
  have second : admitted src (successors src (row "n" 1)) (row "n" k) := by
    rw [one]
    exact ⟨⟨_,rfl,.tail _ (.head _)⟩,(preds k).1⟩
  have reached : sourceReach src (row "n" k) := .step (.step start (.inl first)) (.inl second)
  obtain ⟨n,eq,typed⟩ := a.paths.forward _ reached
  have same : n = k := by simpa [row,eq_comm] using eq
  subst n
  obtain ⟨next,model⟩ := a.exactModel
  have atZero := a.outcome zero
  have atOne := a.outcome one
  unfold targetEnv at atZero atOne
  have path : isTraceCB t.model.M [.int k,.int 1,.int 0] = true := by
    rw [isTraceCB,isTraceCB,Pipeline.succsC,Pipeline.succsC,atZero,atOne,model,Bool.and_eq_true]
    exact ⟨rfl,Pipeline.memB_iff.mpr (List.mem_filter.mpr ⟨.tail _ (.head _),rfl⟩)⟩
  have done : clean t.model.M [.int k,.int 1,.int 0] = true := by
    simp only [clean,List.tail_cons,List.all_cons,atZero,atOne]
    rw [model]
    rfl
  refine ⟨first,second,reached,typed,path,done,?_⟩
  rw [replayNamedInvC,done,path,model]
  change (match (BlockAt.MethodSites.thresholdModel limit next).ev (targetEnv k)
      (BlockAt.MethodSites.thresholdTerm limit).e with
    | .ok (.bool false) => true
    | _ => false) = _
  rw [BlockAt.MethodSites.threshold_eval (BlockAt.MethodSites.threshold_fits v)]
  simp only [decide_not]
  cases decide (k < limit) <;> rfl

theorem FileAgreement.asThreshold {m u z x stmt ps e es w}
    (a : FileAgreement d o h m u z x stmt ps e es w src t) :
    ThresholdAgreement 2 d o h m u z x stmt ps e es w src t :=
  ⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩

theorem FileAgreement.outcome {m u z x stmt ps e es w n ns err}
    (a : FileAgreement d o h m u z x stmt ps e es w src t)
    (source : successors src (row "n" n) = (List.map (row "n") ns,err)) :
    t.model.M.evA (targetEnv n) t.model.M.next = (ns.map TypedTLA.Val.int,err) := by
  exact a.asThreshold.outcome source

theorem FileAgreement.two_steps {m : BlockAt.MethodSites} {u z x stmt ps e es w j k}
    (a : FileAgreement d o h m u z x stmt ps e es w src t)
    (v : Valid (d.graph (m.ownedDecl o h u [bindSite x stmt e] (ChoiceList.anyAt z es))) d.selection.key src)
    (zero : successors src (row "n" 0) = ([1,j,j].map (row "n"),false))
    (one : successors src (row "n" 1) = ([1,k,k].map (row "n"),false)) :
    RestoredPath src t k := by
  exact (a.asThreshold.two_steps v zero one).two

theorem MethodAgreement.outcome {m u z x stmt ps e es w n ns err}
    (a : MethodAgreement m u z x stmt ps e es w src t)
    (source : successors src (row "n" n) = (List.map (row "n") ns,err)) :
    t.model.M.evA (targetEnv n) t.model.M.next = (ns.map TypedTLA.Val.int,err) :=
  a.asFile.outcome source

theorem MethodAgreement.two_steps {m : BlockAt.MethodSites} {u z x stmt ps e es w j k}
    (a : MethodAgreement m u z x stmt ps e es w src t)
    (v : Valid (m.input u [bindSite x stmt e] (ChoiceList.anyAt z es)) "demo" src)
    (zero : successors src (row "n" 0) = ([1,j,j].map (row "n"),false))
    (one : successors src (row "n" 1) = ([1,k,k].map (row "n"),false)) :
    RestoredPath src t k :=
  a.asFile.two_steps v zero one

theorem BodyAgreement.two_steps {u z x stmt ps e es w j k}
    (a : BodyAgreement u z x stmt ps e es w src t)
    (v : Valid (BlockAt.input u [bindSite x stmt e] (ChoiceList.anyAt z es)) "demo" src)
    (zero : successors src (row "n" 0) = ([1,j,j].map (row "n"),false))
    (one : successors src (row "n" 1) = ([1,k,k].map (row "n"),false)) :
    RestoredPath src t k := by
  have h : MethodAgreement .standard u z x stmt ps e es w src t :=
    ⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩
  exact h.two_steps v zero one

theorem ChoiceAgreement.two_steps {z x stmt ps e es w j k}
    (a : ChoiceAgreement z x stmt ps e es w src t)
    (v : Valid (graph [bindSite x stmt e] (ChoiceList.anyAt z es)) "demo" src)
    (zero : successors src (row "n" 0) = ([1,j,j].map (row "n"),false))
    (one : successors src (row "n" 1) = ([1,k,k].map (row "n"),false)) :
    RestoredPath src t k := by
  have h : BodyAgreement ⟨112,233⟩ z x stmt ps e es w src t :=
    ⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩
  exact h.two_steps v zero one

theorem SiteAgreement.two_steps {x stmt ps e es w j k}
    (a : SiteAgreement x stmt ps e es w src t)
    (v : Valid (graph [bindSite x stmt e] (ChoiceList.choiceOf es)) "demo" src)
    (zero : successors src (row "n" 0) = ([1,j,j].map (row "n"),false))
    (one : successors src (row "n" 1) = ([1,k,k].map (row "n"),false)) :
    RestoredPath src t k := by
  have u : ChoiceAgreement ⟨142,230⟩ x stmt ps e es w src t :=
    ⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩
  exact u.two_steps v zero one

theorem BoundAgreement.two_steps {e es w j k}
    (a : BoundAgreement e es w src t)
    (v : Valid (graph [bindAt e] (ChoiceList.choiceOf es)) "demo" src)
    (zero : successors src (row "n" 0) = ([1,j,j].map (row "n"),false))
    (one : successors src (row "n" 1) = ([1,k,k].map (row "n"),false)) :
    RestoredPath src t k := by
  have u : SiteAgreement 122 ⟨118,142⟩ sumWrites e es w src t :=
    ⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩
  exact u.two_steps v zero one

/-- Only source evaluation erases the positions. The checker must
record the actual sites of the supplied request. -/
theorem Returns.raw_threshold {m : BlockAt.MethodSites} {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    {c q b : Int} (v : Valid (r.atThreshold limit d o h m u z p c q b) d.selection.key src)
    (n : Int) : successors src (row "n" n) =
      execute {src.layout with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted c)]
        (ChoiceList.choiceOf (pureArms q b)) := by
  obtain ⟨_,fields,_,_,_,method⟩ := BlockAt.MethodSites.selection_threshold
    (d := d) (o := o) (p := h) (m := m) (b := u) (ss := [p.binding c])
    (e := ChoiceList.anyAt z (r.arms p q b)) v
  rw [successors,run,method,← fields]
  rfl

theorem Returns.raw_file {m : BlockAt.MethodSites} {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    {c q b : Int} (v : Valid (r.atFile d o h m u z p c q b) d.selection.key src)
    (n : Int) : successors src (row "n" n) =
      execute {src.layout with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted c)]
        (ChoiceList.choiceOf (pureArms q b)) := by
  exact Returns.raw_threshold (limit := 2) (d := d) (o := o) (h := h) (m := m)
    (u := u) (z := z) (r := r) (p := p) (c := c) (q := q) (b := b) v n

theorem Returns.raw_decl {m : BlockAt.MethodSites} {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    {c q b : Int} (v : Valid (r.atDecl m u z p c q b) "demo" src)
    (n : Int) : successors src (row "n" n) =
      execute {src.layout with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted c)]
        (ChoiceList.choiceOf (pureArms q b)) :=
  Returns.raw_file (d := .standard) (o := 42) (h := .standard)
    (m := m) (u := u) (z := z) (r := r) (p := p) (c := c) (q := q) (b := b) v n

theorem Returns.raw_body {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    {c q b : Int} (v : Valid (r.atBody u z p c q b) "demo" src)
    (n : Int) : successors src (row "n" n) =
      execute {src.layout with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted c)]
        (ChoiceList.choiceOf (pureArms q b)) :=
  Returns.raw_decl (m := .standard) (u := u) (z := z) (r := r) (p := p) (c := c) (q := q) (b := b) v n

theorem Returns.raw_at {z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    {c q b : Int} (v : Valid (r.atSpan z p c q b) "demo" src)
    (n : Int) : successors src (row "n" n) =
      execute {src.layout with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted c)]
        (ChoiceList.choiceOf (pureArms q b)) :=
  Returns.raw_body (u := ⟨112,233⟩) (z := z) (r := r) (p := p) (c := c) (q := q) (b := b) v n

theorem Returns.raw {r : Returns} {p : ActionSites} {c q b : Int} (v : Valid (r.model p c q b) "demo" src)
    (n : Int) : successors src (row "n" n) =
      execute {src.layout with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted c)]
        (ChoiceList.choiceOf (pureArms q b)) :=
  Returns.raw_at (z := ⟨142,230⟩) (r := r) (p := p) (c := c) (q := q) (b := b) v n

theorem ActionSites.raw {p : ActionSites} {c q b : Int} (v : Valid (p.model c q b) "demo" src)
    (n : Int) : successors src (row "n" n) =
      execute {src.layout with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted c)]
        (ChoiceList.choiceOf (pureArms q b)) :=
  Returns.raw (r := .standard p) (p := p) (c := c) (q := q) (b := b) v n

theorem GuardSites.raw {p : GuardSites} {c q b : Int} (v : Valid (p.model c q b) "demo" src)
    (n : Int) : successors src (row "n" n) =
      execute {src.layout with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted c)]
        (ChoiceList.choiceOf (pureArms q b)) :=
  ActionSites.raw (p := .original p) (c := c) (q := q) (b := b) v n

theorem Returns.events (r : Returns) (p : ActionSites) (s : Schema) (c q b n : Int) :
    beforeFrom (p.init c) s (r.arms p q b) n = beforeFrom (adjusted c) s (pureArms q b) n := by
  have start : value s true 16 (receiver "n" n) none (p.init c) =
      value s true 16 (receiver "n" n) none (adjusted c) := by rfl
  unfold beforeFrom
  rw [start]
  split
  · simp only [arms,pureArms,List.map_cons,List.map_nil]
    rfl
  · rfl

theorem ActionSites.events (p : ActionSites) (s : Schema) (c q b n : Int) :
    beforeFrom (p.init c) s (p.arms q b) n = beforeFrom (adjusted c) s (pureArms q b) n :=
  Returns.events (.standard p) p s c q b n

theorem GuardSites.events (p : GuardSites) (s : Schema) (c q b n : Int) :
    beforeFrom (adjusted c) s (p.arms q b) n = beforeFrom (adjusted c) s (pureArms q b) n :=
  ActionSites.events (.original p) s c q b n

private theorem closed (reset : initial src = ([row "n" 0],false))
    (zero : successors src (row "n" 0) = ([1,0,0].map (row "n"),false))
    (one : successors src (row "n" 1) = ([1,1,1].map (row "n"),false)) :
    ∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1 := by
  intro r h
  induction h with
  | init h =>
    obtain ⟨⟨_,done,mem⟩,_⟩ := h
    rw [reset] at done
    cases done
    exact .inl (List.mem_singleton.mp mem)
  | step _ edge ih =>
    rcases edge with h | rfl
    · obtain ⟨⟨_,done,mem⟩,_⟩ := h
      rcases ih with rfl | rfl
      · rw [zero] at done
        cases done
        simpa [or_comm] using mem
      · rw [one] at done
        cases done
        right
        simpa using mem
    · exact ih

/-- The reachable cover closes. The intermediate addition can still
fail at MAX, so reflection must use completeness on reachable states. -/
theorem Returns.loop_threshold {m : BlockAt.MethodSites} {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    (v : Valid (r.atThreshold limit d o h m u z p (-1) 1 4) d.selection.key src) :
    ∃ t,
      ThresholdAgreement limit d o h m u z p.binder p.stmt p.totals (p.init (-1)) (r.arms p 1 4) (r.writes p) src t ∧
      ThresholdPath limit src t 1 ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      (∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int 2) ∧ (SourceSafe src ↔ 1 < limit) ∧ (SafeC t.model.M ↔ 1 < limit) := by
  obtain ⟨_,f,_,_,_,_⟩ := BlockAt.MethodSites.selection_threshold
    (d := d) (o := o) (p := h) (m := m) (b := u) (ss := [p.binding (-1)])
    (e := ChoiceList.anyAt z (r.arms p 1 4)) v
  have zero : successors src (row "n" 0) = ([1,0,0].map (row "n"),false) := by
    rw [Returns.raw_threshold v]
    rfl
  have one : successors src (row "n" 1) = ([1,1,1].map (row "n"),false) := by
    rw [Returns.raw_threshold v]
    rfl
  have overflow : successors src (row "n" SpockIR.i64max) = ([],true) := by
    rw [Returns.raw_threshold v]
    rfl
  obtain ⟨t,a⟩ := Returns.accepted_threshold v
  obtain ⟨reset,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed (d := d) (o := o) (h := h) (m := m) (b := u) (ss := [p.binding (-1)])
    (e := ChoiceList.anyAt z (r.arms p 1 4)) v
  have cover := closed reset zero one
  have path := a.two_steps v zero one
  have safe : SourceSafe src ↔ 1 < limit := by
    constructor
    · intro ok
      have hit := (ok _ path.reached).1
      rw [(preds 1).2] at hit
      simpa using hit
    · intro lt r h
      rcases cover r h with rfl | rfl
      · rw [zero]
        exact ⟨by rw [(preds 0).2]; simp; omega,_,rfl,by simp⟩
      · rw [one]
        exact ⟨by rw [(preds 1).2]; simp [lt],_,rfl,by simp⟩
  have exclude : ¬ typedReach t.model.M (.int 2) := by
    intro h
    obtain ⟨n,eq,reach⟩ := a.paths.reflect (fun r hr => by
      rcases cover r hr with rfl | rfl
      · rw [zero]; exact ⟨_,rfl⟩
      · rw [one]; exact ⟨_,rfl⟩) _ h
    cases eq
    have bad := cover _ reach
    simp [row] at bad
  refine ⟨t,a,path,a.ordered.snapshot ?_,a.ordered.snapshot ?_,
    cover,by rw [overflow]; rfl,exclude,safe,a.safety.symm.trans safe⟩
  all_goals
    rw [Returns.events]
    generalize src.layout = s at f ⊢
    obtain ⟨_,_,fs⟩ := s
    change fs = _ at f
    subst fs
  · exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[0],rfl,rfl,rfl⟩ (.cons ⟨[0],rfl,rfl,rfl⟩ .nil))
  · exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[1],rfl,rfl,rfl⟩ .nil))

theorem Returns.safe_file {m : BlockAt.MethodSites} {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    (v : Valid (r.atFile d o h m u z p (-1) 1 4) d.selection.key src) :
    ∃ t,
      FileAgreement d o h m u z p.binder p.stmt p.totals (p.init (-1)) (r.arms p 1 4) (r.writes p) src t ∧
      RestoredPath src t 1 ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      (∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int 2) ∧ SourceSafe src ∧ SafeC t.model.M := by
  obtain ⟨t,a,path,z0,z1,cover,err,excl,safe,typed⟩ := Returns.loop_threshold
    (limit := 2) (d := d) (o := o) (h := h) (m := m) (u := u) (z := z) (r := r) (p := p) v
  exact ⟨t,a.two,path.two,z0,z1,cover,err,excl,safe.mpr (by decide),typed.mpr (by decide)⟩

theorem Returns.safe_decl {m : BlockAt.MethodSites} {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    (v : Valid (r.atDecl m u z p (-1) 1 4) "demo" src) :
    ∃ t,
      MethodAgreement m u z p.binder p.stmt p.totals (p.init (-1)) (r.arms p 1 4) (r.writes p) src t ∧
      RestoredPath src t 1 ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      (∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int 2) ∧ SourceSafe src ∧ SafeC t.model.M := by
  obtain ⟨t,a,rest⟩ := Returns.safe_file (d := .standard) (o := 42) (h := .standard)
    (m := m) (u := u) (z := z) (r := r) (p := p) v
  exact ⟨t,a.standard,rest⟩

theorem Returns.safe_body {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    (v : Valid (r.atBody u z p (-1) 1 4) "demo" src) :
    ∃ t,
      BodyAgreement u z p.binder p.stmt p.totals (p.init (-1)) (r.arms p 1 4) (r.writes p) src t ∧
      RestoredPath src t 1 ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      (∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int 2) ∧ SourceSafe src ∧ SafeC t.model.M := by
  obtain ⟨t,a,rest⟩ := Returns.safe_decl (m := .standard) (u := u) (z := z) (r := r) (p := p) v
  exact ⟨t,⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩,rest⟩

theorem Returns.safe_choice {z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    (v : Valid (r.atSpan z p (-1) 1 4) "demo" src) :
    ∃ t,
      ChoiceAgreement z p.binder p.stmt p.totals (p.init (-1)) (r.arms p 1 4) (r.writes p) src t ∧
      RestoredPath src t 1 ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      (∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int 2) ∧ SourceSafe src ∧ SafeC t.model.M := by
  obtain ⟨t,a,rest⟩ := Returns.safe_body (u := ⟨112,233⟩) (z := z) (r := r) (p := p) v
  exact ⟨t,⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩,rest⟩

theorem Returns.safe_at {r : Returns} {p : ActionSites} (v : Valid (r.model p (-1) 1 4) "demo" src) :
    ∃ t,
      SiteAgreement p.binder p.stmt p.totals (p.init (-1)) (r.arms p 1 4) (r.writes p) src t ∧
      RestoredPath src t 1 ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      (∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int 2) ∧ SourceSafe src ∧ SafeC t.model.M := by
  obtain ⟨t,a,rest⟩ := Returns.safe_choice (z := ⟨142,230⟩) (r := r) (p := p) v
  exact ⟨t,⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩,rest⟩

theorem ActionSites.safe_at {p : ActionSites} (v : Valid (p.model (-1) 1 4) "demo" src) :
    ∃ t,
      SiteAgreement p.binder p.stmt p.totals (p.init (-1)) (p.arms 1 4) p.writes src t ∧
      RestoredPath src t 1 ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      (∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int 2) ∧ SourceSafe src ∧ SafeC t.model.M :=
  Returns.safe_at (r := .standard p) (p := p) v

theorem GuardSites.safe_at {p : GuardSites} (v : Valid (p.model (-1) 1 4) "demo" src) :
    ∃ t,
      BoundAgreement (adjusted (-1)) (p.arms 1 4) p.writes src t ∧
      RestoredPath src t 1 ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      (∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int 2) ∧ SourceSafe src ∧ SafeC t.model.M := by
  obtain ⟨t,a,h⟩ := ActionSites.safe_at (p := .original p) v
  exact ⟨t,a.original,h⟩

theorem safe_pure :
    ∃ src t, Valid (adjustedModel (-1) 1 4) "demo" src ∧
      BoundAgreement (adjusted (-1)) (pureArms 1 4) pureWrites src t ∧
      RestoredPath src t 1 ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      (∀ r, sourceReach src r → r = row "n" 0 ∨ r = row "n" 1) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int 2) ∧ SourceSafe src ∧ SafeC t.model.M := by
  have z : observed (adjustedModel (-1) 1 4) 0 ([1,0,0].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,_⟩ := z
  obtain ⟨t,a⟩ := GuardSites.safe_at (p := .standard) v
  exact ⟨src,t,v,a⟩

/-- With final outer addend 0 the clean two-edge path ends at 2.
Its endpoint violates the invariant iff limit ≤ 2 and expands completely. -/
theorem Returns.cross_threshold {m : BlockAt.MethodSites} {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    (v : Valid (r.atThreshold limit d o h m u z p 0 1 4) d.selection.key src) :
    ∃ t,
      ThresholdAgreement limit d o h m u z p.binder p.stmt p.totals (p.init 0) (r.arms p 1 4) (r.writes p) src t ∧
      ThresholdPath limit src t 2 ∧ predicate src.layout src.invariant (row "n" 2) = some (decide (2 < limit)) ∧
      expansion (successors src (row "n" 2)) = some ([1,3].map (row "n")) ∧
      (limit ≤ 2 → ¬ SourceSafe src ∧ ¬ SafeC t.model.M) := by
  have zero : successors src (row "n" 0) = ([1,1,1].map (row "n"),false) := by
    rw [Returns.raw_threshold v]
    rfl
  have one : successors src (row "n" 1) = ([1,2,2].map (row "n"),false) := by
    rw [Returns.raw_threshold v]
    rfl
  have two : successors src (row "n" 2) = ([1,3].map (row "n"),false) := by
    rw [Returns.raw_threshold v]
    rfl
  obtain ⟨t,a⟩ := Returns.accepted_threshold v
  have path := a.two_steps v zero one
  obtain ⟨_,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed (d := d) (o := o) (h := h) (m := m) (b := u) (ss := [p.binding 0])
    (e := ChoiceList.anyAt z (r.arms p 1 4)) v
  refine ⟨t,a,path,(preds 2).2,by rw [two]; rfl,?_⟩
  intro le
  have unsafeSrc : ¬ SourceSafe src := by
    intro ok
    have good := (ok _ path.reached).1
    rw [(preds 2).2] at good
    simp [Int.not_lt.mpr le] at good
  exact ⟨unsafeSrc,fun ok => unsafeSrc (a.safety.mpr ok)⟩

theorem Returns.unsafe_file {m : BlockAt.MethodSites} {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    (v : Valid (r.atFile d o h m u z p 0 1 4) d.selection.key src) :
    ∃ t,
      FileAgreement d o h m u z p.binder p.stmt p.totals (p.init 0) (r.arms p 1 4) (r.writes p) src t ∧
      RestoredPath src t 2 ∧ predicate src.layout src.invariant (row "n" 2) = some false ∧
      expansion (successors src (row "n" 2)) = some ([1,3].map (row "n")) ∧
      ¬ SourceSafe src ∧ ¬ SafeC t.model.M := by
  obtain ⟨t,a,path,bad,done,fail⟩ := Returns.cross_threshold
    (limit := 2) (d := d) (o := o) (h := h) (m := m) (u := u) (z := z) (r := r) (p := p) v
  exact ⟨t,a.two,path.two,bad,done,fail (by decide)⟩

theorem Returns.unsafe_decl {m : BlockAt.MethodSites} {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    (v : Valid (r.atDecl m u z p 0 1 4) "demo" src) :
    ∃ t,
      MethodAgreement m u z p.binder p.stmt p.totals (p.init 0) (r.arms p 1 4) (r.writes p) src t ∧
      RestoredPath src t 2 ∧ predicate src.layout src.invariant (row "n" 2) = some false ∧
      expansion (successors src (row "n" 2)) = some ([1,3].map (row "n")) ∧
      ¬ SourceSafe src ∧ ¬ SafeC t.model.M := by
  obtain ⟨t,a,rest⟩ := Returns.unsafe_file (d := .standard) (o := 42) (h := .standard)
    (m := m) (u := u) (z := z) (r := r) (p := p) v
  exact ⟨t,a.standard,rest⟩

theorem Returns.unsafe_body {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    (v : Valid (r.atBody u z p 0 1 4) "demo" src) :
    ∃ t,
      BodyAgreement u z p.binder p.stmt p.totals (p.init 0) (r.arms p 1 4) (r.writes p) src t ∧
      RestoredPath src t 2 ∧ predicate src.layout src.invariant (row "n" 2) = some false ∧
      expansion (successors src (row "n" 2)) = some ([1,3].map (row "n")) ∧
      ¬ SourceSafe src ∧ ¬ SafeC t.model.M := by
  obtain ⟨t,a,rest⟩ := Returns.unsafe_decl (m := .standard) (u := u) (z := z) (r := r) (p := p) v
  exact ⟨t,⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩,rest⟩

theorem Returns.unsafe_choice {z : _root_.Surface.Span} {r : Returns} {p : ActionSites}
    (v : Valid (r.atSpan z p 0 1 4) "demo" src) :
    ∃ t,
      ChoiceAgreement z p.binder p.stmt p.totals (p.init 0) (r.arms p 1 4) (r.writes p) src t ∧
      RestoredPath src t 2 ∧ predicate src.layout src.invariant (row "n" 2) = some false ∧
      expansion (successors src (row "n" 2)) = some ([1,3].map (row "n")) ∧
      ¬ SourceSafe src ∧ ¬ SafeC t.model.M := by
  obtain ⟨t,a,rest⟩ := Returns.unsafe_body (u := ⟨112,233⟩) (z := z) (r := r) (p := p) v
  exact ⟨t,⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩,rest⟩

theorem Returns.unsafe_at {r : Returns} {p : ActionSites} (v : Valid (r.model p 0 1 4) "demo" src) :
    ∃ t,
      SiteAgreement p.binder p.stmt p.totals (p.init 0) (r.arms p 1 4) (r.writes p) src t ∧
      RestoredPath src t 2 ∧ predicate src.layout src.invariant (row "n" 2) = some false ∧
      expansion (successors src (row "n" 2)) = some ([1,3].map (row "n")) ∧
      ¬ SourceSafe src ∧ ¬ SafeC t.model.M := by
  obtain ⟨t,a,rest⟩ := Returns.unsafe_choice (z := ⟨142,230⟩) (r := r) (p := p) v
  exact ⟨t,⟨a.names,a.accepted,a.ordered,a.global,a.paths,a.safety,a.label,a.exactModel⟩,rest⟩

theorem ActionSites.unsafe_at {p : ActionSites} (v : Valid (p.model 0 1 4) "demo" src) :
    ∃ t,
      SiteAgreement p.binder p.stmt p.totals (p.init 0) (p.arms 1 4) p.writes src t ∧
      RestoredPath src t 2 ∧ predicate src.layout src.invariant (row "n" 2) = some false ∧
      expansion (successors src (row "n" 2)) = some ([1,3].map (row "n")) ∧
      ¬ SourceSafe src ∧ ¬ SafeC t.model.M :=
  Returns.unsafe_at (r := .standard p) (p := p) v

theorem GuardSites.unsafe_at {p : GuardSites} (v : Valid (p.model 0 1 4) "demo" src) :
    ∃ t,
      BoundAgreement (adjusted 0) (p.arms 1 4) p.writes src t ∧
      RestoredPath src t 2 ∧ predicate src.layout src.invariant (row "n" 2) = some false ∧
      expansion (successors src (row "n" 2)) = some ([1,3].map (row "n")) ∧
      ¬ SourceSafe src ∧ ¬ SafeC t.model.M := by
  obtain ⟨t,a,h⟩ := ActionSites.unsafe_at (p := .original p) v
  exact ⟨t,a.original,h⟩

theorem unsafe_pure :
    ∃ src t, Valid (adjustedModel 0 1 4) "demo" src ∧
      BoundAgreement (adjusted 0) (pureArms 1 4) pureWrites src t ∧
      RestoredPath src t 2 ∧ predicate src.layout src.invariant (row "n" 2) = some false ∧
      expansion (successors src (row "n" 2)) = some ([1,3].map (row "n")) ∧
      ¬ SourceSafe src ∧ ¬ SafeC t.model.M := by
  have z : observed (adjustedModel 0 1 4) 0 ([1,1,1].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,_⟩ := z
  obtain ⟨t,a⟩ := GuardSites.unsafe_at (p := .standard) v
  exact ⟨src,t,v,a⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
