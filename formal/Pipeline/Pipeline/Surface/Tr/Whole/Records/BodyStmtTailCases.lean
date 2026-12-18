import Pipeline.Surface.Tr.Whole.Records.BodyStmtPending

/-! F0019, #440. A resolution slot reserved by the final else call
cannot be written by an earlier arm or by any of the call's children. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Branches
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyLimits.Occurrence Sites
open BodyLimits (RequestRoots Scanned)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {st b z u a : St} {rs : RequestRoots st} {S : Ty} {Γ : TyEnv} {c : Cx}
  {d j n l : Nat} {e : SExpr} {sp : Span} {v : V} {k : String}
  {recv : Option SExpr} {args : List _root_.Surface.Arg}

private abbrev Watching (c : Cx) (sp : Span) (k : String) (m : Slots.Mode) :=
  Ordinary.State ⟨⟨c.unit,sp,k,true⟩,m,false⟩

private structure Preserved (c : Cx) (sp : Span) (k : String) (b z : St) : Prop where
  mono : Hit c sp k z → Hit c sp k b
  plain : ∀ {m}, Watching c sp k m b → z.resAt.get? (c.unit,sp.lo,sp.hi) ≠ some (.fn k)

private theorem values (c : Cx) (sp : Span) (k : String) (d : Nat) :
    Apart.Values ⟨c.key,c.unit,sp,k⟩ d := by
  intro depth _ x w clear s t v run late
  apply Classical.byContradiction
  intro early
  exact Sites.noChange (c := c) (sp := sp) (k := k)
    ⟨x,depth,w,s,v,t,clear,run,early,late⟩

private theorem arguments {m}
    (receiver : ∀ r, recv = some r → AtMost (resolution sp) (visit n (.expr r)) 0)
    (argsClear : ∀ x ∈ args, AtMost (resolution sp) (argSites n x) 0)
    (path : Calls.Children recv args b z) :
    (Hit c sp k z → Hit c sp k b) ∧
    (Watching c sp k m b → Watching c sp k m z) := by
  induction path with
  | refl => exact ⟨id,id⟩
  | @receiver x d s v t loc run =>
    have room := receiver _ loc
    exact ⟨(values c sp k d).here _ _ ⟨_,room⟩ run,fun h =>
      ((Ordinary.step d).exprAt _ _ (Ordinary.child.expr fun _ => room) h run).1⟩
  | @argument _ x d _ s v t mem run =>
    have room := argsClear _ mem
    exact ⟨(values c sp k d).here _ _ ⟨_,room⟩ run,fun h =>
      ((Ordinary.step d).exprAt _ _ (Ordinary.child.expr fun _ => room) h run).1⟩
  | @ensure d i _ _ run =>
    constructor
    · unfold Hit
      rw [Calls.Setup.ensure d i run]
      exact id
    · exact fun h => ((Ordinary.step d).ensureMonoAt _ h run).1
  | trans _ _ left right =>
    exact ⟨fun h => left.1 (right.1 h),fun h => right.2 (left.2 h)⟩

private theorem skipped (site : Calls.CallSite e sp recv args)
    (probe : (Check.actionCallAt j e).run b = .ok (none,u))
    (expr : (Check.exprAt j e (some rs.state)).run u = .ok (v,z))
    (skip : Calls.MaySkip j u (some rs.state) e) (allowed : ¬ Calls.Veto e)
    (room : AtMost (resolution sp) (visit n (.expr e)) 1) : Preserved c sp k b z := by
  obtain ⟨receiver,argsClear⟩ := (callee site n).2 room
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr expr
  have path : Calls.Children recv args b mid := by
    refine (Calls.probeChildren site skip probe).trans ?_
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      cases i with
      | zero => cases site <;> rw [Check.exprBodyAt.eq_def] at body <;> cases body
      | succ i =>
        apply Calls.builtinChildren site skip _ body
        rintro _ _ _ rfl
        exact allowed
  obtain ⟨plain,mono⟩ := Calls.wrapperTables trace
  constructor
  · unfold Hit
    rw [mono]
    exact (arguments (c := c) (k := k) (m := Slots.Mode.ofState b) receiver argsClear path).1
  · intro m h
    rw [plain]
    exact ((arguments receiver argsClear path).2 h).stored rfl

private structure Reserved (c : Cx) (sp : Span) (k : String) (e : SExpr) (b z : St) : Prop where
  paid : ∀ n, AtLeast (resolution sp) (visit n (.expr e)) 1
  safe : ∀ {n}, AtMost (resolution sp) (visit n (.expr e)) 1 → Preserved c sp k b z

private theorem Reserved.prev {test yes pos}
    (h : Reserved c sp k e a z)
    (guard : (Check.exprAt d test (some .bool)).run b = .ok (v,u))
    (body : (Check.stepBlockAt d yes rs.state).run u = .ok ((),a)) :
    Reserved c sp k (.mk (.if_ test yes (some e)) pos) b z := by
  constructor
  · intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ n =>
      rw [BodyLimits.Occurrence.visit.eq_def]
      exact AtLeast.seq mark (AtLeast.seq Sites.node (AtLeast.seq Sites.node (h.paid n)))
  · intro n room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [BodyLimits.Occurrence.visit.eq_def] at room
      dsimp only at room
      have rest := (room.split mark (AtLeast.seq Sites.node (AtLeast.seq Sites.node (h.paid n)))).2
      obtain ⟨cond,arms⟩ := rest.split Sites.node (AtLeast.seq Sites.node (h.paid n))
      obtain ⟨branch,later⟩ := arms.split Sites.node (h.paid n)
      have final := h.safe later
      have val := values c sp k d
      constructor
      · intro hit
        exact val.here _ _ ⟨_,cond⟩ guard
          ((Apart.tail d val).2.1 _ _ ⟨_,branch⟩ body (final.mono hit))
      · intro m start
        have first := ((Ordinary.step d).exprAt _ _
          (Ordinary.child.expr fun _ => cond) start guard).1
        exact final.plain (((Ordinary.step d).stepBlockAt _ _
          (Ordinary.child.block fun _ => branch) first body).1)

private theorem Path.reserved (path : Path rs S Γ c d z n l b e)
    (h : Reserved c sp k e b z) :
    ∃ b₀ e₀ n₀, ActionReached rs (d+1) rs.state b₀ [] e₀ z n₀ Γ c
      (Alg.act .empty S) (Out.top S) ∧ Reserved c sp k e₀ b₀ z := by
  induction path with
  | root here _ => exact ⟨_,_,_,here,h⟩
  | next _ guard body ih => exact ih (h.prev guard body)

private theorem Preserved.prefix {ss xs}
    (h : Preserved c sp k b z) (prev : Before d a ss b xs)
    (room : ∀ x ∈ ss, AtMost (resolution sp) (Slots.statements n x) 0) :
    Preserved c sp k a z := by
  have advance {m} (start : Watching c sp k m a) : Watching c sp k m b := by
    clear h
    induction prev with
    | here => exact start
    | next pre head ih =>
      obtain ⟨_,eq⟩ := Sites.preceding pre
      exact ((Ordinary.step d).stepStmtAt _ (Ordinary.child.stmt fun _ =>
        room _ (by rw [eq]; simp)) ih head).1
  refine ⟨?_,fun start => h.plain (advance start)⟩
  intro hit
  have last := h.mono hit
  clear h advance
  induction prev with
  | here => exact last
  | next pre head ih =>
    obtain ⟨_,eq⟩ := Sites.preceding pre
    exact ih (Apart.statement (values c sp k d) (room _ (by rw [eq]; simp)) head last)

private theorem Reserved.exclude
    (selected : BodyLimits.roots st = .ok rs)
    (here : ActionReached rs d rs.state b [] e z n Γ c (Alg.act .empty S) (Out.top S))
    (h : Reserved c sp k e b z) : c.resAtRec c.unit sp ≠ some (.fn k) := by
  obtain ⟨_,_,hc⟩ := here.site.checked
  obtain ⟨w⟩ := checkedHistory hc
  obtain ⟨ph⟩ := phases w
  obtain ⟨i,q,ss,loc,start,finish,atQ,action,key,unit,body,entered,prev,run,leave⟩ :=
    atRoot w selected here
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp atQ.position
  have mem := List.mem_of_getElem? pos
  have row := Slots.lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  have home : c.unit = Slots.home v.job :=
    unit.symm.trans ((Log.visitLog (w.completed v mem)).block _ hit).1
  have src := row.source
  have lt := row.unit
  rw [← (row.block _ hit).2.1] at src
  rw [← home] at src lt
  have inj := BodyLimits.roots_spanInjective selected
  have paid : AtLeast (resolution sp) (Slots.bodySites q.item) 1 := by
    rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,Slots.blockSites]
    exact AtLeast.seq (many fun _ => Sites.stmt) (h.paid _)
  have room := Sites.source (k := resolution sp) inj lt src
  rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,Slots.blockSites] at room
  obtain ⟨before,tail⟩ := room.split (many fun _ => Sites.stmt) (h.paid _)
  have keep := (h.safe tail).prefix prev (before.each fun _ => Sites.stmt)
  have ordinary : st.resAt.get? (c.unit,sp.lo,sp.hi) ≠ some (.fn k) := by
    refine Sites.noOrdinary selected ph atQ action unit paid (Sites.outside inj lt src paid) ?_
    intro mode endState entry checked _
    rw [run] at checked; cases checked
    have first := (Ordinary.Safe.enter entry entered).1
    cases leave
    exact keep.plain first
  have mono : st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) ≠ some (.fn k) := by
    obtain ⟨empty,same⟩ := Log.blockBoundary selected atQ run
    intro final
    rw [key,same] at final
    have late : Hit c sp k z := by
      unfold Hit
      rw [key]
      cases leave
      exact final
    have early := keep.mono late
    unfold Hit at early
    rw [key] at early
    cases entered
    rw [empty] at early
    contradiction
  unfold Cx.resAtRec
  rw [here.site.finalState]
  cases eq : st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) with
  | none => exact ordinary
  | some r => rw [eq] at mono; exact mono

/-- Without a write by the call itself, there is no inherited function
resolution in either the specialized or the ordinary table. -/
theorem silent (selected : BodyLimits.roots st = .ok rs)
    (last : Last rs S Γ c d z (j+1) n l b e)
    (probe : (Check.actionCallAt j e).run b = .ok (none,u))
    (expr : (Check.exprAt j e (some rs.state)).run u = .ok (v,z))
    (site : Calls.CallSite e sp recv args)
    (skip : Calls.MaySkip j u (some rs.state) e) (allowed : ¬ Calls.Veto e) :
    c.resAtRec c.unit sp ≠ some (.fn k) := by
  have h : Reserved c sp k e b z :=
    ⟨fun n => (callee site n).1,skipped site probe expr skip allowed⟩
  obtain ⟨_,_,_,here,reserved⟩ := last.path.reserved h
  exact reserved.exclude selected here

open BodyLimits.Failure (boundKey)

/-- A negative action probe agrees with both dispatches. The scanner
reads callables and the translator reads the declaration kind. -/
theorem negative (modes : BodySound.Modes) (selected : BodyLimits.roots st = .ok rs)
    (last : Last rs S Γ c d z (j+1) n l b e)
    (probe : (Check.actionCallAt j e).run b = .ok (none,u)) :
    boundKey (scanCx c) e = none ∧ calledAction c e = none := by
  by_cases has : ∃ sp recv args, Calls.CallSite e sp recv args
  · obtain ⟨sp,recv,args,site⟩ := has
    have frame := last.path.frame modes selected
    have interval := last.path.interval selected
    have ordinary : BodyExpr.Ordinary e := by cases site <;> trivial
    rcases BodyExpr.stepValue last.run ordinary with
      ⟨_,_,hit⟩ | ⟨_,v,miss,i,raw,mid,eq,trace⟩
    · rw [probe] at hit; cases hit
    rw [probe] at miss
    cases miss
    obtain ⟨_,_,_,expr⟩ := trace.continuation
    rw [← eq] at expr
    have pureCall : ∀ k, c.resAtRec c.unit sp = some (.fn k) →
        ∃ ps t, c.st.callables.get? k = some (.fn ps t) := by
      intro k found
      obtain ⟨clear,allowed⟩ := clean site (last.path.scan selected)
      by_cases skip : Calls.MaySkip j u (some rs.state) e
      · exact (silent selected last probe expr site skip (allowed found) found).elim
      · exact interval.regular frame probe site expr skip clear found
    obtain ⟨key,miss⟩ := site.value last.path.checked selected frame.finalState pureCall
    exact ⟨by cases site <;> exact key,miss⟩
  · exact ⟨noKey has,(Calls.noSite has (scanCx c) c).2⟩

variable {σ : Ty}

private theorem valueLeaf
    (ordinary : BodyExpr.Ordinary e) (negative : calledAction c e = none)
    (value : ∃ t, tr (n-1) .empty Γ c e = .ok ⟨σ,t⟩) :
    LeafChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ j l n b z e := by
  unfold LeafChildren
  split
  · contradiction
  · split
    · exact fun _ _ _ => value
    · intro _ _
      obtain ⟨k,s⟩ := e
      cases k <;> first | contradiction | simp only [StepTerms,CallTerms,negative]; exact value

theorem ordinaryLeaf (modes : BodySound.Modes) (selected : BodyLimits.roots st = .ok rs)
    (children : Leaves rs S) (last : Last rs S Γ c d z (j+1) n l b e)
    (ordinary : BodyExpr.Ordinary e) (layout : Front.lay st Front.layDepth rs.state = some σ) :
    LeafChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ (j+1) l n b z e := by
  have frame := last.path.frame modes selected
  have scan := last.path.scan selected
  rcases BodyExpr.stepValue last.run ordinary with ⟨call,u,probe⟩ | ⟨u,v,probe,i,raw,mid,eq,trace⟩
  · obtain ⟨ok,key,sig,sp,recv,args,f,home,site,called,item⟩ := last.positive selected frame probe
    have invoke := children.invoke last frame probe site scan layout ok key sig item called
    cases site <;> simp only [LeafChildren,BodyLimits.directValue,StepTerms,CallTerms,called] <;> exact fun _ _ => invoke
  · have after := last.after ordinary probe
    have pair : Scanned (l-1) (scanCx c) (n-1) (.value e) ∧ calledAction c e = none := by
      by_cases form : BodySound.CallForm e
      · obtain ⟨key,negative⟩ := negative modes selected last probe
        exact ⟨negativeScan form key scan,negative⟩
      · have plain : BodyLimits.directValue e.k = true := by
          obtain ⟨kind,s⟩ := e
          cases kind <;> first | rfl | exact False.elim (form trivial) | contradiction
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt scan.actionRoom)
        obtain ⟨p,rfl,seen⟩ := scan.stateValue plain
        exact ⟨seen,(BodySound.plainProbe (c := c) form probe).2.2⟩
    obtain ⟨_,_,_,read⟩ := trace.continuation
    rw [← eq] at read
    exact valueLeaf (rs := rs) ordinary pair.2 (children.value last after probe
      (frame.transport (BodyExpr.probePreserves probe)) read pair.1 (trace.expectedLayout.trans layout))

theorem ends (modes : BodySound.Modes) (selected : BodyLimits.roots st = .ok rs)
    (forks : Forks rs S) (children : Leaves rs S) : Ends rs S := by
  intro Γ c d z j n l b e σ last layout
  have run := last.run
  cases j with
  | zero => rw [Check.stepAt.eq_1] at run; contradiction
  | succ j =>
    by_cases ordinary : BodyExpr.Ordinary e
    · exact ordinaryLeaf modes selected children last ordinary layout
    have frame := last.path.frame modes selected
    have scan := last.path.scan selected
    have leaf := last.leaf
    obtain ⟨kind,s⟩ := e
    cases kind <;> try exact False.elim (ordinary trivial)
    case if_ => contradiction
    case quant q _ _ =>
      cases q <;> first | exact False.elim (ordinary trivial) | rw [Check.stepAt.eq_def] at run; contradiction
    case block q =>
      obtain ⟨xs,tail,pos⟩ := q
      rw [LeafChildren]
      exact fun body seen => forks.nested (.finalArm last) frame body seen
    all_goals
      simp only [LeafChildren,BodyLimits.directValue]
      exact fun _ _ => children.choice last frame trivial scan layout

theorem tail (modes : BodySound.Modes) (selected : BodyLimits.roots st = .ok rs)
    (forks : Forks rs S) (children : Leaves rs S)
    (here : ActionReached rs (d+1) rs.state b [] e z n Γ c (Alg.act .empty S) (Out.top S))
    (pending : BodySound.PendingStep d b e) (layout : Front.lay st Front.layDepth rs.state = some σ) :
    TailChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ d n b z e := by
  have path := Path.root here pending
  have run : (Check.stepAt (d+1) e rs.state).run b = .ok ((),z) := here.run
  have last : Ends rs S := ends modes selected forks children
  unfold TailChildren
  split
  · rename_i t yes other eq
    cases e
    cases eq
    exact chain modes selected forks last layout run path (fun _ h => h)
  · rename_i plain
    refine last (d := d) ⟨path,rfl,?_,run⟩ layout
    unfold NonIf
    split
    · rename_i eq
      exact False.elim (plain _ _ _ eq)
    · trivial

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Branches
