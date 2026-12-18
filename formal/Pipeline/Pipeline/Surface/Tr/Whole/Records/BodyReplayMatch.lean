import Pipeline.Surface.Tr.Whole.Records.BodyReplayBlock

/-! F0019, #440. Match visits share the scrutinee and the source
arms. Each checker run schedules those arms independently. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx Problem)
open BodyLimits.Failure (visit)

variable {c : ScanCx} {b u a z h m t : St} {v r : V} {s : Span} {xs : List Arm}
    {d i j n : Nat} {x y : Expr} {w w' : Option Check.Ty} {leaf : Child} {err : Problem}

theorem Replayed.arm {q pos} (twice : Replayed c (.mk (.match_ x xs) s))
    (hit : Arm.mk q y pos ∈ xs) : Replayed c y := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,g,g',reg⟩ := twice
  obtain ⟨_,_,_,first,body,post⟩ := checkedBody one
  obtain ⟨_,_,_,second,body',post'⟩ := checkedBody two
  have left := ValueArms.entered (c := c) body reg.priorValid g (reg.sameUnit.trans reg.home)
    (post.trans (reg.between.trans (second.progressOwner.1.during.trans reg.tables))).toTables hit
  have right := ValueArms.entered (c := c) body' reg.valid g' reg.home (post'.trans reg.tables).toTables hit
  exact reg.piece (left.piece (.refl _) first body) (right.piece (.refl _) second body')

theorem ReplaySlot.scrutinee (slot : ReplaySlot b u a z x y t)
    (one : ValueRun (d+1) b (.mk (.match_ x xs) s) w h)
    (first : (Check.exprAt d x none).run b = .ok (v,u))
    (two : ValueRun (i+1) a (.mk (.match_ x xs) s) w' m)
    (second : (Check.exprAt i x none).run a = .ok (r,z)) :
    ReplaySlot b h a m (.mk (.match_ x xs) s) y t := by
  obtain ⟨_,_,body,_⟩ := one.body
  obtain ⟨_,_,body',post'⟩ := two.body
  refine ⟨slot.later.trans ((MatchSlot.valueAfter body' second).trans post'),
    fun _ => MatchSlot.costOf slot.cost,?_⟩
  intro mode n k start active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    obtain ⟨paid,_,_⟩ := MatchSlot.separate (k := k) rfl slot.cost room
    obtain ⟨old,held,finish⟩ := slot.protect start active paid
    obtain ⟨_,arms,clear⟩ := MatchSlot.separate (k := save k old) rfl slot.cost room
    refine ⟨old,one.finish body (MatchSlot.value body first held arms) clear,?_⟩
    intro prior flag
    obtain ⟨saved,snap⟩ := finish prior flag
    obtain ⟨_,arms',clear'⟩ := MatchSlot.separate (k := save k t) rfl slot.cost room
    exact ⟨two.finish body' (MatchSlot.value body' second saved arms') clear',snap⟩

theorem ReplayRegion.scrutinee (reg : ReplayRegion c b h a m (.mk (.match_ x xs) s))
    (one : ValueRun (d+1) b (.mk (.match_ x xs) s) w h)
    (first : (Check.exprAt d x none).run b = .ok (v,u))
    (two : ValueRun (i+1) a (.mk (.match_ x xs) s) w' m)
    (second : (Check.exprAt i x none).run a = .ok (r,z)) :
    ReplayRegion c b u a z x := by
  obtain ⟨_,_,body,post⟩ := one.body
  obtain ⟨_,_,body',post'⟩ := two.body
  exact ⟨reg.registry,reg.ready,reg.priorValid,reg.valid,reg.home,reg.owner,
    (MatchSlot.valueAfter body first).trans (post.trans reg.between),
    reg.sameUnit,reg.sameFlag,reg.sameOwner,
    (MatchSlot.valueAfter body' second).trans (post'.trans reg.tables),
    fun slot => reg.keep (slot.scrutinee one first two second)⟩

/-- The scanner visits the scrutinee before consulting its type.
A clash must surface there, before the match can report a missing type. -/
theorem scrutineeSite {g model}
    (hc : Check.checkModel g model true = .ok c.st)
    (gap : Frontier err i (.job c n (.value (.mk (.match_ x xs) s))))
    (bad : Child.run i (.job c n (.value (.mk (.match_ x xs) s))) = .error err) :
    BodyLimits.site c x.sp = .ok () := by
  cases i with
  | zero => cases gap
  | succ i =>
    change visit (i+1) c n (.value (.mk (.match_ x xs) s)) = .error err at bad
    rcases valueFailure hc bad with ⟨_,_,tag,_⟩ | good
    · rw [gap.missingRecord] at tag; contradiction
    rw [ValueBranch.matching.run (s := s) good.clean good.room,branchRun,ArmPlan.matchRun] at bad
    rcases failedBind bad with fail | ⟨_,pass,_⟩
    · exact cleanBeforeMissing hc gap.missingRecord (.inl fail)
    exact cleanBeforeMissing hc gap.missingRecord (.inr pass)

theorem Replayed.scrutinee (twice : Replayed c (.mk (.match_ x xs) s)) :
    Replayed c x ∧ ∀ {g model i n err}, Check.checkModel g model true = .ok c.st →
      Frontier err i (.job c n (.value (.mk (.match_ x xs) s))) →
      Child.run i (.job c n (.value (.mk (.match_ x xs) s))) = .error err → False := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,g,g',reg⟩ := twice
  obtain ⟨_,_,_,first,body,post⟩ := checkedBody one
  obtain ⟨_,_,_,second,body',post'⟩ := checkedBody two
  obtain ⟨_,_,_,_,l,_,_⟩ := ValueArms.checked (c := c) body reg.priorValid g
    (reg.sameUnit.trans reg.home)
    (post.trans (reg.between.trans (second.progressOwner.1.during.trans reg.tables))).toTables
  obtain ⟨_,_,_,_,r,_,_⟩ := ValueArms.checked (c := c) body' reg.valid g' reg.home
    (post'.trans reg.tables).toTables
  have child := reg.scrutinee first l second r
  refine ⟨TwiceAt.replayed (w := none) (w' := none)
    ⟨_,_,_,_,_,_,_,_,l,r,Index.Good.none,Index.Good.none,child⟩,?_⟩
  intro graph model i n err hc gap bad
  obtain ⟨_,_,same,_,absent⟩ := ValueArms.scrutineeGap reg.registry reg.ready body' reg.valid
    g' reg.home (post'.trans reg.tables).toTables gap
  rw [r] at same
  cases same
  rcases child.root l r with ⟨saved,_⟩ | clash
  · exact absent (MatchSlot.read r saved)
  exact (SiteLimit.instanceClash clash).rejects (scrutineeSite hc gap bad)

/-- Both the replay proof and the name proof follow the same source
arm, including the expected-type step on its body. -/
theorem matchStep {k next} {P : Expr → Prop}
    (scrutinee : P x) (arm : ∀ {q y pos}, Arm.mk q y pos ∈ xs → P y)
    (edge : ChildEdge i (.job c n (.value (.mk (.match_ x xs) s))) k next)
    (rest : ChildPath k next j leaf)
    (gap : Frontier err j leaf) :
    ∃ k fuel y, k < i ∧ P y ∧ ChildPath k (.job c fuel (.value y)) j leaf := by
  obtain ⟨depth,child⟩ := MatchSlot.source (act := false) edge
  cases depth
  rcases child with ⟨_,rfl⟩ | ⟨_,_,_,_,hit,rfl⟩
  · exact ⟨_,_,_,Nat.lt_succ_self _,scrutinee,rest⟩
  obtain ⟨_,tail⟩ := Operand.expected rest gap
  exact ⟨_,_,_,Nat.lt_succ_self _,arm hit,tail⟩

theorem matchDescent {P : Expr → Prop}
    (scrutinee : P x) (arm : ∀ {q y pos}, Arm.mk q y pos ∈ xs → P y)
    (localGap : ¬ Frontier err i (.job c n (.value (.mk (.match_ x xs) s))))
    (path : ChildPath i (.job c n (.value (.mk (.match_ x xs) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k fuel y, k < i ∧ P y ∧ ChildPath k (.job c fuel (.value y)) j leaf := by
  cases path with
  | here => exact False.elim (localGap gap)
  | down edge rest => exact matchStep scrutinee arm edge rest gap

theorem Replayed.matchPath {g model} (twice : Replayed c (.mk (.match_ x xs) s))
    (hc : Check.checkModel g model true = .ok c.st)
    (bad : Child.run i (.job c n (.value (.mk (.match_ x xs) s))) = .error err)
    (path : ChildPath i (.job c n (.value (.mk (.match_ x xs) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k fuel y, k < i ∧ Replayed c y ∧ ChildPath k (.job c fuel (.value y)) j leaf :=
  matchDescent (P := Replayed c) twice.scrutinee.1 (fun hit => twice.arm hit)
    (fun stop => twice.scrutinee.2 hc stop bad) path gap

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
