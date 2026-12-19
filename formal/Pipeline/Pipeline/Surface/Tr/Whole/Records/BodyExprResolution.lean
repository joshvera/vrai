import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage
import Pipeline.Surface.Tr.Whole.Records.BodyGenericCall
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueTables

/-! F0019, #440. Preserve the resolution written at the path span.
The ordinary table replaces a previous entry. A specialized check keeps
the first one. Both must agree with the selected, conflict-free read. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V Res)
open BodyHistory.Pass
variable {st b a z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {sp : Span} {r : Res}

/-- A clean final instance read also excludes an earlier clash. If a
specialized write were missing at the end, the missing entry itself
would be uncontested and the write would have to be present. -/
theorem ResolutionAt.ofWrite
    (write : ResFrame.Wrote a z (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,sp.lo,sp.hi) r)
    (later : ResFrame z c.st)
    (free : (z.inMono || z.synthetic) = false →
      c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) = none)
    (clean : ScanTrace.CleanName c sp) : ResolutionAt c sp z := by
  unfold ScanTrace.CleanName at clean
  rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?] at clean
  unfold ResolutionAt Cx.resAtRec
  split
  · rename_i mono
    rw [ite_eq_left mono] at write
    have hit := write.later later
    cases read : c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) with
    | none => exact nomatch read.symm.trans (hit.2 (.inr read))
    | some x =>
      rw [read] at clean
      have ok : Uncontested c.st (some c.key) (c.unit,sp.lo,sp.hi) := .inl clean
      have earlier := (later _ _ ok).1
      have prior := write.2 earlier
      exact ⟨earlier.resolve_right (by simp [prior]),
        prior.trans ((hit.2 ok).symm.trans read)⟩
  · rename_i plain
    rw [ite_eq_right plain] at write
    have empty := free (Bool.eq_false_iff.mpr plain)
    rw [empty] at clean ⊢
    have ok : Uncontested c.st none (c.unit,sp.lo,sp.hi) := .inl clean
    exact (write.2 (later _ _ ok).1).trans ((write.later later).2 ok).symm

open BodyLayout.PathVisit
variable {p : _root_.Surface.Path} {kind : ExprKind} {d n : Nat}
  {w : Option Check.Ty} {v : V} {e : SExpr}

/-- Constants can continue through a declaration check after noteRes.
Use the resolution frame of that tail as part of the path write. -/
theorem PathForm.bodyWrites (form : PathForm p kind) :
    Writes p.span (Check.exprBodyAt d (.mk kind sp) w) := by
  cases d with
  | zero => rw [Check.exprBodyAt]; intro b v z run; contradiction
  | succ d =>
    cases form with
    | member => exact genericWrites
    | simple =>
      rw [Check.exprBodyAt.eq_def]
      dsimp only [Expr.k]
      cases d with
      | zero => rw [Check.pathExprAt]; intro b v z run; contradiction
      | succ d => exact plainWrites

theorem VisitPath.pathWrite (path : ValuePath rs c (d+2) b (.mk kind sp) w n)
    (selected : BodyLimits.roots st = .ok rs) (form : PathForm p kind)
    (body : (Check.exprBodyAt d (.mk kind sp) w).run b = .ok (v,z)) :
    ∃ a r, ResFrame.Wrote a z (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,p.span.lo,p.span.hi) r := by
  obtain ⟨a,r,u,pre,_,_,note,post,mode⟩ := form.bodyWrites body
  have owner := ((Lexical.step d).exprBodyAt _ _).run body
  have same := Prod.mk.inj mode
  have active := pre.record.trans (path.facts selected).recording.1
  have unit := pre.cur.trans (path.facts selected).caller
  have key := same.1.symm.trans (owner.2.trans path.owner)
  refine ⟨a,r,?_⟩
  rw [same.2,← unit]
  split
  · exact (ResFrame.specialized note active (by assumption) key).later post.during.resolutions
  · exact (ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later
      post.during.resolutions

/-- Ordinary writes need the absence of an instance entry at the
same name. The committed visit excludes all such entries for this
owner, even when the path and expression have different spans. -/
theorem Anchored.noShadow (site : Anchored rs c (d+2) b e w)
    (path : ValuePath rs c (d+2) b e w n)
    (selected : BodyLimits.roots st = .ok rs)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,z))
    (plain : (z.inMono || z.synthetic) = false) :
    ∀ loc, c.st.monoRes.get? (c.key,loc) = none := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  obtain ⟨full,⟨y,out,run⟩,_,_,_,_,root,lift⟩ := site
  have value : BodyLayout.ValueRun d b e w out := by
    cases full
    · exact ⟨_,.inr run⟩
    · exact ⟨_,.inl run⟩
  have nested : During b e
      (if full then Check.exprAt (d+2) e w else Check.exprInnerAt (d+2-1) e w) e out := by
    cases full
    · exact InnerNested.here run
    · exact Nested.here run
  obtain ⟨state,_,q,_,saved⟩ := root.committed h selected (lift nested)
  have mode := Prod.mk.inj (value.afterBody body).2
  have same := ((Lexical.step d).exprBodyAt _ _).run body
  have key : c.key = q.key := Option.some.inj
    ((mode.1.trans (same.2.trans path.owner)).symm.trans saved.owner)
  rw [state,key]
  exact saved.noShadow (mode.2.trans plain)

theorem VisitPath.resolution (path : ValuePath rs c (d+2) b (.mk kind sp) w n)
    (selected : BodyLimits.roots st = .ok rs) (scan : ScanTrace rs c)
    (form : PathForm p kind)
    (body : (Check.exprBodyAt d (.mk kind sp) w).run b = .ok (v,z))
    (later : ResFrame z c.st) : ResolutionAt c p.span z := by
  obtain ⟨_,_,write⟩ := path.pathWrite selected form body
  exact .ofWrite write later (fun plain => path.anchored.noShadow path selected body plain _)
    (scan.pathClean form path)


open BodyHistory
open BodyStmt (Suffixes)
variable {g : Graph} {model : String}

/-- The ordinary recording interval and generic type cache refer to
the same pair of states. Instance creation can extend both tables. -/
structure ExitHistory (a z : St) : Prop extends Pass.During a z where
  instances : ∀ k v, a.monoTypes.lookup k = some v → z.monoTypes.lookup k = some v

theorem ExitHistory.refl (b : St) : ExitHistory b b := ⟨.refl _,fun _ _ hit => hit⟩

theorem ExitHistory.trans {b a z : St} (pre : ExitHistory b a) (post : ExitHistory a z) :
    ExitHistory b z :=
  ⟨pre.toDuring.trans post.toDuring, fun k v hit => post.instances k v (pre.instances k v hit)⟩

theorem ExitHistory.checked {b z : St} {α : Type} {f : Check.M α} {x : α}
    (run : f.run b = .ok (x,z)) (tables : Pass.Safe f) (log : BodyStmt.Log.Safe f) :
    ExitHistory b z :=
  ⟨(tables.progress (b := true) run).during,(log.run run).instances⟩

/-- Use the statement interval after the same selected suffix for
both the resolution tables and the generic instance cache. -/
theorem boundarySuffix {act ss tail Γ}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail act d b ss n Γ c) :
    ∃ z out, Suffixes d (if act then rs.state else .bool) tail z act out b ss ∧
      ExitHistory z st := by
  obtain ⟨history⟩ := checkedHistory checked
  have plain : b.structLets = false :=
    congrArg (fun f => f.2.2) (VisitFacts.statement history selected path).modes
  have final : c.st = st := by
    clear plain
    induction path with
    | root entry _ => exact (requestedCaller entry.requested).1
    | suffix _ _ move ih => exact (congrArg Cx.st (BodyStmt.moveCaller move)).trans ih
  obtain ⟨_,_,z,post,run⟩ := path.indexes history selected
  have last : ExitHistory z c.st := ⟨post.during,post.retained.instances⟩
  rw [final] at last
  cases act with
  | true => exact ⟨_,_,BodyStmt.actionSuffixes plain run,last⟩
  | false =>
    obtain ⟨_,body⟩ := run
    exact ⟨_,_,BodyStmt.valueSuffixes plain body,last⟩

theorem ExitHistory.expr (run : (Check.exprAt d e w).run b = .ok (v,z)) : ExitHistory b z :=
  .checked run ((Pass.step d).exprAt _ _) ((BodyStmt.Log.step d).exprAt _ _)

private theorem suffixAfter {ret tail act out ss}
    (trace : Suffixes d ret tail z act out b ss) : ExitHistory b z := by
  have h := Pass.step d
  have log := BodyStmt.Log.step d
  induction trace with
  | value run => exact .checked run (h.exprAt _ _) (log.exprAt _ _)
  | action run => exact .checked run (h.stepAt _ _) (log.stepAt _ _)
  | @cons step _ _ _ stmt _ head _ _ ih =>
    apply ExitHistory.trans _ ih
    refine .checked head ?_ ?_
    · split
      · exact h.stepStmtAt _
      cases stmt <;> unfold BodyStmt.binding <;> checker_effect
    · split
      · exact log.stepStmtAt _
      cases stmt <;> unfold BodyStmt.binding <;> check_log

def Followed (st : St) (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty) : Prop :=
  ∃ v z, (Check.exprAt d e w).run b = .ok (v,z) ∧ ExitHistory z st

theorem Boundary.followed (root : Boundary rs c d b e w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) : Followed st d b e w := by
  cases root with
  | predicate path =>
    obtain ⟨_,_,trace,post⟩ := boundarySuffix checked selected path
    cases trace with
    | value run => exact ⟨_,_,run,post⟩
  | binding path =>
    obtain ⟨_,_,trace,post⟩ := boundarySuffix checked selected path
    cases trace with
    | cons _ head rest =>
      cases head with
      | value ann run pat _ _ =>
        cases ann
        exact ⟨_,_,run,(ExitHistory.checked pat ((Pass.step d).letPatternAt _ _ _)
          ((BodyStmt.Log.step d).letPatternAt _ _ _)).trans
          ((suffixAfter rest).trans post)⟩
  | matching path =>
    obtain ⟨_,_,trace,post⟩ := boundarySuffix checked selected path
    cases trace with
    | cons _ head rest =>
      cases head with
      | matching run pat miss =>
        exact ⟨_,_,run,(ExitHistory.checked pat ((Pass.step d).patternAt _ _ _)
          ((BodyStmt.Log.step d).patternAt _ _ _)).trans
          ((ExitHistory.checked miss (Pass.Safe.missing _ _) (BodyStmt.Log.Safe.missing _ _)).trans
            ((suffixAfter rest).trans post))⟩
  | action site =>
    cases site with
    | guard path =>
      obtain ⟨_,_,trace,post⟩ := boundarySuffix checked selected path
      cases trace with
      | cons _ head rest =>
        cases head with
        | guard run => exact ⟨_,_,run,(suffixAfter rest).trans post⟩
    | returned path ordinary miss =>
      obtain ⟨_,_,trace,post⟩ := boundarySuffix checked selected path
      cases trace with
      | action run =>
        obtain ⟨_,expr⟩ := returnedValue ordinary miss run
        exact ⟨_,_,expr,post⟩

/-- From the expression body to either the intrinsic exit or the
full exit, only recording and expected-value checks remain. -/
theorem ExitHistory.value (exit : BodyLayout.ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,a)) : ExitHistory a z := by
  have inner {r u} (run : (Check.exprInnerAt (d+1) e w).run b = .ok (r,u)) :
      ExitHistory a u := by
    rw [Check.exprInnerAt.eq_def] at run
    dsimp -zeta only at run
    obtain ⟨_,_,hit,last⟩ := bindRun run
    rw [body] at hit
    cases hit
    exact .checked last (by checker_effect) (by check_log)
  obtain ⟨_,full | raw⟩ := exit
  · rw [Check.exprAt] at full
    obtain ⟨_,_,first,last⟩ := bindRun full
    exact (inner first).trans (.checked last (Pass.Safe.expectedV _ _ _)
      (BodyStmt.Log.Safe.expectedV _ _ _))
  exact inner raw

set_option maxHeartbeats 1200000 in
theorem ExitHistory.scrutinee {arms sv}
    (body : (Check.exprBodyAt (d+1) (.mk (.match_ e arms) sp) w).run b = .ok (v,z))
    (first : (Check.exprAt d e none).run b = .ok (sv,a)) : ExitHistory a z := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  obtain ⟨_,_,checked,rest⟩ := bindRun body
  rw [first] at checked
  cases checked
  have _ih := BodyStmt.Log.step d
  exact .checked rest (by have _ih := Pass.step d; checker_effect) (by check_log)

theorem ExitHistory.fields {fs gs}
    (rows : BodyRecords.RowChecks d fs b gs z) : ExitHistory b z := by
  induction rows with
  | nil => exact .refl _
  | cons _ checked _ ih =>
    apply ExitHistory.trans _ ih
    cases checked with
    | explicit run => exact .checked run ((Pass.step d).exprAt _ _) ((BodyStmt.Log.step d).exprAt _ _)
    | shorthand run _ =>
      exact .checked run ((Pass.step d).pathExprAt _ _) ((BodyStmt.Log.step d).pathExprAt _ _)

theorem ExitHistory.initializers {fs gs}
    (rows : Initializers d fs b gs z) : ExitHistory b z := by
  induction rows with
  | nil => exact .refl _
  | cons _ run _ ih =>
    exact (ExitHistory.checked run ((Pass.step d).exprAt _ _)
      ((BodyStmt.Log.step d).exprAt _ _)).trans ih

set_option maxHeartbeats 900000 in
theorem ExitHistory.close {sites first vs last}
    (run : (BodyLayout.Conditions.close sites first vs last).run b = .ok (v,z)) :
    ExitHistory b z :=
  .checked run BodyLayout.Conditions.closePass (by unfold BodyLayout.Conditions.close; check_log)

/-- The depth index is that of the full wrapper. This statement
also applies to probes that stop just after intrinsic typing. -/
structure ExitInterval (st : St) (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty) : Prop where
  after : ∀ {i v z}, d = i+2 → (Check.exprBodyAt i e w).run b = .ok (v,z) → ExitHistory z st

theorem ExitInterval.ofFull (run : (Check.exprAt d e w).run b = .ok (v,z))
    (post : ExitHistory z st) : ExitInterval st d b e w := by
  constructor
  rintro i y u rfl body
  have exit : BodyLayout.ValueRun i b e w z := ⟨_,.inl run⟩
  exact (ExitHistory.value exit body).trans post

theorem ExitInterval.ofInner (run : (Check.exprInnerAt (d+1) e w).run b = .ok (v,z))
    (post : ExitHistory z st) : ExitInterval st (d+2) b e w := by
  constructor
  intro i y u eq body
  cases eq
  have exit : BodyLayout.ValueRun d b e w z := ⟨_,.inr run⟩
  exact (ExitHistory.value exit body).trans post

theorem ExitInterval.body (later : ExitInterval st (d+2) b e w)
    (path : ValuePath rs c (d+2) b e w n) :
    ∃ v z, (Check.exprBodyAt d e w).run b = .ok (v,z) ∧ ExitHistory z st := by
  obtain ⟨_,_,run⟩ := path.anchored.bodyRun
  exact ⟨_,_,run,later.after rfl run⟩

/-- The first interval not accounted for must be a nested visit.
At larger checker depths the parent body and its continuation
are both available, including under a different lexical context. -/
structure IntervalGap (rs : BodyLimits.RequestRoots st) (d : Nat)
    (b : St) (e : SExpr) (w : Option Check.Ty) : Prop where
  nested : d + 3 < checkDepth
  missing : ¬ ExitInterval st d b e w
  parents : ∀ {cx j s p t m}, d < j → ValuePath rs cx j s p t m → ExitInterval st j s p t

theorem VisitPath.intervalOfGaps (selected : BodyLimits.roots st = .ok rs)
    (other : ∀ {cx i s p t m}, ValuePath rs cx (i+2) s p t m →
      IntervalGap rs (i+2) s p t → False)
    (visit : ValuePath rs c (d+2) b e w n) : ExitInterval st (d+2) b e w := by
  have covered (k : Nat) : ∀ {cx j s p t m}, 2 ≤ j → checkDepth ≤ j+k →
      ValuePath rs cx j s p t m → ExitInterval st j s p t := by
    induction k with
    | zero =>
      intro cx j s p t m _ bound path
      exact False.elim (Nat.not_le_of_lt path.location.1 (by simpa using bound))
    | succ k ih =>
      intro cx j s p t m enough bound path
      obtain ⟨i,rfl⟩ : ∃ i, j = i + 2 := ⟨j-2,by omega⟩
      rcases path.location.2 rfl with ⟨root,_⟩ | nested
      · obtain ⟨_,_,checked⟩ := path.checkedModel
        obtain ⟨_,_,run,post⟩ := root.followed checked selected
        exact .ofFull run post
      apply Classical.byContradiction
      intro missing
      apply other path
      refine ⟨nested,missing,?_⟩
      intro child d start x hint fuel less visit
      exact ih (by omega) (by omega) visit
  exact covered checkDepth (by omega) (by omega) visit

variable {x l r : SExpr} {t : Option Check.Ty}

theorem IntervalGap.single (gap : IntervalGap rs d b e none)
    (parent : ValuePath rs c (d+3) b (.mk kind sp) w n)
    (form : BodyLayout.Operand.Single kind e)
    (scan : ∀ i, kind ≠ .unary .neg (.mk (.int i) e.sp)) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,run⟩ := form.visit scan body
  exact gap.missing (.ofFull run post)

theorem IntervalGap.field {f} (gap : IntervalGap rs d b e none)
    (parent : ValuePath rs c (d+3) b (.mk (.field e f) sp) w n) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,_,_,run,_,_,finish⟩ := fieldRun body
  apply gap.missing
  cases finish with
  | stored _ _ same => cases same; exact .ofFull run post
  | derived _ _ note =>
    exact .ofFull run ((ExitHistory.checked note (Pass.Safe.noteRes _ _)
        (BodyStmt.Log.Safe.noteRes _ _)).trans post)

theorem IntervalGap.scrutinee {arms} (gap : IntervalGap rs d b e none)
    (parent : ValuePath rs c (d+3) b (.mk (.match_ e arms) sp) w n) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,run,_⟩ := matchRun body
  exact gap.missing (.ofFull run ((ExitHistory.scrutinee body run).trans post))

theorem IntervalGap.indexed (gap : IntervalGap rs d b l none)
    (parent : ValuePath rs c (d+3) b (.mk (.index l r) sp) w n) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,_,_,run,_,key⟩ := indexRun body
  exact gap.missing (.ofFull run ((ExitHistory.expr key).trans post))

theorem IntervalGap.indexKey {k ty} (gap : IntervalGap rs d a r (some k))
    (parent : ValuePath rs c (d+3) b (.mk (.index l r) sp) w n)
    (base : (Check.exprAt d l none).run b = .ok (v,a)) (dom : Domain ty v.ty k) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,_,_,run,domain,key⟩ := indexRun body
  rw [base] at run
  cases run
  generalize v.ty = baseTy at dom domain
  cases dom <;> cases domain <;> exact gap.missing (.ofFull key post)

theorem ExitInterval.endpoint {incl}
    (body : (Check.exprBodyAt (d+1) (.mk (.range l r incl) sp) w).run b = .ok (v,z))
    (post : ExitHistory z st)
    (pos : (e = l ∧ a = b) ∨
      (e = r ∧ ∃ y, (Check.exprAt d l (some .int)).run b = .ok (y,a))) :
    ExitInterval st d a e (some .int) := by
  obtain ⟨_,_,_,_,lo,hi⟩ := intervalRun body
  rcases pos with ⟨rfl,rfl⟩ | ⟨rfl,_,first⟩
  · exact .ofFull lo ((ExitHistory.expr hi).trans post)
  rw [first] at lo
  cases lo
  exact .ofFull hi post

variable {j : Nat} {u : St} {hint : Option Check.Ty}

/-- The inferred domain can run before the probe. With a literal set
the probe runs first, and a bit-vector result skips expectedV. Keep
the full domain check for descent to a range or set element. -/
theorem MemberOrder.intervals (order : MemberOrder d b l r j a t u hint)
    (body : (Check.exprBodyAt (d+2) (.mk (.binary .in_ l r) sp) w).run b = .ok (v,z))
    (post : ExitHistory z st) :
    ExitInterval st j a l t ∧ Followed st d u r hint := by
  obtain ⟨_,_,rhs,steps⟩ := order.stages
  rcases steps with ⟨rfl,finish,first⟩ | ⟨rfl,rfl,_,_,lhs,finish⟩
  · rw [finish body] at post
    refine ⟨?_,_,_,rhs,post⟩
    have after := (ExitHistory.expr rhs).trans post
    rcases first with ⟨_,lhs⟩ | ⟨rfl,rfl,_,_,inner,_⟩
    · exact .ofFull lhs after
    cases d with
    | zero => rw [Check.exprInnerAt] at inner; contradiction
    | succ _ => exact .ofInner inner after
  · rw [finish body] at post
    exact ⟨.ofFull lhs post,_,_,rhs,(ExitHistory.expr lhs).trans post⟩

theorem Followed.body (site : Followed st (d+2) b e w) :
    ∃ v z, (Check.exprBodyAt d e w).run b = .ok (v,z) ∧ ExitHistory z st := by
  obtain ⟨_,_,run,post⟩ := site
  obtain ⟨_,_,body,_⟩ := BodyLayout.expressionInterval run
  exact ⟨_,_,body,(ExitHistory.value ⟨_,.inl run⟩ body).trans post⟩

theorem IntervalGap.probe (gap : IntervalGap rs j a l t)
    (parent : ValuePath rs c (d+4) b (.mk (.binary .in_ l r) sp) w n)
    (order : MemberOrder d b l r j a t u hint) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by cases order <;> omega) parent).body parent
  exact gap.missing (order.intervals body post).1

theorem IntervalGap.container (gap : IntervalGap rs d u r hint)
    (parent : ValuePath rs c (d+4) b (.mk (.binary .in_ l r) sp) w n)
    (order : MemberOrder d b l r j a t u hint) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,run,after⟩ := (order.intervals body post).2
  exact gap.missing (.ofFull run after)

theorem IntervalGap.memberBound {lo hi incl p m} (gap : IntervalGap rs d m e (some .int))
    (parent : ValuePath rs c (d+3+4) b
      (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp) w n)
    (order : MemberOrder (d+3) b l (.mk (.range lo hi incl) p) j a t u hint)
    (pos : (e = lo ∧ m = u) ∨
      (e = hi ∧ ∃ y, (Check.exprAt d lo (some .int)).run u = .ok (y,m))) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,bounds,after⟩ := (order.intervals body post).2.body
  exact gap.missing (.endpoint bounds after pos)

theorem Items.interval {xs ws vs} (items : Items d b xs ws z vs) : ExitHistory b z := by
  induction items with
  | nil => exact .refl _
  | cons run _ ih => exact (ExitHistory.expr run).trans ih

theorem Element.exitInterval {xs ws vs i m} (pos : Element d b xs ws i a e t m)
    (items : Items d b xs ws z vs) (post : ExitHistory z st) : ExitInterval st d a e t := by
  induction pos generalizing vs with
  | here =>
    cases items with
    | cons first rest => exact .ofFull first (rest.interval.trans post)
  | later run _ ih =>
    cases items with
    | cons first rest =>
      rw [run] at first
      cases first
      exact ih rest

theorem IntervalGap.item {xs i m} (gap : IntervalGap rs d a e t)
    (parent : ValuePath rs c (d+3) b (.mk (.tuple xs) sp) w n)
    (pos : Element d b xs (tupleWants xs w) i a e t m) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,items,_⟩ := tupleRun body
  exact gap.missing (pos.exitInterval items post)

section Maps
variable {kt vt : Check.Ty} {kw vw : Option Check.Ty} {ps : List (SExpr × SExpr)}

theorem Rows.interval (rows : Rows d kt vt b ps kw vw z) : ExitHistory b z := by
  induction rows with
  | nil => exact .refl _
  | cons key value _ _ _ ih =>
    exact (ExitHistory.expr key).trans
      ((ExitHistory.expr value).trans ih)

/-- A key must survive its value check as well as subsequent rows.
The duplicate-key guard changes only the translation context. -/
theorem RowPosition.exitInterval (pos : RowPosition d b ps kw vw j a e t)
    (rows : Rows d kt vt b ps kw vw z) (post : ExitHistory z st) : ExitInterval st d a e t := by
  induction pos with
  | key =>
    cases rows with
    | cons first second _ _ rest =>
      exact .ofFull first ((ExitHistory.expr second).trans
        (rest.interval.trans post))
  | value key =>
    cases rows with
    | cons first second _ _ rest =>
      rw [key] at first
      cases first
      exact .ofFull second (rest.interval.trans post)
  | later key value _ ih =>
    cases rows with
    | cons first second _ _ rest =>
      rw [key] at first
      cases first
      rw [value] at second
      cases second
      exact ih rest

theorem IntervalGap.mapElement (gap : IntervalGap rs d a e t)
    (parent : ValuePath rs c (d+3) b (.mk (.map ps) sp) w n)
    (pos : RowPosition d b ps (mapWants w).1 (mapWants w).2 j a e t) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,_,rows⟩ := mapRun body
  exact gap.missing (pos.exitInterval rows post)

end Maps

section Lists
variable {xs : List SExpr} {pre : Option (Nat × V)} {is : List Nat} {ty : Check.Ty}

theorem Steps.interval (steps : Steps d xs pre ty b is w z) : ExitHistory b z := by
  induction steps with
  | nil => exact .refl _
  | check _ run _ _ ih => exact (ExitHistory.expr run).trans ih
  | reuse _ _ ih => exact ih

theorem StepPosition.exitInterval (pos : StepPosition d xs pre b is w j a t)
    (steps : Steps d xs pre ty b is w z) (post : ExitHistory z st) :
    ExitInterval st d a xs[j]! t := by
  induction pos with
  | here fresh =>
    cases steps with
    | reuse hit => exact (fresh _ _ hit rfl).elim
    | check _ run _ rest => exact .ofFull run (rest.interval.trans post)
  | next fresh run _ ih =>
    cases steps with
    | reuse hit => exact (fresh _ _ hit rfl).elim
    | check _ first _ rest =>
      rw [run] at first
      cases first
      exact ih rest
  | skip hit _ ih =>
    cases steps with
    | check fresh => exact (fresh _ _ hit rfl).elim
    | reuse same rest =>
      rw [hit] at same
      cases same
      exact ih rest

/-- A seed precedes the entire loop, including its own reuse. Other
positions inherit only the suffix after their own check. -/
theorem ListPosition.exitInterval (pos : ListPosition d xs b w j a t)
    (plan : Schedule d xs b ty z w) (post : ExitHistory z st) :
    ExitInterval st d a xs[j]! t := by
  cases pos with
  | direct order loop =>
    cases plan with
    | seed pick => simp [NoSeed,pick] at order
    | direct _ steps => exact loop.exitInterval steps post
  | first pick =>
    cases plan with
    | direct order => simp [NoSeed,pick] at order
    | seed other seed _ steps =>
      rw [pick] at other
      cases other
      exact .ofFull seed (steps.interval.trans post)
  | later pick seed loop =>
    cases plan with
    | direct order => simp [NoSeed,pick] at order
    | seed other first _ steps =>
      rw [pick] at other
      cases other
      rw [seed] at first
      cases first
      exact loop.exitInterval steps post

theorem IntervalGap.seqElement (gap : IntervalGap rs d a xs[j]! t)
    (parent : ValuePath rs c (d+4) b (.mk (.seq xs) sp) w n)
    (pos : ListPosition d xs b (seqWant w) j a t) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  cases xs with
  | nil => have := pos.index; simp at this
  | cons _ _ =>
    obtain ⟨_,_,eq,_,plan⟩ := seqRun body
    cases eq
    exact gap.missing (pos.exitInterval plan post)

theorem ListPosition.setInterval (pos : ListPosition d xs b (setWant w) j a t)
    (body : (Check.exprBodyAt (d+2) (.mk (.set xs) sp) w).run b = .ok (v,z))
    (post : ExitHistory z st) : ExitInterval st d a xs[j]! t := by
  cases xs with
  | nil => have := pos.index; simp at this
  | cons _ _ =>
    obtain ⟨_,_,eq,_,plan⟩ := setRun body
    cases eq
    exact pos.exitInterval plan post

theorem IntervalGap.setElement (gap : IntervalGap rs d a xs[j]! t)
    (parent : ValuePath rs c (d+4) b (.mk (.set xs) sp) w n)
    (pos : ListPosition d xs b (setWant w) j a t) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  exact gap.missing (pos.setInterval body post)

theorem IntervalGap.memberElement {p i s q} (gap : IntervalGap rs d a xs[j]! t)
    (parent : ValuePath rs c (d+4+4) b (.mk (.binary .in_ l (.mk (.set xs) p)) sp) w n)
    (order : MemberOrder (d+4) b l (.mk (.set xs) p) i s q u hint)
    (pos : ListPosition d xs u (setWant hint) j a t) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,set,after⟩ := (order.intervals body post).2.body
  exact gap.missing (pos.setInterval set after)

end Lists

section NamedBlocks
variable {tail : SExpr} {ss : List SStmt} {cx : Cx} {k : Nat} {start : St} {p : Span}

theorem ExitHistory.values
    (run : (BodyStmt.values d w ss tail).run b = .ok (v,z)) : ExitHistory b z := by
  induction ss generalizing b with
  | nil =>
    simp only [BodyStmt.values,List.forIn_nil,pure_bind] at run
    exact ExitHistory.expr run
  | cons stmt _ ih =>
    obtain ⟨_,head,rest⟩ := BodyStmt.valuesCons run
    refine (ExitHistory.checked head ?_ ?_).trans (ih rest)
    · have _ih := Pass.step d
      cases stmt <;> unfold BodyStmt.binding <;> checker_effect
    · have _ih := BodyStmt.Log.step d
      cases stmt <;> unfold BodyStmt.binding <;> check_log

/-- A binding's annotation has already run at the selected RHS.
Its pattern and the entire remaining suffix still follow the read. -/
theorem LetPosition.exitInterval (pos : LetPosition d tail w b ss a e t)
    (run : (BodyStmt.values d w ss tail).run b = .ok (v,z)) (post : ExitHistory z st) :
    ExitInterval st d a e t := by
  induction pos with
  | tailValue =>
    simp only [BodyStmt.values,List.forIn_nil,pure_bind] at run
    exact .ofFull run post
  | rhs read =>
    obtain ⟨_,head,rest⟩ := BodyStmt.valuesCons run
    obtain ⟨_,_,⟨_,_,_,ann,expr,_,pat⟩⟩ := BodyStmt.rhsRun head
    rw [read] at ann
    cases ann
    exact .ofFull expr ((ExitHistory.checked pat ((Pass.step d).letPatternAt _ _ _)
        ((BodyStmt.Log.step d).letPatternAt _ _ _)).trans
      ((ExitHistory.values rest).trans post))
  | later head _ ih =>
    obtain ⟨_,first,rest⟩ := BodyStmt.valuesCons run
    rw [head] at first
    cases first
    exact ih rest

theorem NameVisit.blockInterval (pos : NameVisit d tail w c b ss n cx a e t k)
    (enter : Check.enter.run start = .ok ((),b))
    (run : (Check.blockAt (d+1) (.mk ss tail p) w).run start = .ok (v,z))
    (post : ExitHistory z st) : ExitInterval st d a e t := by
  rw [BodyStmt.blockRun] at run
  obtain ⟨_,_,entered,loop,exit⟩ := scopeRun run
  rw [enter] at entered
  cases entered
  obtain ⟨_,_,values,last⟩ := bindRun loop
  cases last
  exact pos.position.exitInterval values ((ExitHistory.checked exit Pass.Safe.leave BodyStmt.Log.Safe.leave).trans post)

theorem IntervalGap.blockChild (gap : IntervalGap rs d a e t)
    (parent : ValuePath rs c (d+4) start (.mk (.block (.mk ss tail p)) sp) w (n+1))
    (enter : Check.enter.run start = .ok ((),b))
    (pos : NameVisit d tail w c b ss n cx a e t k) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  exact gap.missing (pos.blockInterval enter body post)

end NamedBlocks

section Conditionals
open BodyLayout.Conditions
variable {other last : SExpr} {yes : _root_.Surface.Block}
  {rows : IfRows} {sites : Array Span}

private theorem closeInterval (done : Closing sites b z) : ExitHistory b z := by
  obtain ⟨_,_,_,_,run⟩ := done
  exact ExitHistory.close run

/-- Inference can have checked a later branch before the first
guard. The first then-block itself is still pending. -/
theorem IfPrefix.blockAfter {r}
    (start : IfPrefix d b w e yes other a hint)
    (guard : (Check.exprAt d e (some .bool)).run a = .ok (r,u))
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ e yes (some other)) sp) w).run b = .ok (v,z)) :
    ∃ y m, (Check.blockAt d yes hint).run u = .ok (y,m) ∧ ExitHistory m z := by
  obtain ⟨rows,sites,last,chain,seed⟩ := start
  obtain ⟨_,_,prior,run,empty,_⟩ := chain.resume seed body
  unfold complete at run
  obtain ⟨out,post,steps,finish⟩ := bindRun run
  have after : ExitHistory post z := by
    cases prior with
    | none =>
      obtain ⟨_,_,alt,done⟩ := bindRun finish
      exact (ExitHistory.expr alt).trans (ExitHistory.close done)
    | some =>
      obtain ⟨_,_,skip,done⟩ := bindRun finish
      cases skip
      exact ExitHistory.close done
  rw [Array.size_append,show #[(e,yes)].size = 1 from rfl,Nat.add_comm,
    List.range_succ_eq_map,BodyLayout.Conditions.loop,List.forIn_cons] at steps
  obtain ⟨_,_,row,rest⟩ := bindRun steps
  obtain ⟨_,_,test,branch⟩ := bindRun row
  have same : (#[(e,yes)] ++ rows)[0]! = (e,yes) := by simp [getElem!_def,← Array.getElem?_toList]
  rw [same] at test
  change (Check.exprAt d e (some .bool)).run a = _ at test
  rw [guard] at test
  cases test
  rw [empty,Option.isNone_none,ite_eq_left rfl] at branch
  obtain ⟨_,m,checked,done⟩ := bindRun branch
  rw [same] at checked
  refine ⟨_,m,checked,ExitHistory.trans ?_ after⟩
  have later {acc} (tail : (loop d (#[(e,yes)] ++ rows)
      ((List.range rows.size).map Nat.succ) acc).run m = .ok (out,post)) : ExitHistory m post := by
    have _ih := Pass.step d
    exact ExitHistory.checked tail (by unfold BodyLayout.Conditions.loop; checker_effect)
      (by have _ih := BodyStmt.Log.step d; unfold BodyLayout.Conditions.loop; check_log)
  split at done <;> cases done <;> exact later rest

theorem IntervalGap.ifGuard (gap : IntervalGap rs d a e (some .bool))
    (parent : ValuePath rs c (d+4) b (.mk (.if_ e yes (some other)) sp) w n)
    (start : IfPrefix d b w e yes other a hint)
    (guard : (Check.exprAt d e (some .bool)).run a = .ok (v,u)) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,block,later⟩ := start.blockAfter guard body
  exact gap.missing (.ofFull guard ((ExitHistory.checked block ((Pass.step d).blockAt _ _)
      ((BodyStmt.Log.step d).blockAt _ _)).trans
    (later.trans post)))

theorem IntervalGap.ifThen {test ss tail p start y cx k m} (gap : IntervalGap rs d a e t)
    (parent : ValuePath rs c (d+5) start
      (.mk (.if_ test (.mk ss tail p) (some other)) sp) w n)
    (first : IfFirst (d+1) start w test (.mk ss tail p) other u hint y)
    (enter : Check.enter.run u = .ok ((),b))
    (pos : NameVisit d tail hint c b ss m cx a e t k) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,_,pre,guard,_⟩ := first
  obtain ⟨_,_,block,later⟩ := pre.blockAfter guard body
  exact gap.missing (pos.blockInterval enter block (later.trans post))

/-- A terminal else checked as the inference seed must survive the
guard and first branch. A later else only crosses the closing checks. -/
theorem ElsePosition.afterCheck {y result out}
    (pos : ElsePosition d b w yes other u hint y a t result)
    (first : IfFirst d b w e yes other u hint y) (stop : FinalElse other)
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ e yes (some other)) sp) w).run b = .ok (v,z))
    (checked : (Check.exprAt d (ifElse other) t).run a = .ok (result,out)) :
    ExitHistory out z := by
  obtain ⟨_,_,_,start,guard,block⟩ := first
  have input := pos.guardInput start stop
  have finish := start.finish stop guard block body
  cases pos with
  | early infer seed _ =>
    rcases input with ⟨_,run⟩ | ⟨bad,_⟩
    · have later := closeInterval (finish.1 (by rw [infer,seed]; simp))
      rw [checked] at run
      cases run
      exact (ExitHistory.expr guard).trans
        ((ExitHistory.checked block ((Pass.step d).blockAt _ _)
            ((BodyStmt.Log.step d).blockAt _ _)).trans later)
    · cases bad
  | later order branch _ =>
    rw [branch] at block
    cases block
    obtain ⟨_,_,run,done⟩ := finish.2 order
    rw [checked] at run
    cases run
    exact closeInterval done

theorem ElsePosition.exitInterval {y result}
    (pos : ElsePosition d b w yes other u hint y a t result)
    (first : IfFirst d b w e yes other u hint y) (stop : FinalElse other)
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ e yes (some other)) sp) w).run b = .ok (v,z))
    (post : ExitHistory z st) : ExitInterval st d a (ifElse other) t := by
  obtain ⟨_,run,_⟩ := pos.checked first
  exact .ofFull run ((pos.afterCheck first stop body run).trans post)

theorem IntervalGap.terminalElse {test y result}
    (gap : IntervalGap rs d a (ifElse other) t)
    (parent : ValuePath rs c (d+4) b (.mk (.if_ test yes (some other)) sp) w n)
    (first : IfFirst d b w test yes other u hint y) (stop : FinalElse other)
    (pos : ElsePosition d b w yes other u hint y a t result) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  exact gap.missing (pos.exitInterval first stop body post)

end Conditionals

theorem IntervalGap.seqFilter (gap : IntervalGap rs d a e (some .bool))
    (parent : ValuePath rs c (d+3) b (.mk (.seqOf x [] (some e)) sp) w n)
    (enter : Check.enter.run b = .ok ((),a)) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,_,_,start,guard,value,_,leave⟩ := seqLeafRun body
  rw [enter] at start
  cases start
  cases guard with
  | present hit =>
    exact gap.missing (.ofFull hit ((ExitHistory.expr value).trans
      ((ExitHistory.checked leave Pass.Safe.leave BodyStmt.Log.Safe.leave).trans post)))

theorem IntervalGap.seqValue {filter} (gap : IntervalGap rs d u e (seqWant w))
    (parent : ValuePath rs c (d+3) b (.mk (.seqOf e [] filter) sp) w n)
    (enter : Check.enter.run b = .ok ((),a)) (guard : FilterRun d a filter u) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,_,_,start,actual,value,_,leave⟩ := seqLeafRun body
  rw [enter] at start
  cases start
  have after := (ExitHistory.checked leave Pass.Safe.leave BodyStmt.Log.Safe.leave).trans post
  cases guard with
  | absent => cases actual; exact gap.missing (.ofFull value after)
  | present run =>
    cases actual with
    | present hit =>
      rw [run] at hit
      cases hit
      exact gap.missing (.ofFull value after)

theorem RowEnd.interval {base ty} (term : RowEnd d base ty a z) : ExitHistory a z := by
  cases base with
  | none =>
    change a = z at term
    cases term
    exact .refl _
  | some x =>
    obtain ⟨_,run⟩ := term
    exact ExitHistory.expr run

/-- The same interval applies to a field under a held base, a
guarded map value and a direct argument. A struct initializer still
has to cross the remaining fields and any spread check. -/
theorem IntervalGap.argument {i m} (gap : IntervalGap rs d a e t)
    (parent : ValuePath rs c i b (.mk kind sp) w (n+1))
    (pos : Slot c sp i b kind w n d a e t m) : False := by
  cases pos with
  | written field =>
    obtain ⟨body,_,route,_,_,_,run,rest⟩ := field
    have post := (gap.parents (by omega) parent).after rfl body
    refine gap.missing (.ofFull run ((ExitHistory.fields rest).trans ?_))
    cases route with
    | named _ _ _ _ note => exact (ExitHistory.checked note (Pass.Safe.noteRes _ _)
        (BodyStmt.Log.Safe.noteRes _ _)).trans post
    | record _ _ finish =>
      cases finish with
      | whole => exact post
      | update check => exact (ExitHistory.expr check).trans post
  | initializer body _ term _ _ run rest =>
    have post := (gap.parents (by omega) parent).after rfl body
    exact gap.missing (.ofFull run ((ExitHistory.initializers rest).trans (term.interval.trans post)))
  | spread body _ run =>
    exact gap.missing (.ofFull run ((gap.parents (by omega) parent).after rfl body))
  | fallback first last pos =>
    obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
    have exit := pos.exitInterval first last.1 body post
    rw [last.2] at exit
    exact gap.missing exit
  | entry pos => exact gap.mapElement parent pos
  | seq pos => exact gap.seqElement parent pos
  | set pos _ => exact gap.setElement parent pos
  | member order _ pos => exact gap.memberElement parent order pos

theorem ArmSteps.interval {arms input target is rows}
    (steps : ArmSteps d arms input target b is w z rows) : ExitHistory b z := by
  induction steps with
  | nil => exact .refl _
  | cons enter pat run leave _ _ ih =>
    exact (ExitHistory.checked enter Pass.Safe.enter BodyStmt.Log.Safe.enter).trans
      ((ExitHistory.checked pat ((Pass.step d).patternAt _ _ _)
          ((BodyStmt.Log.step d).patternAt _ _ _)).trans
        ((ExitHistory.expr run).trans
          ((ExitHistory.checked leave Pass.Safe.leave BodyStmt.Log.Safe.leave).trans ih)))

theorem IntervalGap.arm {p arms y m target} (gap : IntervalGap rs d u e hint)
    (parent : ValuePath rs c (d+3) b (.mk (.match_ x arms) sp) w n)
    (first : (Check.exprAt d x none).run b = .ok (y,m))
    (row : RowAt d arms y.ty target m w p e a u hint) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,scrut,plan⟩ := matchRun body
  rw [first] at scrut
  cases scrut
  obtain ⟨_,_,checked,_⟩ := row.body
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,leave,later,finish⟩ := row.suffix plan checked
  exact gap.missing (.ofFull checked ((ExitHistory.checked leave Pass.Safe.leave BodyStmt.Log.Safe.leave).trans
    (later.interval.trans ((ExitHistory.checked finish (Pass.Safe.exhaustive _ _ _)
        (BodyStmt.Log.Safe.exhaustive _ _ _)).trans post))))

/-- In a left-first pair the right operand stops at intrinsic typing.
A right-first pair checks both operands with the full wrapper. -/
theorem PairOrder.exitInterval {p q left} (pair : PairOrder d b l r p q z)
    (pos : PairPosition d b l r left a e t) (post : ExitHistory z st) :
    ExitInterval st d a e t := by
  cases pos with
  | lhs order =>
    obtain ⟨_,_,lhs,rhs⟩ := pair.leftRuns order
    exact .ofFull lhs ((ExitHistory.checked rhs ((Pass.step d).pairRhsAt _ _)
        ((BodyStmt.Log.step d).pairRhsAt _ _)).trans post)
  | sibling order lhs =>
    obtain ⟨_,_,_,rfl,_⟩ := traceExpr lhs
    obtain ⟨_,_,first,rhs⟩ := pair.leftRuns order
    rw [lhs] at first
    cases first
    rw [Check.pairRhsAt.eq_def] at rhs
    obtain ⟨_,_,inner,join⟩ := bindRun rhs
    cases joinedState join
    exact .ofInner inner post
  | inferred order rhs =>
    obtain ⟨_,lhs⟩ := pair.rightRun order rhs
    exact .ofFull lhs post
  | rhs order rhs =>
    obtain ⟨_,lhs⟩ := pair.rightRun order rhs
    exact .ofFull rhs ((ExitHistory.expr lhs).trans post)

theorem IntervalGap.paired {op left} (gap : IntervalGap rs d a e t)
    (parent : ValuePath rs c (d+6) b (.mk (.binary op l r) sp) w n)
    (kind : UsesPair op l w) (pos : PairPosition d b l r left a e t) : False := by
  obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
  obtain ⟨_,_,_,pair,finish⟩ := kind.body body
  have tail := ExitHistory.checked finish ((Pass.step (d+1)).binaryValuesAt _ _ _ _)
      ((BodyStmt.Log.step (d+1)).binaryValuesAt _ _ _ _)
  exact gap.missing ((pairOrder pair).exitInterval pos (tail.trans post))

section Flat
variable {op : BinaryOp} {actual : Bool}

theorem Spine.prefixInterval (tree : Spine op d j b e z)
    (flat : op ≠ .implies) (pos : ArithPrefix op x e) (post : ExitHistory z st) :
    ∃ i a, Spine op d i b x a ∧ ExitHistory a st := by
  induction pos generalizing j z with
  | here => exact ⟨_,_,tree,post⟩
  | left _ ih =>
    cases tree with
    | leaf atomic => exact ((atomic.resolve_left flat) _ _ _ rfl).elim
    | branch _ prev right =>
      exact ih prev ((ExitHistory.expr right).trans post)

theorem ArithSpine.prefixInterval {ty} (tree : ArithSpine op d ty j b e v z)
    (pos : ArithPrefix op x e) (post : ExitHistory z st) :
    ∃ i y a, ArithSpine op d ty i b x y a ∧ ExitHistory a st := by
  induction pos generalizing j v z with
  | here => exact ⟨_,_,_,tree,post⟩
  | left _ ih =>
    cases tree with
    | leaf atomic => exact (atomic (by cases op <;> rfl)).elim
    | branch prev right =>
      exact ih prev ((ExitHistory.expr right).trans post)

/-- A skipped logical prefix runs at the same checker depth as the
actual ancestor. Its continuation includes every remaining operand. -/
theorem VisitPath.logicalInterval
    (path : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
    (kind : Logical op) (parents : ∀ {e t m}, ValuePath rs c (d+4) b e t m →
      ExitInterval st (d+4) b e t) :
    ∃ z, Spine op d (d+4) b (.mk (.binary op l r) sp) z ∧ ExitHistory z st := by
  cases actual with
  | true =>
    obtain ⟨_,_,body,post⟩ := (parents path).body path
    obtain ⟨_,same,_,tree⟩ := logicRun kind body
    cases same
    exact ⟨_,tree,post⟩
  | false =>
    have flat := path.logicalFlat kind
    obtain ⟨_,_,_,_,_,_,depth,parent,pos⟩ := path.flatParent rfl (.inr flat)
      (ArithPrefix.here (by cases op <;> rfl))
    cases depth
    obtain ⟨_,_,body,post⟩ := (parents parent).body parent
    obtain ⟨_,same,_,tree⟩ := logicRun kind body
    cases same
    have ne : op ≠ .implies := by rcases flat with rfl | rfl <;> decide
    obtain ⟨_,_,target,after⟩ := tree.prefixInterval ne (.left pos) post
    cases target with
    | leaf atomic => exact ((atomic.resolve_left ne) _ _ _ rfl).elim
    | branch rule left last => exact ⟨_,.branch rule left last,after⟩

theorem VisitPath.arithmeticInterval
    (path : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
    (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
    (parents : ∀ {e t m}, ValuePath rs c (d+4) b e t m → ExitInterval st (d+4) b e t) :
    ∃ t y z, ArithSpine op d t (d+4) b (.mk (.binary op l r) sp) y z ∧ ExitHistory z st := by
  cases actual with
  | true =>
    obtain ⟨_,_,body,post⟩ := (parents path).body path
    obtain ⟨_,_,pair | ⟨_,_,same,tree⟩⟩ := arithmeticRun kind body
    · exact (pair.1 (chain rfl)).elim
    cases same
    exact ⟨_,_,_,tree,post⟩
  | false =>
    obtain ⟨_,_,_,_,_,_,depth,parent,pos⟩ := path.flatParent rfl (.inl kind)
      (ArithPrefix.here (by cases op <;> rfl))
    cases depth
    obtain ⟨_,_,body,post⟩ := (parents parent).body parent
    obtain ⟨_,_,pair | ⟨_,_,same,tree⟩⟩ := arithmeticRun kind body
    · exact (pair.1 pos.same).elim
    cases same
    obtain ⟨_,_,_,target,after⟩ := tree.prefixInterval (.left pos) post
    cases target with
    | leaf atomic => exact (atomic (by cases op <;> rfl)).elim
    | branch left last ty join => exact ⟨_,_,_,.branch left last ty join,after⟩

theorem IntervalGap.logicLeft (gap : IntervalGap rs d b l (some .bool))
    (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
    (kind : Logical op) (left : Spine op d d b l a) : False := by
  obtain ⟨_,tree,post⟩ := parent.logicalInterval kind (gap.parents (by omega))
  cases tree with
  | branch regular prev run =>
    cases left.sameExit prev (fun _ => rfl) regular
    cases left with
    | leaf _ lhs =>
      exact gap.missing (.ofFull lhs ((ExitHistory.expr run).trans post))

theorem IntervalGap.logicRight (gap : IntervalGap rs d a r (some .bool))
    (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
    (kind : Logical op) (ordinary : op = .implies → j = d)
    (left : Spine op d j b l a) : False := by
  obtain ⟨_,tree,post⟩ := parent.logicalInterval kind (gap.parents (by omega))
  cases tree with
  | branch regular prev run =>
    cases left.sameExit prev ordinary regular
    exact gap.missing (.ofFull run post)

theorem IntervalGap.arithLeft {ty} (gap : IntervalGap rs d b l none)
    (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
    (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
    (left : ArithSpine op d ty d b l v a) : False := by
  obtain ⟨_,_,_,tree,post⟩ := parent.arithmeticInterval kind chain (gap.parents (by omega))
  cases tree with
  | branch prev run =>
    obtain ⟨rfl,rfl⟩ := left.sameExit prev
    cases left with
    | leaf _ lhs =>
      exact gap.missing (.ofFull lhs ((ExitHistory.expr run).trans post))

theorem IntervalGap.arithRight {ty} (gap : IntervalGap rs d a r (some ty))
    (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
    (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
    (left : ArithSpine op d ty j b l v a) : False := by
  obtain ⟨_,_,_,tree,post⟩ := parent.arithmeticInterval kind chain (gap.parents (by omega))
  cases tree with
  | branch prev run =>
    obtain ⟨rfl,rfl⟩ := left.sameExit prev
    exact gap.missing (.ofFull run post)

end Flat

section Typed
variable {op : BinaryOp} {actual : Bool} {i : Nat}

theorem TypedOp.Spine.prefixInterval (tree : TypedOp.Spine op d w b e v z)
    (pos : ArithPrefix op x e) (post : ExitHistory z st) :
    ∃ y a, TypedOp.Spine op d w b x y a ∧ ExitHistory a st := by
  induction pos generalizing v z with
  | here => exact ⟨_,_,tree,post⟩
  | left inside ih =>
    cases tree with
    | start atomic => exact (atomic inside.same).elim
    | extend prev pair combine =>
      have _ih := Pass.step d
      have later := ExitHistory.checked combine (_ih.binaryValuesAt _ _ _ _)
        ((BodyStmt.Log.step d).binaryValuesAt _ _ _ _)
      exact ih prev ((ExitHistory.checked pair (by unfold TypedOp.next; checker_effect)
        (by have _ih := BodyStmt.Log.step d; unfold TypedOp.next; check_log)).trans
        (later.trans post))

/-- Recover the actual typed accumulator even when translation
walks the prefix without a second checker call. -/
theorem VisitPath.typedInterval
    (path : VisitPath rs c actual (d+5) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (parents : ∀ {e m}, ValuePath rs c (d+5) b e w m →
      ExitInterval st (d+5) b e w) :
    ∃ y z, TypedOp.Spine op d w b (.mk (.binary op l r) sp) y z ∧ ExitHistory z st := by
  cases actual with
  | true =>
    obtain ⟨_,_,body,post⟩ := (parents path).body path
    obtain ⟨_,same,tree⟩ := TypedOp.recover kind body
    cases same
    exact ⟨_,_,tree,post⟩
  | false =>
    obtain ⟨_,_,_,_,_,depth,parent,pos⟩ := path.typedAncestor rfl kind
      (ArithPrefix.here (by cases op <;> rfl))
    cases depth
    obtain ⟨_,_,body,post⟩ := (parents parent).body parent
    obtain ⟨_,same,tree⟩ := TypedOp.recover kind body
    cases same
    exact tree.prefixInterval (.left pos) post

theorem IntervalGap.typedLeft (gap : IntervalGap rs d b l (w.map (Check.operandTy op)))
    (parent : VisitPath rs c actual (d+5) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (keep : (w.map Check.isSetOrSeq).getD false = true)
    (atomic : sameLeft op l ≠ true) : False := by
  obtain ⟨_,_,tree,post⟩ := parent.typedInterval kind (gap.parents (by omega))
  cases tree with
  | extend left => exact atomic (spineSame left)
  | start _ pair combine =>
    cases (TypedOp.values kind combine).1
    rw [TypedOp.first,ite_eq_left keep] at pair
    obtain ⟨_,_,lhs,rest⟩ := bindRun pair
    obtain ⟨_,_,rhs,done⟩ := bindRun rest
    cases done
    exact gap.missing (.ofFull lhs ((ExitHistory.expr rhs).trans post))

theorem IntervalGap.typedRight (gap : IntervalGap rs d a r (some (Check.operandTy op v.ty)))
    (parent : VisitPath rs c actual (d+5) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (keep : (w.map Check.isSetOrSeq).getD false = true)
    (prev : (sameLeft op l ≠ true ∧
      (Check.exprAt d l (w.map (Check.operandTy op))).run b = .ok (v,a)) ∨
      TypedOp.Spine op d w b l v a) : False := by
  obtain ⟨_,_,tree,post⟩ := parent.typedInterval kind (gap.parents (by omega))
  cases tree with
  | start atomic pair combine =>
    cases (TypedOp.values kind combine).1
    rcases prev with ⟨_,lhs⟩ | left
    · rw [TypedOp.first,ite_eq_left keep] at pair
      obtain ⟨_,_,first,rest⟩ := bindRun pair
      rw [lhs] at first
      cases first
      obtain ⟨_,_,rhs,done⟩ := bindRun rest
      cases done
      exact gap.missing (.ofFull rhs post)
    · exact atomic (spineSame left)
  | extend other pair combine =>
    cases (TypedOp.values kind combine).1
    rcases prev with ⟨atomic,_⟩ | left
    · exact atomic (spineSame other)
    obtain ⟨rfl,rfl⟩ := left.sameExit other
    rw [TypedOp.next,ite_eq_left keep] at pair
    obtain ⟨_,_,rhs,done⟩ := bindRun pair
    cases done
    exact gap.missing (.ofFull rhs post)

theorem IntervalGap.typedOrder {left t} (gap : IntervalGap rs d a e t)
    (parent : VisitPath rs c actual (d+6) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (infer : (w.map Check.isSetOrSeq).getD false ≠ true)
    (atomic : sameLeft op l ≠ true) (pos : PairPosition d b l r left a e t) : False := by
  obtain ⟨_,_,tree,post⟩ := parent.typedInterval kind (gap.parents (by omega))
  cases tree with
  | extend left => exact atomic (spineSame left)
  | start _ pair combine =>
    cases (TypedOp.values kind combine).1
    rw [TypedOp.first,ite_eq_right infer] at pair
    exact gap.missing ((pairOrder pair).exitInterval pos post)

theorem IntervalGap.typedSibling (gap : IntervalGap rs (d+2) a r (some (Check.siblingTy v.ty)))
    (parent : VisitPath rs c actual (i+5) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (prev : TypedOp.Sibling op w b l r i (d+2) v a) : False := by
  cases prev with
  | head atomic infer order lhs =>
    exact gap.typedOrder parent kind infer atomic (.sibling order lhs)
  | later infer left =>
    obtain ⟨_,_,tree,post⟩ := parent.typedInterval kind (gap.parents (by omega))
    cases tree with
    | start atomic => exact atomic (spineSame left)
    | extend other pair combine =>
      cases (TypedOp.values kind combine).1
      obtain ⟨rfl,rfl⟩ := left.sameExit other
      rw [TypedOp.next,ite_eq_right infer] at pair
      rw [Check.pairRhsAt.eq_def] at pair
      obtain ⟨_,_,inner,join⟩ := bindRun pair
      cases joinedState join
      exact gap.missing (.ofInner inner post)

end Typed

theorem IntervalGap.boundary (gap : IntervalGap rs d b e w)
    (selected : BodyLimits.roots st = .ok rs)
    (checked : Check.checkModel g model true = .ok st)
    (root : Boundary rs c d b e w) : False := by
  obtain ⟨_,_,run,post⟩ := root.followed checked selected
  exact gap.missing (.ofFull run post)

set_option maxHeartbeats 1600000 in
/-- Every first missing interval contradicts either the committed
statement suffix or the continuation of an enclosing value check. -/
theorem IntervalGap.impossible (gap : IntervalGap rs (d+2) b e w)
    (selected : BodyLimits.roots st = .ok rs) (path : ValuePath rs c (d+2) b e w n) : False := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  unfold ValuePath at path
  generalize actual : true = use at path
  cases path with
  | root run entry pos => exact gap.boundary selected run (pos.boundary run entry)
  | predicate site => exact gap.boundary selected checked (Boundary.predicate site.path)
  | guard site => exact gap.boundary selected checked (Boundary.action (.guard site.path))
  | guardLet site => exact gap.boundary selected checked (Boundary.matching site.path)
  | returned site ordinary miss =>
    exact gap.boundary selected checked (Boundary.action (.returned site.path ordinary miss))
  | seqFilter parent _ enter => exact gap.seqFilter parent enter
  | seqValue parent _ enter guard => exact gap.seqValue parent enter guard
  | ifGuard parent _ start check => exact gap.ifGuard parent start check
  | ifElseTail parent _ _ first pos =>
    exact IntervalGap.terminalElse gap parent first (by intro _ _ _ eq; cases eq) pos
  | ifThen parent _ depth first enter pos =>
    cases depth
    exact gap.ifThen parent first enter pos
  | blockChild parent _ enter pos => exact gap.blockChild parent enter pos
  | stored parent | getterReceiver parent => exact gap.field parent
  | item parent _ pos => exact gap.item parent pos
  | argument parent _ pos => exact gap.argument parent pos
  | heldField parent _ pos => exact gap.argument parent pos
  | guarded parent _ pos => exact gap.mapElement parent pos
  | component parent => exact gap.single parent .component (by intro _ eq; cases eq)
  | scrutinee parent => exact gap.scrutinee parent
  | indexed parent => exact gap.indexed parent
  | indexKey parent _ check dom => exact gap.indexKey parent check dom
  | endpoint parent _ pos =>
    obtain ⟨_,_,body,post⟩ := (gap.parents (by omega) parent).body parent
    exact gap.missing (.endpoint body post pos)
  | negated parent => exact gap.single parent .unary (by intro _ eq; cases eq)
  | minus parent _ _ nonliteral =>
    apply gap.single parent .unary
    intro i eq
    exact nonliteral i (congrArg _root_.Surface.Expr.k (ExprKind.unary.inj eq).2)
  | operand parent kind _ _ pos => exact gap.paired parent (.inl kind) pos
  | compared parent kind _ _ pos => exact gap.paired parent (.inr (.inl kind)) pos
  | subset parent _ _ pos => exact gap.paired parent (.inr (.inl (.inr rfl))) pos
  | probe parent _ order => exact gap.probe parent order
  | container parent _ order => exact gap.container parent order
  | memberBound parent _ order pos => exact gap.memberBound parent order pos
  | typedPrefix => contradiction
  | typedLeft parent kind _ keep atomic => exact gap.typedLeft parent kind keep atomic
  | typedRight parent kind _ keep prev => exact gap.typedRight parent kind keep prev
  | typedOrder parent kind _ infer atomic _ pos => exact gap.typedOrder parent kind infer atomic pos
  | typedSibling parent kind _ prev => exact gap.typedSibling parent kind prev
  | arithLeft parent kind chain _ left =>
    simp at actual
    cases actual
    exact gap.arithLeft parent kind chain left
  | arithRight parent kind chain _ left => exact gap.arithRight parent kind chain left
  | logicLeft parent kind _ _ left =>
    simp at actual
    cases actual
    exact gap.logicLeft parent kind left
  | logicRight parent kind _ ordinary left => exact gap.logicRight parent kind ordinary left
  | arm parent _ first _ _ _ row => exact gap.arm parent first row

theorem VisitPath.exitHistory (path : ValuePath rs c (d+2) b e w n)
    (selected : BodyLimits.roots st = .ok rs)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,z)) : ExitHistory z st :=
  (path.intervalOfGaps selected (fun visit gap => gap.impossible selected visit)).after rfl body

theorem VisitPath.afterExit (path : ValuePath rs c (d+2) b e w n)
    (selected : BodyLimits.roots st = .ok rs)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,z)) : Pass.During z st :=
  (path.exitHistory selected body).toDuring

theorem pathRecorded (selected : BodyLimits.roots st = .ok rs)
    (state : c.st = st) (scan : ScanTrace rs c) : PathRecording rs c := by
  intro p kind sp d b w n raw z form path body
  apply path.resolution selected scan form body
  rw [state]
  exact (path.afterExit selected body).resolutions

/-- Unlisted owners can be allocated during a generic path check.
Use their actual row bound at the body exit, without requiring any
global registration before the call. -/
theorem ctorPayload (selected : BodyLimits.roots st = .ok rs)
    (state : c.st = st) : CtorRecording rs c := by
  intro p kind sp d b w n raw z cs i _ path body _ _ id _ _ bound
  rw [state]
  exact (path.afterExit selected body).toTables.rows id bound

/-- Stored fields end in the base state. A derived lookup instead
writes the selected function at the field name, in the base mode. -/
theorem fieldOwner (selected : BodyLimits.roots st = .ok rs)
    (state : c.st = st) (scan : ScanTrace rs c) : FieldRecording rs c := by
  intro i b x f s hint n raw z base m owner fs path run child ty kind
  obtain ⟨_,_,_,_,checked,decl,row,finish⟩ := fieldRun run
  rw [child] at checked
  cases checked
  rw [ty] at decl
  cases decl
  rw [kind] at row
  cases row
  have later := path.afterExit selected run
  cases finish with
  | stored hit _ last =>
    simp only [hit,Option.isSome_some,↓reduceIte]
    subst z
    intro id _ _ bound
    rw [state]
    exact later.toTables.rows id bound
  | @derived key miss _ note =>
    simp only [miss,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    have pre := ((Pass.step i).exprAt _ _).run (b := true) child
    have active := pre.record.trans (path.facts selected).recording.1
    have unit := pre.cur.trans (path.facts selected).caller
    have same := ((Lexical.step i).exprAt _ _).run child
    have own := same.2.trans path.owner
    refine ResolutionAt.ofWrite (a := m) (r := .fn key) ?_
      (by rw [state]; exact later.resolutions)
      (fun plain => path.anchored.noShadow path selected run plain _) (scan.fieldClean path)
    rw [(Prod.mk.inj (resOwner note)).2,← unit]
    split
    · exact ResFrame.specialized note active (by assumption) own
    · exact ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))

/-- The final table supplies the declaration. The body interval
supplies stability even for generic rows absent from the registries. -/
theorem BodyUse.rowWork {i p args gs base s r u y Φ Γ τ}
    (here : BodyUse rs (i+1) b (.mk (.struct p args gs base) s) w r u y z (n+1) Φ Γ c τ) :
    RowWork u n c s r.ty τ gs base := by
  intro k id name fs ts _ _ _ layout _
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  have rows := BodyRecords.checkedPublications h
  rw [← here.finalState] at rows
  refine ⟨FieldsBuilt.published b (rows.record layout.decl),?_⟩
  intro owner _ _ bound
  rw [here.finalState]
  exact (here.path.afterExit here.selected here.finish.body).toTables.rows owner bound

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
