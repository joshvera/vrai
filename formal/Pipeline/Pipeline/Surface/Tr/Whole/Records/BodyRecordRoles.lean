import Pipeline.Surface.Tr.Whole.Records.BodyRecordBranchScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScope
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleFrame

/-! F0019, #440. Follow the recorded pattern role across value arms in
inference order. The selected arm can write the watched keys itself. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St V IPat)
open BodyStmt.Guard.Observed (Interval unchanged shortInterval boolInterval)

variable {c : Cx} {sp pos : Span} {d i : Nat} {t : Check.Ty} {xs : Arms}
  {b a m y z : St} {order : List Nat} {rows : ArmRows} {w : Option Check.Ty}
  {p : Pattern} {body : SExpr} {pat : IPat} {v : V}

/-- Sibling induction uses the pattern result as the body's input.
The target row is exempt so its own observation can be recovered. -/
def SiblingRole (c : Cx) (sp : Span) (d : Nat) (t : Check.Ty)
    (p : Pattern) (body : SExpr) : Prop :=
  ∀ ⦃a m y pat v w⦄, (Check.patternAt d p t none).run a = .ok (pat,m) →
    (Check.exprAt d body w).run m = .ok (v,y) → Interval c sp a y

theorem SiblingRole.shortBool {path : _root_.Surface.Path} {flag : Bool} {s : Span}
    (short : path.segments.length ≤ 1) (apart : pos ≠ sp) :
    SiblingRole c sp (d+2) t (.mk (.path path) pos) (.mk (.bool flag) s) := by
  intro a m y pat v w check child
  exact .seq (shortInterval short check (.apart (.inr apart))) (boolInterval child)

private theorem SiblingRole.scoped (ih : SiblingRole c sp d t p body)
    (enter : Check.enter.run b = .ok ((),a))
    (check : (Check.patternAt d p t none).run a = .ok (pat,m))
    (child : (Check.exprAt d body w).run m = .ok (v,y))
    (leave : Check.leave.run y = .ok ((),z)) : Interval c sp b z :=
  .seq (unchanged enter (by cases enter; rfl))
    (.seq (ih check child) (unchanged leave (by cases leave; rfl)))

/-- A complete run of siblings includes both scope boundaries.
Only the indices in this run need induction hypotheses. -/
theorem ValueRuns.roleInterval (runs : ValueRuns d xs t b w order rows z)
    (siblings : ∀ j ∈ order, ∀ {p body loc}, xs[j]? = some (.mk p body loc) →
      SiblingRole c sp d t p body) : Interval c sp b z := by
  induction runs with
  | done => exact .empty
  | cons source enter check child leave _ ih =>
    exact .seq ((siblings _ (.head _) source).scoped enter check child leave)
      (ih (fun j mem => siblings j (.tail _ mem)))

/-- Split at the unique checked occurrence of a source row. The
intervals stop before its pattern and resume after its actual body.
In particular, no survival assumption is made about the target. -/
theorem ValueRuns.patternIntervals (runs : ValueRuns d xs t b w order rows z)
    (unique : order.Nodup) (row : (i,pat,v) ∈ rows)
    (index : xs[i]? = some (.mk p body pos))
    (siblings : ∀ j ∈ order, j ≠ i → ∀ {q e loc}, xs[j]? = some (.mk q e loc) →
      SiblingRole c sp d t q e) :
    ∃ q a m target y, BeforeRow d xs t i q target b w order ∧
      Check.enter.run q = .ok ((),a) ∧ Interval c sp b a ∧
      (Check.patternAt d p t none).run a = .ok (pat,m) ∧
      (Check.exprAt d body target).run m = .ok (v,y) ∧ Interval c sp y z := by
  induction runs with
  | done => contradiction
  | @cons start want j r e loc entry result u val past next rest tail finish
      source enter check child leave later ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp row with eq | mem
    · cases eq
      rw [index] at source
      cases source
      refine ⟨_,_,_,_,_,.here,enter,unchanged enter (by cases enter; rfl),check,child,
        .seq (unchanged leave (by cases leave; rfl)) (later.roleInterval ?_)⟩
      intro k hk
      exact siblings k (.tail _ hk) (by rintro rfl; contradiction)
    have ne : j ≠ i := by
      rintro rfl
      apply fresh
      rw [← later.indices]
      exact List.mem_map_of_mem (f := Prod.fst) mem
    obtain ⟨q,a,m,target,y,prior,opened,before,run,expr,after⟩ :=
      ih nd mem (fun k hk => siblings k (.tail _ hk))
    exact ⟨q,a,m,target,y,.next source enter check child leave prior,opened,
      .seq ((siblings j (.head _) ne source).scoped enter check child leave) before,
      run,expr,after⟩

open TypedTLA
open Front (lay layDepth)

/-- The earlier rows leave the active recording frame intact. In
particular the initial owner is still the owner at the target row. -/
theorem BeforeRow.frame {q target Γ}
    (prior : BeforeRow d xs t i q target b w order)
    (frame : BodyStmt.Frame b Γ c) : BodyStmt.Frame q Γ c := by
  induction prior with
  | here => exact frame
  | next _ enter pattern child leave _ ih =>
    exact ih (frame.restore (BodyExpr.armPreserves enter pattern child leave))

theorem InferenceOrder.patternFrame {u start q target Γ e}
    (picked : InferenceOrder xs w u start order)
    (frame : BodyStmt.Frame b Γ c)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (prior : BeforeRow d xs v.ty i q target start w order)
    (enter : Check.enter.run q = .ok ((),a)) : BodyStmt.Frame a Γ c := by
  rw [picked.state] at prior
  have ready := prior.frame (frame.restore (BodyExpr.exprPreserves expr))
  cases enter
  exact ⟨ready.unit,ready.owner,ready.active,ready.recording,
    ⟨ready.scope.receiver,ready.scope.visible⟩⟩

/-- The inference seed, coverage query, recording step and expected
conversion contribute no extra role obligations at a selected match.
The scrutinee and sibling hypotheses are at the smaller checker depth. -/
theorem Visit.roleIntervals {st mid : St} {rs : BodyLimits.RequestRoots st} {e : SExpr}
    {raw result : V} {fuel loc} {Γ : TyEnv} {τ : Ty}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) pos) w raw mid result z fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (index : xs[i]? = some (.mk p body loc))
    (scrutinee : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → Interval c sp b u)
    (siblings : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) →
      ∀ j, j ≠ i → ∀ {q x s}, xs[j]? = some (.mk q x s) → SiblingRole c sp d v.ty q x) :
    ∃ v u a pat m target r y,
      (Check.exprAt d e none).run b = .ok (v,u) ∧
      PatternPath rs d a p v.ty ∧ BodyStmt.Frame a Γ c ∧ Interval c sp b a ∧
      (Check.patternAt d p v.ty none).run a = .ok (pat,m) ∧
      (Check.exprAt d body target).run m = .ok (r,y) ∧
      lay st layDepth r.ty = some τ ∧ Interval c sp y z ∧
      ∃ j, j < checkDepth ∧
        BodyLimits.replayPattern (ValueScan.scanCx c) (j+1) v.ty p = none := by
  obtain ⟨v,u,start,order,rows,finish,_,_,pat,_,_,r,_,expr,picked,runs,cover,found,
    _,_,_,_,layout⟩ := valueArmLayout here index
  obtain ⟨_,_,read⟩ := List.mem_filterMap.mp (List.mem_of_getElem? found)
  have mem := List.mem_of_find?_eq_some read
  obtain ⟨q,a,m,target,y,prior,enter,before,run,child,after⟩ :=
    runs.patternIntervals (picked.perm.nodup_iff.mpr List.nodup_range) mem index
      (fun j _ => siblings expr j)
  have init := scrutinee expr
  rw [picked.state] at before
  refine ⟨v,u,a,pat,m,target,r,y,expr,picked.patternPath here.path index expr prior enter,
    picked.patternFrame here.frame expr prior enter,.seq init before,run,child,layout,?_,here.replayLeaf selected expr
      (.source (List.mem_of_getElem? index))⟩
  obtain ⟨k,x,middle,depth,trace⟩ := BodyExpr.traceExpr here.effective
  have eq := Nat.succ.inj (Nat.succ.inj depth)
  subst k
  have same := trace.body
  rw [here.body] at same
  cases same
  rw [← coverageState cover] at after
  obtain ⟨_,stamp,meet,_⟩ := trace.continuation
  exact .seq after (.finish trace stamp meet trivial)

open BodyStmt.Guard.Observed (shortWrite slot survives vacant)

/-- A recorded short pattern determines the checker result from the
replayed lookup, without equating the initial and final registries. -/
theorem shortRoleResult {path : _root_.Surface.Path} {Γ : TyEnv} {n}
    (short : path.segments.length ≤ 1)
    (frame : BodyStmt.Frame a Γ c)
    (run : (Check.patternAt (d+2) (.mk (.path path) sp) t none).run a = .ok (pat,m))
    (before : Interval c sp (BodyEntry.recordingStart c.st) a)
    (after : Interval c sp m c.st)
    (ok : BodyLimits.replayPattern (ValueScan.scanCx c) (n+1) t (.mk (.path path) sp) = none) :
    pat = (match c.lookupCtor t path with
      | none => .bind
      | some (i,_,_) => .ctor i []) := by
  obtain ⟨role,_,written,kind⟩ := shortWrite short run
  have seen : BodyStmt.Guard.Observed.read (ValueScan.scanCx c) sp = some (t,role) := by
    change slot c sp c.st = _
    rw [survives after]
    simpa only [slot,BodyStmt.Guard.Observed.read,written] using BodyStmt.Guard.Observed.first
      (a := c) (t := t) (role := role) frame.recording frame.unit frame.owner (vacant before)
  have eq := Option.some.inj ((BodyStmt.Guard.Observed.path ok).symm.trans seen)
  have same := (Prod.mk.inj eq).2
  rw [kind,← same]
  change (match (match c.lookupCtor t path with
    | some (i,_,_) => Check.PatternRole.ctor t i
    | none => .binding) with | .binding => IPat.bind | .ctor _ i => .ctor i []) = _
  cases c.lookupCtor t path <;> rfl

/-- The replayed path chooses the result of this checked arm, even
when inference checked a later source row first. The outer intervals
stop at the whole match, not at an assumed pattern visit. -/
theorem Visit.shortRole {st mid : St} {rs : BodyLimits.RequestRoots st} {e : SExpr}
    {raw result : V} {fuel loc} {Γ : TyEnv} {τ : Ty} {path : _root_.Surface.Path}
    (here : Visit rs (d+3) b (.mk (.match_ e xs) pos) w raw mid result z fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (index : xs[i]? = some (.mk (.mk (.path path) sp) body loc))
    (short : path.segments.length ≤ 1)
    (before : Interval c sp (BodyEntry.recordingStart c.st) b)
    (after : Interval c sp z c.st)
    (scrutinee : ∀ {v u}, (Check.exprAt (d+2) e none).run b = .ok (v,u) → Interval c sp b u)
    (siblings : ∀ {v u}, (Check.exprAt (d+2) e none).run b = .ok (v,u) →
      ∀ j, j ≠ i → ∀ {q x s}, xs[j]? = some (.mk q x s) → SiblingRole c sp (d+2) v.ty q x)
    (inside : ∀ {m target r y}, (Check.exprAt (d+2) body target).run m = .ok (r,y) →
      Interval c sp m y) :
    ∃ v u a pat m target r y,
      (Check.exprAt (d+2) e none).run b = .ok (v,u) ∧
      PatternPath rs (d+2) a (.mk (.path path) sp) v.ty ∧
      (Check.patternAt (d+2) (.mk (.path path) sp) v.ty none).run a = .ok (pat,m) ∧
      pat = (match c.lookupCtor v.ty path with
        | none => .bind
        | some (j,_,_) => .ctor j []) ∧
      (Check.exprAt (d+2) body target).run m = .ok (r,y) ∧
      lay st layDepth r.ty = some τ := by
  obtain ⟨v,u,a,pat,m,target,r,y,expr,site,frame,pre,check,child,layout,post,_,_,ok⟩ :=
    here.roleIntervals selected index scrutinee siblings
  exact ⟨v,u,a,pat,m,target,r,y,expr,site,check,shortRoleResult short frame check
    (.seq before pre) (.seq (inside child) (.seq post after)) ok,child,layout⟩

/-- Later alternatives run under the names exported by the first.
The induction may rely on a role already preserved by the prefix.
Replaying a successful bounded run keeps its exact result and state. -/
theorem AlternativeRuns.roleInterval {names ps results}
    (runs : AlternativeRuns d t names b ps results z)
    (items : ∀ p ∈ ps, ∀ {a m pat}, Interval c sp b a →
      (Check.patternAt d p t none).run a = .ok (pat,m) → Interval c sp a m) :
    Interval c sp b z := by
  induction runs with
  | done => exact .empty
  | cons enter check _ leave _ ih =>
    have opened := unchanged (c := c) (sp := sp) enter (by cases enter; rfl)
    have first := items _ (.head _) opened (replayPattern check)
    have prefixRun := opened.seq (first.seq (unchanged leave (by cases leave; rfl)))
    exact .seq prefixRun (ih (fun p mem {_ _ _} gap =>
      items p (.tail _ mem) (.seq prefixRun gap)))

/-- Treat the exporting pattern and the scoped alternatives uniformly
for role survival. Their lexical effects remain distinct. -/
theorem orRoleInterval {ps : List Pattern} {bound}
    (run : (Check.patternAt (d+1) (.mk (.or (p::ps)) pos) t bound).run b = .ok (pat,z))
    (items : ∀ q ∈ p::ps, ∀ {a m result}, Interval c sp b a →
      (Check.patternAt d q t none).run a = .ok (result,m) → Interval c sp a m) :
    Interval c sp b z := by
  obtain ⟨_,_,_,_,head,_,tail⟩ := checkedAlternatives run
  have first := items p (.head _) .empty (replayPattern head)
  refine .seq first (tail.roleInterval ?_)
  intro q mem a m result gap
  exact items q (.tail _ mem) (.seq first gap)

/-- Once the specialized entry is occupied, a repeated short name
cannot displace it, even if the recheck uses an ordinary key. -/
theorem occupiedShortInterval {path : _root_.Surface.Path}
    (hit : (some c.key,c.unit,sp.lo,sp.hi) ∈ b.patternRoles)
    (gap : Interval c sp b a)
    (short : path.segments.length ≤ 1)
    (run : (Check.patternAt (d+2) (.mk (.path path) pos) t none).run a = .ok (pat,m)) :
    Interval c sp a m := by
  apply shortInterval short run
  apply BodyStmt.Guard.Observed.Safe.specialized
  rw [Std.HashMap.mem_iff_isSome_getElem?,← Std.HashMap.get?_eq_getElem?] at hit ⊢
  change (BodyStmt.Guard.Observed.specific c sp a).isSome = true
  rw [BodyStmt.Guard.Observed.specificSurvives gap]
  exact hit

/-- A tuple prefix can extend the current locals. It cannot change
the recording context, receiver or outer scopes. -/
theorem patternListFrame {ps : List (Pattern × Check.Ty)} {results}
    (runs : (ps.mapM fun x => Check.patternAt d x.1 x.2 none).run b = .ok (results,z)) :
    BodyExpr.Lexical.Same true b z ∧ BodyHistory.Pass.Effect true b z := by
  constructor
  · refine BodyExpr.Lexical.listMap (step := fun x => Check.patternAt d x.1 x.2 none)
      (xs := ps) ?_ ⟨rfl,rfl⟩ runs
    exact fun x _ => (BodyExpr.Lexical.step d).patternAt _ _ _ b
  · have safe : BodyHistory.Pass.Safe (ps.mapM fun x => Check.patternAt d x.1 x.2 none) :=
      fun flag start => BodyHistory.Pass.listMap
        (fun _ _ => (BodyHistory.Pass.step d).patternAt _ _ _ flag start)
    exact safe.run runs

/-- Tuple siblings are checked left to right in a shared scope.
A previous child may have extended that scope at the next visit. -/
theorem patternListInterval {ps : List (Pattern × Check.Ty)} {results}
    (runs : (ps.mapM fun x => Check.patternAt d x.1 x.2 none).run b = .ok (results,z))
    (items : ∀ x ∈ ps, ∀ {a m result}, Interval c sp b a →
      (Check.patternAt d x.1 x.2 none).run a = .ok (result,m) → Interval c sp a m) :
    Interval c sp b z := by
  induction ps generalizing b results with
  | nil => rw [List.mapM_nil] at runs; cases runs; exact .empty
  | cons x xs ih =>
    rw [List.mapM_cons] at runs
    obtain ⟨_,_,head,tail⟩ := BodyHistory.bindRun runs
    obtain ⟨_,_,rest,done⟩ := BodyHistory.bindRun tail
    cases done
    have first := items x (.head _) .empty head
    refine .seq first (ih rest ?_)
    intro y mem a m result gap
    exact items y (.tail _ mem) (.seq first gap)

/-- The tuple child selected by the source split is the only child
exempt from the sibling proof. Equal syntax elsewhere stays covered. -/
theorem PatternPath.tupleIntervals {st : St} {rs : BodyLimits.RequestRoots st} {ps ts k}
    {pre rest : List (Pattern × Check.Ty)}
    (parent : PatternPath rs (d+1) b (.mk (.tuple ps) pos) (.tuple ts))
    (checked : (Check.patternAt (d+1) (.mk (.tuple ps) pos) (.tuple ts) none).run b = .ok (pat,z))
    (pass : BodyLimits.replayPattern c (k+1) (.tuple ts) (.mk (.tuple ps) pos) = none)
    (position : ps.zip ts = pre ++ (p,t) :: rest)
    (siblings : ∀ x ∈ pre ++ rest, ∀ {a m result},
      (Check.patternAt d x.1 x.2 none).run a = .ok (result,m) → Interval c sp a m) :
    ∃ a q m, Interval c sp b a ∧ PatternPath rs d a p t ∧
      (Check.patternAt d p t none).run a = .ok (q,m) ∧ Interval c sp m z ∧
      BodyLimits.replayPattern c k t p = none := by
  obtain ⟨_,a,q,m,_,before,site,run,after,ok⟩ := parent.tupleReplay checked pass position
  refine ⟨a,q,m,patternListInterval before ?_,site,run,patternListInterval after ?_,ok⟩
  · intro x mem _ _ _ _
    exact siblings x (List.mem_append_left _ mem)
  · intro x mem _ _ _ _
    exact siblings x (List.mem_append_right _ mem)

open BodyStmt (Frame Separate Spare letEnv)
open BodyStmt.Guard (Lookups Each FieldBudget Layouts Protected Reads indexed)

/-- Run just the translated tuple prefix at its original budget.
Its actual lets and returned context supply the next child's frame. -/
theorem tuplePrefixFrame {Φ : FnTyEnv} {Γ : TyEnv} {x : Var} {ξ : Ty}
    {ps cs ts n results} {pre rest : List (Pattern × Check.Ty)}
    {input : Open Φ (Front.tupTy ts)}
    (split : List.zip ps cs = pre ++ rest)
    (runs : (pre.mapM fun q => Check.patternAt d q.1 q.2 none).run b = .ok (results,a))
    (sites : Each d (Lookups c d) b pre)
    (layouts : Layouts c cs ts) (budget : FieldBudget c n pre)
    (safe : Protected c x) (read : Reads x ξ input)
    (frame : Frame b Γ c) (sep : Separate c) (space : Spare c) :
    ∃ r, subPats .testing n c ts input (indexed pre) ⟨trueO,true,[],c⟩ = .ok r ∧
      Frame a (letEnv r.lets Γ) r.cx ∧ Separate r.cx ∧ Spare r.cx := by
  have fields := BodyStmt.Guard.ordered (i := 0) (ts := ts)
    (BodyStmt.Guard.checked c d) (qs := pre) runs sites (by
      intro j q t hit
      apply BodyStmt.Guard.zipLayouts layouts ps
      rw [split,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
      exact hit)
  obtain ⟨r,run,valid⟩ := fields.run (cx := c) budget rfl rfl safe read BodyStmt.Guard.empty
  exact ⟨r,run,valid.post frame sep space⟩

/-- The actual tuple scan bounds both the translated prefix and
the selected child. Every preceding field consumes one step. -/
theorem tuplePrefixBudget {ps cs n} {pre rest : List (Pattern × Check.Ty)}
    (split : List.zip ps cs = pre ++ (p,t) :: rest)
    (scan : BodyLimits.pattern c false (n+1) (.tuple cs) (.mk (.tuple ps) pos) = .ok ()) :
    FieldBudget c n pre ∧ BodyLimits.pattern c false (n-1-pre.length) t p = .ok () := by
  rw [BodyLimits.pattern.eq_def] at scan
  have all := BodyStmt.Guard.fieldBudget (s := pos) (n := n) (cost := 1)
    (a := c) (qs := ps.zip cs) scan
  rw [split,Nat.add_sub_cancel] at all
  obtain ⟨len,items⟩ := all
  simp only [List.length_append,List.length_cons] at len
  refine ⟨⟨by omega,?_⟩,items (p,t) pre.length ?_⟩
  · intro q j mem
    have hit := List.mem_zipIdx_iff_getElem?.mp mem
    apply items
    rw [List.mem_zipIdx_iff_getElem?,List.getElem?_append_left
      (List.getElem?_eq_some_iff.mp hit).choose]
    exact hit
  · rw [List.mem_zipIdx_iff_getElem?]
    simp

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
