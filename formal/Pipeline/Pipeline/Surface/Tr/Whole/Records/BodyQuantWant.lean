import Pipeline.Surface.Tr.Whole.Records.BodyQuantCases
import Pipeline.Surface.Tr.Whole.Records.BodyQuantScan
import Pipeline.Surface.Tr.Whole.Records.BodyExprDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingPredicate

/-! F0019, #440. Frame a single coercion destination across committed
checker calls. A different occurrence may genuinely need a coercion. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyHistory.Slots (Address)

variable {k : Address} {b a z : St} {e : SExpr} {v y : V} {w : Option Check.Ty}
  {d : Nat} {sp : Span} {c : Cx}

/-- Unlike a type slot, the instance destination is first-write-wins.
Keep its lookup separate from the ordinary fallback. -/
def wantSlot (k : Address) (s : St) : Option Check.Ty :=
  match k.owner with
  | none => s.wantAt.get? (k.unit,k.span.lo,k.span.hi)
  | some name => s.monoWant.get? (name,k.unit,k.span.lo,k.span.hi)

/-- The target of the recording branch, before checking whether a
conversion is needed. An ownerless synthetic call writes neither slot. -/
def writesHere (k : Address) (s : St) (sp : Span) : Prop :=
  s.record = true ∧ s.cur = k.unit ∧ sp = k.span ∧
    if s.inMono || s.synthetic then ∃ name, s.within = some name ∧ k.owner = some name
    else k.owner = none

private theorem otherKey (away : ¬ (b.cur = k.unit ∧ sp = k.span)) :
    (b.cur,sp.lo,sp.hi) ≠ (k.unit,k.span.lo,k.span.hi) := by
  intro same
  obtain ⟨unit,lo,hi⟩ := (Prod.mk.inj same).imp_right Prod.mk.inj
  exact away ⟨unit,congr (congrArg Span.mk lo) hi⟩

private theorem ordinaryWant {t : Check.Ty}
    (active : b.record = true) (mode : (b.inMono || b.synthetic) ≠ true)
    (off : ¬ writesHere k b sp) :
    wantSlot k { b with
      wantAt := b.wantAt.insert (b.cur,sp.lo,sp.hi) t,
      typeClash := b.afterType .coercion none sp t } = wantSlot k b := by
  unfold wantSlot
  cases owner : k.owner with
  | some => rfl
  | none =>
    have diff := otherKey (k := k) (b := b) (sp := sp) fun h =>
      off ⟨active,h.1,h.2,by rw [ite_eq_right mode]; exact owner⟩
    simp only [Std.HashMap.get?_insert,beq_eq_false_iff_ne.mpr diff,Bool.false_eq_true,↓reduceIte]

private theorem instanceWant {t : Check.Ty} {name : String}
    (active : b.record = true) (mode : (b.inMono || b.synthetic) = true)
    (within : b.within = some name) (off : ¬ writesHere k b sp) :
    wantSlot k { b with
      monoWant := b.monoWant.insertIfNew (name,b.cur,sp.lo,sp.hi) t,
      typeClash := b.afterType .coercion (some name) sp t } = wantSlot k b := by
  unfold wantSlot
  cases owner : k.owner with
  | none => rfl
  | some key =>
    have diff : (name,b.cur,sp.lo,sp.hi) ≠ (key,k.unit,k.span.lo,k.span.hi) := by
      intro same
      obtain ⟨rfl,rest⟩ := Prod.mk.inj same
      exact otherKey (k := k) (b := b) (sp := sp) (fun h =>
        off ⟨active,h.1,h.2,by rw [ite_eq_left mode]; exact ⟨_,within,owner⟩⟩) rest
    simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,
      beq_eq_false_iff_ne.mpr diff,false_and,Bool.false_eq_true,↓reduceIte]

set_option maxHeartbeats 1000000 in
/-- Only the two insertion branches of `expectedV` can affect a lookup.
Literal narrowing changes the type record alone. -/
theorem expectedWant (run : (Check.expectedV e v w).run b = .ok (y,z))
    (safe : writesHere k b e.sp → NoDestination v w) : wantSlot k z = wantSlot k b := by
  cases w with
  | none => cases run; rfl
  | some t =>
    have ok := (BodyExpr.expectedResult run).1 t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,read,final⟩ := bindRun run
      cases read
      clear run
      repeat' first | cases final | split at final
    all_goals try solve | unfold wantSlot; split <;> rfl
    all_goals
      have off : ¬ writesHere k b e.sp := by
        intro hit
        rcases safe hit t rfl with no | lit
        · have yes : Check.needsCoerce v.ty t = true := by assumption
          rw [no] at yes
          contradiction
        · contradiction
      have active : b.record = true := by
        have h : (!b.record) ≠ true := by assumption
        simpa using h
      first | exact instanceWant active (by assumption) (by assumption) off
            | exact ordinaryWant active (by assumption) off

private theorem wantOfTables (eq : z.wantAt = b.wantAt ∧ z.monoWant = b.monoWant) :
    wantSlot k z = wantSlot k b := by
  simp only [wantSlot,eq.1,eq.2]

set_option maxHeartbeats 1000000 in
private theorem stampWant (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (inner : (Check.exprInnerAt (d+1) e w).run b = .ok (v,z)) :
    wantSlot k z = wantSlot k a := by
  rw [Check.exprInnerAt,StateT.run_bind,body,BodyHistory.okBind] at inner
  cases active : a.record <;> cases mono : a.inMono <;> cases syn : a.synthetic
  all_goals
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,active,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at inner
      | split at inner
      | cases inner
    all_goals exact wantOfTables ⟨rfl,rfl⟩

open BodyHistory.RecordingFrame

/-- A complete subcall can use an existing, uniform neutrality proof.
The recording suffix of an arbitrary value needs only a proof at the
observed address, using the actual state after its type stamp. -/
def wantPolicy (k : Address) : Policy where
  checked f _ := ∀ ⦃s x t⦄, f.run s = .ok (x,t) → t.wantAt = s.wantAt ∧ t.monoWant = s.monoWant
  value _ s x v w := writesHere k s x.sp → NoDestination v w

/-- Translate the shared source occurrence condition at the actual
expected call. An ownerless synthetic call cannot supply a write. -/
theorem wantClear {j : BodyHistory.Slots.Focus} {m : St}
    (mode : BodyHistory.Slots.Mode.ofState m = j.mode) (away : j.clear e.sp) :
    (wantPolicy j.key).value a m e v w := by
  intro hit
  obtain ⟨_,unit,same,owner⟩ := hit
  apply False.elim
  apply away _ same
  rw [BodyHistory.Slots.FocusAt.live,← mode]
  refine ⟨unit,?_⟩
  change (if m.inMono || m.synthetic then m.within else none) = _
  split at owner
  · rename_i active
    obtain ⟨_,name,key⟩ := owner
    rw [ite_eq_left active,name,key]
  · rename_i off
    rw [ite_eq_right off,owner]

/-- The intrinsic stamp preserves both coercion maps, including at
the protected address. Only the expected call needs separation. -/
theorem wantValues (r : Address) : ValueRules (wantPolicy r) r := by
  constructor
  · intro sp f s mode writes _ _ b x t run
    exact ⟨(writes run).1,(writes run).2.1⟩
  · intro a m e x w mode _ h away
    exact wantClear (j := ⟨r,mode⟩) h away

theorem wantPassive (r : Address) : Passive (wantPolicy r) := by
  intro f same _ s x t done
  cases done
  exact (same s).2

abbrev KeepsWant (k : Address) {α : Type} (f : Check.M α) := Keeps (wantPolicy k) f

theorem wantFrame (run : CommittedInterval (wantPolicy k) b z) :
    wantSlot k z = wantSlot k b := by
  refine frame (p := wantPolicy k) (slot := wantSlot k)
    ⟨fun call neutral => wantOfTables (neutral call),?_⟩ run
  intro _ _ _ _ _ _ _ _ _ trace inner meet safe
  exact (expectedWant meet safe).trans (stampWant trace.body inner)

abbrev DirectResult := Direct (LiteralTree (fun _ => True))

theorem directWant (shape : DirectResult e) (away : Apart k.span e) :
    KeepsWant k (Check.exprAt d e w) := by
  refine shape.keeps (sp := k.span) ?_ ?_ (.inr fun _ => away)
  · intro x i w tree _ s v t run
    exact .checked run fun _ _ _ ok => tree.tables ok
  · intro _ _ _ _ _ ne hit
    exact False.elim (ne hit.2.2.1)

private theorem directReturn {ret : Check.Ty} (shape : DirectResult e) (away : Apart k.span e) :
    KeepsWant k (Check.stepAt d e ret) := by
  intro s result t run
  cases result
  have direct : BodyExpr.Ordinary e ∧ ∀ i, Check.actionCallAt (i+1) e = pure none := by
    cases shape with
    | receiver | tuple | range => exact ⟨trivial,fun _ => rfl⟩
    | base tree =>
      cases tree with
      | atom leaf _ => cases leaf <;> exact ⟨trivial,fun _ => rfl⟩
      | set | map => exact ⟨trivial,fun _ => rfl⟩
  cases d with
  | zero => rw [Check.stepAt] at run; contradiction
  | succ i =>
    rcases BodyExpr.stepValue run direct.1 with ⟨_,_,probe⟩ | ⟨_,_,probe,j,_,_,eq,visit⟩
    · cases i with
      | zero => contradiction
      | succ => rw [direct.2] at probe; cases probe
    · subst i
      rw [direct.2] at probe
      cases probe
      obtain ⟨_,_,_,check⟩ := visit.continuation
      exact directWant shape away check

variable {l r tail : SExpr} {pos : Span} {ret : Check.Ty}

/-- Compress the two literal operand checks using their neutrality
lemma, then include the guard's own expected call even at its own span. -/
private theorem protectedGuard (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) r) :
    KeepsWant k (Check.stepStmtAt (d+5) (.require (.mk (.binary .in_ l r) sp) pos)) := by
  intro s result t run
  cases result
  obtain ⟨_,guard⟩ := BodyStmt.guardRun run
  obtain ⟨_,_,_,depth,trace⟩ := BodyExpr.traceExpr guard
  cases Nat.succ.inj (Nat.succ.inj depth)
  have body := trace.body
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  have ty := (probeRun (d := d) (sp := sp) (l := l) (r := r) (want := some .bool) body).1
  refine complete trace (.checked body ?_) ?_
  · intro a x m check
    obtain ⟨_,_,_,_,_,_,_,_,order⟩ :=
      probeRun (d := d) (sp := sp) (l := l) (r := r) (want := some .bool) check
    exact order.tables (.inl lhs) rhs
  · intro _ _ _ target _
    left
    rw [ty]
    cases target <;> rfl

/-- The interval is the actual action loop and return. The return can
write a destination elsewhere, including in nested tuple elements. -/
theorem guardInterval (lhs : LiteralTree (fun _ => True) l) (rhs : LiteralTree (fun _ => True) r)
    (shape : DirectResult tail) (away : Apart k.span tail) :
    KeepsWant k (BodyStmt.steps (d+5) ret [.require (.mk (.binary .in_ l r) sp) pos] tail) := by
  intro s result t run
  cases result
  obtain ⟨_,head,last⟩ := BodyStmt.stepsCons run
  simp only [BodyStmt.steps,List.forIn_nil,pure_bind] at last
  exact .seq (protectedGuard lhs rhs head) (directReturn shape away last)

def wantAddress (c : Cx) (pos : Span) (owner : Option String) : Address :=
  ⟨c.unit,owner,pos,none,none⟩

/-- Start at empty destination tables (in particular, recordingStart).
Only the prefix before the guard and suffix after the return remain.
For an isolated action starting with empty tables both can be empty. -/
structure GuardSite (c : Cx) (b z : St) (tail : SExpr) (site : Span) : Prop where
  apart : Apart site tail
  outside : ∃ start : St, start.wantAt = ∅ ∧ start.monoWant = ∅ ∧
    ∀ owner, owner = some c.key ∨ owner = none →
      let policy := wantPolicy (wantAddress c site owner)
      CommittedInterval policy start b ∧ CommittedInterval policy z c.st

/-- The two projections use the expression lane's registry directly.
In particular there is no additional premise for constant assignments. -/
theorem ordinaryTypeFrame (st : St)
    (steps : ∀ u sp, Rules (typePolicy u sp) ⟨u,none,sp,none,none⟩) :
    BodyExpr.OrdinaryFrame BodyExpr.ordinaryType st := by
  intro g m w p u sp k sig registered direct
  exact (steps u sp).typeSlot p sig registered direct

theorem ordinaryWantFrame (st : St)
    (steps : ∀ u sp, let r : Address := ⟨u,none,sp,none,none⟩
      Rules (wantPolicy r) r) :
    BodyExpr.OrdinaryFrame BodyExpr.ordinaryWant st := by
  intro g m w p u sp k sig registered direct
  exact wantFrame ((steps u sp).ordinary (p := p) sig registered direct)

/-- Instantiate the completed checker induction at a single ordinary
or keyed destination, including all visited declaration modes. -/
theorem wantRules (r : Address) : Rules (wantPolicy r) r :=
  Rules.ofIntrinsic (wantPassive r) (wantValues r)
    (BodyExpr.Ordinary.intrinsic (wantPassive r) (wantValues r))

/-- Both ordinary projections now have exactly the registry premises
of OrdinaryFrame. No recursive checker input remains. -/
theorem ordinaryRecordings (st : St) :
    BodyExpr.OrdinaryFrame BodyExpr.ordinaryType st ∧
    BodyExpr.OrdinaryFrame BodyExpr.ordinaryWant st := by
  apply ordinaryFrames
  intro u site
  have values := BodyExpr.Ordinary.pairValues (a := ⟨u,none,site,none,none⟩) rfl
  exact Rules.ofIntrinsic BodyExpr.Ordinary.passive values
    (BodyExpr.Ordinary.intrinsic BodyExpr.Ordinary.passive values)

section CommittedGuard
open BodyHistory
open BodyHistory.Slots (quiet home Good statements blockSites)

variable {g : Graph} {model : String} {history : BodyHistory.History g model c.st}
  {rs : BodyLimits.RequestRoots c.st} {job : Visit} {q : BodyHistory.Block}
  {stmt : Span} {parent : SExpr} {out u : St} {i : Nat}

/-- Only an instance needs extra source data for an ordinary miss.
The direct-job premise never tests a generated body's spans. -/
structure FallbackInputs {st : St} (history : BodyHistory.History g model st)
    (unit : Nat) (site : Span) : Prop where
  signatures : BodyExpr.Registry.SignatureSupport (quiet ⟨unit,none,site,none,none⟩) st
  registered : ∀ j f, f ∈ (Pass.items st j).map (·.2.2) →
    Good (quiet ⟨unit,none,site,none,none⟩ j) f.body
  direct : ∀ a ∈ history.visits, ∀ block, blockAt a = some block → Slots.generated a.job = false →
    home a.job = unit → Slots.Apart site (Slots.bodySites block.item)

/-- A generated method spends its occurrence in a stamped impl.
Regular methods are absent from the direct headers. A formula-shaped
method uses the registry frame even if its body has the same span.
Every ordinary coercion needs an ordinary type at the same address. -/
theorem generatedOrdinaryEmpty {st : St} {w : BodyHistory.History g model st}
    {roots : BodyLimits.RequestRoots st}
    {site : Span} (p : Phases w) (selected : BodyLimits.roots st = .ok roots)
    (mem : job ∈ w.visits) (hit : blockAt job = some q)
    (cost : Slots.Cost site (Slots.bodySites q.item) 1) (gen : Slots.generated job.job = true) :
    BodyExpr.ordinaryType st (home job.job) site = none ∧
      BodyExpr.ordinaryWant st (home job.job) site = none := by
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have row := Slots.lines p uniq mem
  have source : q.item ∈ Slots.sourceFns st (home job.job) := by
    rw [(row.block _ hit).2.1]; exact row.source
  have absent : BodyExpr.ordinaryType st (home job.job) site = none := by
    by_cases regular : Pass.formulaClass q.item = none
    · apply BodyExpr.omittedFallback p inj uniq row.unit source cost regular
      intro listed
      have origin : BodyExpr.Registry.Origin st (home job.job) q.item := by
        rw [(row.block _ hit).2.1]
        exact (BodyExpr.Registry.schedule p (BodyExpr.Registry.registered p)).2 _
          (BodyExpr.generatedMember p mem gen)
      exact origin.notDirect (BodyExpr.directSource inj row.unit cost listed)
    have overlap : BodyExpr.QueuedOverlap st q.key (home job.job) site := by
      refine ⟨_,_,w,job,q,mem,hit,gen,rfl,rfl,cost,BodyExpr.queuedSource p mem gen row hit,
        .inl ⟨regular,?_⟩⟩
      intro other block
      exact BodyExpr.formulaDirectApart (BodyExpr.formulaWeight inj row.unit source cost regular)
    exact (BodyExpr.Registry.formulaOnly selected overlap).absent selected (.inl rfl)
      (ordinaryRecordings st).1
  refine ⟨absent,?_⟩
  have missing := mt ((BodyExpr.Coercion.checked w.checked).1 (home job.job,site.lo,site.hi))
    (by simpa [BodyExpr.ordinaryType] using absent)
  simp [BodyExpr.ordinaryWant,missing]

/-- An inactive key and a direct job's inactive ordinary slot
use the source charge of the chosen body. An instance does not pay
for an ordinary slot, so use its three registry inputs instead. -/
theorem inactiveObservation {site : Span} {owner : Option String} {policy : Policy}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (mem : job ∈ history.visits) (hit : blockAt job = some q)
    (cost : Slots.Cost site (Slots.bodySites q.item) 1)
    (which : owner = some q.key ∨ owner = none)
    (off : (Slots.localMode job.job q.key).owner ≠ owner)
    (rules : Rules policy ⟨home job.job,owner,site,none,none⟩)
    (fallback : Slots.generated job.job = true → FallbackInputs history (home job.job) site) :
    CommittedInterval policy history.source c.st := by
  rcases which with rfl | rfl
  · exact rules.inactive p selected mem hit cost (.inr rfl) (fun _ => rfl) off
  by_cases gen : Slots.generated job.job = true
  · have src := fallback gen
    exact .seq (rules.ordinary (p := p) src.signatures src.registered src.direct)
      (rules.passive.output p)
  exact rules.inactive p selected mem hit cost (.inl rfl) (fun h => (gen h).elim) off

/-- Recover the checked context just before a guard and resume after
its full expression. The same prefix preserves the destination slot
even when intervening statements have changed the bindings. -/
theorem guardWindow {entry : St} {ss xs : List SStmt}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result ss tail).run entry = .ok ((),z))
    (prev : Before (checkDepth-1) entry ss b (.require parent stmt :: xs))
    (run : (Check.exprAt (checkDepth-2) parent (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out parent e u) :
    let k := Slots.focus (Slots.localMode job.job q.key) e.sp
    Slots.Room e.sp (BodyLimits.Occurrence.visit (checkDepth-1) (.expr parent)) 1 ∧
      Slots.State k b ∧ CommittedInterval (wantPolicy k.key) entry b ∧ Active k out ∧
      Slots.Apart e.sp (Slots.suffixSites (checkDepth-1) xs tail) := by
  have plain := BodyStmt.plainAt (atBlockOf atPos hit)
  obtain ⟨cost,slot⟩ := guardLocalAfter plain action body enter prev run child
  obtain ⟨start,on,room,_⟩ := actionStates p selected atPos hit cost slot action body enter loop
  rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
  change Slots.Room e.sp (Slots.suffixSites (checkDepth-1) ss tail) 1 at room
  let k := Slots.focus (Slots.localMode job.job q.key) e.sp
  have costHere : Slots.Cost e.sp (Slots.suffixSites (checkDepth-1)
      (.require parent stmt :: xs) tail) 1 := by
    rw [Slots.suffixCons,statements]
    exact Slots.Cost.seq (child.cost _) Slots.growsSuffix
  have ok := wantPassive k.key
  have values := wantValues k.key
  obtain ⟨prior,available,pre⟩ := actionPrefix (k := k) ok values
    (BodyExpr.Ordinary.intrinsic ok values) prev costHere room start
  change Slots.Room e.sp (Slots.suffixSites (checkDepth-1) (.require parent stmt :: xs) tail) 1 at available
  rw [Slots.suffixCons,statements] at available
  obtain ⟨first,rest⟩ := available.split (child.cost _) Slots.growsSuffix
  exact ⟨first,prior,pre,activeOfSaved (child.protect prior (prev.progress.record.trans on) first).1,
    rest.none Slots.growsSuffix⟩

theorem guardResumeAfter {entry : St} {ss xs : List SStmt}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result ss tail).run entry = .ok ((),z))
    (prev : Before (checkDepth-1) entry ss b (.require parent stmt :: xs))
    (run : (Check.exprAt (checkDepth-2) parent (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out parent e u) :
    let k := Slots.focus (Slots.localMode job.job q.key) e.sp
    Slots.State k b ∧ CommittedInterval (wantPolicy k.key) entry b ∧ Active k out ∧
      Slots.Apart e.sp (Slots.suffixSites (checkDepth-1) xs tail) :=
  (guardWindow p selected atPos hit action body enter loop prev run child).2

/-- Resume at the output of the entire guard, even when the
selected occurrence finished earlier inside it. The suffix has no
remaining source charge for this span. -/
theorem guardResume {xs : List SStmt}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = true)
    (body : q.item.body = .mk (.require parent stmt :: xs) tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result (.require parent stmt :: xs) tail).run b =
      .ok ((),z))
    (run : (Check.exprAt (checkDepth-2) parent (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out parent e u) :
    Active (Slots.focus (Slots.localMode job.job q.key) e.sp) out ∧
      Slots.Apart e.sp (Slots.suffixSites (checkDepth-1) xs tail) :=
  (guardResumeAfter p selected atPos hit action body enter loop .here run child).2.2

/-- Intervals on either side of a checked guard, at the observation's
actual owner. Align its expression exit with the first remaining step. -/
theorem guardSuffixAfter {entry : St} {ss xs : List SStmt} {owner : Option String}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result ss tail).run entry = .ok ((),z))
    (prev : Before (checkDepth-1) entry ss b (.require parent stmt :: xs))
    (run : (Check.exprAt (checkDepth-2) parent (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out parent e u)
    (live : (Slots.localMode job.job q.key).owner = owner) :
    CommittedInterval (wantPolicy ⟨home job.job,owner,e.sp,none,none⟩) entry b ∧
      CommittedInterval (wantPolicy ⟨home job.job,owner,e.sp,none,none⟩) out z := by
  obtain ⟨_,pre,start,rest⟩ := guardResumeAfter p selected atPos hit action body enter loop prev run child
  obtain ⟨_,first,last⟩ := BodyStmt.stepsCons (prev.rest loop)
  obtain ⟨_,test⟩ := BodyStmt.guardRun (d := checkDepth-2) first
  rw [run] at test
  cases test
  unfold Slots.focus at pre start
  rw [Slots.modeUnit,live] at pre start
  let a : Address := ⟨home job.job,owner,e.sp,none,none⟩
  have bodies := BodyExpr.Ordinary.intrinsic (wantPassive a) (wantValues a)
  exact ⟨pre,(Walks.actionSuffix (wantPassive a) (wantValues a) bodies rest last start).2⟩

/-- At entry, only the interval after the guard is needed. -/
theorem guardSuffix {xs : List SStmt} {owner : Option String}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = true)
    (body : q.item.body = .mk (.require parent stmt :: xs) tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result (.require parent stmt :: xs) tail).run b =
      .ok ((),z))
    (run : (Check.exprAt (checkDepth-2) parent (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out parent e u)
    (live : (Slots.localMode job.job q.key).owner = owner) :
    CommittedInterval (wantPolicy ⟨home job.job,owner,e.sp,none,none⟩) out z :=
  (guardSuffixAfter p selected atPos hit action body enter loop .here run child live).2

/-- A charged body supplies only its interval at the active owner.
Selection protects the inactive lookup, including generated fallback. -/
private theorem chargedDestination {entry : St}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (cost : Slots.Cost e.sp (Slots.bodySites q.item) 1) (slot : Slots.Local q e u)
    (enter : Check.enter.run q.start = .ok ((),entry)) (leave : ExitAt q z)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (inside : let mode := Slots.localMode job.job q.key
      CommittedInterval (wantPolicy ⟨home job.job,mode.owner,e.sp,none,none⟩) entry z) :
    c.wantAtRec c.unit e.sp = none := by
  have mem := List.mem_of_getElem? atPos
  have observe (owner) (which : owner = some q.key ∨ owner = none)
      (indexed : Slots.generated job.job = true → owner = some q.key) :
      CommittedInterval (wantPolicy ⟨home job.job,owner,e.sp,none,none⟩) history.source c.st := by
    have rules := wantRules ⟨home job.job,owner,e.sp,none,none⟩
    by_cases live : (Slots.localMode job.job q.key).owner = owner
    · obtain ⟨pre,post⟩ := rules.chargedLoop p selected atPos hit cost slot which.symm indexed enter leave
      subst owner
      exact .seq pre (.seq inside post)
    · exact rules.inactive p selected mem hit cost which.symm indexed live
  have read (owner) (which : owner = some q.key ∨ owner = none) :
      wantSlot ⟨home job.job,owner,e.sp,none,none⟩ c.st = none := by
    by_cases indexed : Slots.generated job.job = true → owner = some q.key
    · rw [wantFrame (observe owner which indexed)]
      have initial := recordingStartOfStable (w := history) (resolvedInputStability history)
      have ordinary : history.source.wantAt = ∅ := by rw [initial]; rfl
      have keyed : history.source.monoWant = ∅ := by rw [initial]; rfl
      cases owner <;> simp [wantSlot,ordinary,keyed]
    · have gen : Slots.generated job.job = true := by
        apply Classical.byContradiction
        exact fun off => indexed fun yes => (off yes).elim
      rw [which.resolve_left fun same => indexed fun _ => same]
      exact (generatedOrdinaryEmpty p selected mem hit cost gen).2
  change (wantSlot (wantAddress c e.sp (some c.key)) c.st).orElse
    (fun _ => wantSlot (wantAddress c e.sp none) c.st) = none
  rw [key]
  simp only [wantAddress,unit,read _ (.inl rfl),read _ (.inr rfl)]
  rfl

private theorem beforeReturn {entry a : St} {ss xs : List SStmt}
    (steps : BodyLayout.TailSlot.Prefix d true b a xs)
    (prev : Before d entry ss a xs) : Before d entry ss b [] := by
  induction steps with
  | here => exact prev
  | next head _ ih => exact ih (.next prev head)

/-- Match the result of the step checker with the actual value run.
A probe which changed the state requires its own interval. -/
private theorem returnedStep {t : Check.Ty}
    (form : BodyExpr.Ordinary tail)
    (miss : (Check.actionCallAt d tail).run b = .ok (none,b))
    (run : (Check.exprAt d tail (some t)).run b = .ok (v,out))
    (step : (Check.stepAt (d+1) tail t).run b = .ok ((),z)) : z = out := by
  rcases BodyExpr.stepValue step form with ⟨_,_,test⟩ | ⟨_,_,test,_,_,_,eq,visit⟩
  · rw [miss] at test
    cases test
  rw [miss] at test
  cases test
  obtain ⟨_,_,_,last⟩ := visit.continuation
  rw [← eq,run] at last
  cases last
  rfl

/-- Charge the return's child to this block and no other visit.
The step proof provides both the local slot and the scope exit. -/
theorem returnDestinationAt {entry : St} {ss : List SStmt}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (steps : BodyLayout.TailSlot.Prefix (checkDepth-1) true b entry ss)
    (form : BodyExpr.Ordinary tail)
    (miss : (Check.actionCallAt (checkDepth-2) tail).run b = .ok (none,b))
    (run : (Check.exprAt (checkDepth-2) tail (some q.sig.result)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out tail e u)
    (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (first : let k := Slots.focus (Slots.localMode job.job q.key) e.sp
      Active k b → Slots.Room e.sp (BodyLimits.Occurrence.visit (checkDepth-1) (.expr tail)) 1 →
        CommittedInterval (wantPolicy k.key) b out) :
    c.wantAtRec c.unit e.sp = none := by
  have prev := beforeReturn steps .here
  obtain ⟨_,_,block,_⟩ := blockTables (history.completed job (List.mem_of_getElem? atPos)) hit action
  rw [body,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.stepBlockRun] at block
  obtain ⟨_,_,opened,loop,_⟩ := scopeRun block
  rw [enter] at opened
  cases opened
  have last := prev.rest loop
  simp only [BodyStmt.steps,List.forIn_nil,pure_bind] at last
  have endAt := returnedStep form miss run last
  rw [endAt] at loop last
  have inside := child.returned (.action last)
  obtain ⟨cost,slot⟩ := Slots.fromOrdinarySuffix (u := u) (BodyStmt.plainAt (atBlockOf atPos hit))
    (Slots.ordinaryRoot (.inl action)) body enter inside.costSuffix (by
      intro mode n h on room a value trace
      rw [action] at trace
      exact steps.keep inside h on room trace)
  have leave : ExitAt q out := actionBoundary action body enter loop
  obtain ⟨start,_,room,_⟩ := loopStates p selected atPos hit cost slot enter leave
  rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
  change Slots.Room e.sp (Slots.suffixSites (checkDepth-1) ss tail) 1 at room
  let k := Slots.focus (Slots.localMode job.job q.key) e.sp
  have ok := wantPassive k.key
  have values := wantValues k.key
  obtain ⟨prior,paid,pre⟩ := actionPrefix (k := k) ok values
    (BodyExpr.Ordinary.intrinsic ok values) prev inside.costSuffix room start
  rw [Slots.suffixNil] at paid
  have homeEq := unit.symm.trans (prior.cur.trans (Slots.modeUnit _ _))
  have key := Option.some.inj (owner.symm.trans (prior.within.trans (Slots.modeKey _ _)))
  have interval := pre.seq (first (activeOfState prior) paid)
  unfold k Slots.focus at interval
  rw [Slots.modeUnit] at interval
  exact chargedDestination p selected atPos hit cost slot enter leave homeEq key interval

/-- The reached predicate supplies the caller identity at its tail.
Use the charged operand to recover that mode through all earlier lets. -/
theorem predicateDestinationAt {entry : St} {ss : List SStmt}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = false) (result : q.sig.result = .bool)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (prev : BodyLayout.TailSlot.Prefix (checkDepth-1) false b entry ss)
    (run : (Check.exprAt (checkDepth-1) tail (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out tail e u)
    (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (first : let k := Slots.focus (Slots.localMode job.job q.key) e.sp
      Active k b → Slots.Room e.sp (BodyLimits.Occurrence.visit (checkDepth-1) (.expr tail)) 1 →
        CommittedInterval (wantPolicy k.key) b out) :
    c.wantAtRec c.unit e.sp = none := by
  obtain ⟨leave,cost,slot⟩ := predicateBlock (BodyStmt.plainAt (atBlockOf atPos hit))
    action result body enter prev run child
  obtain ⟨start,_,room,_⟩ := loopStates p selected atPos hit cost slot enter leave
  rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
  change Slots.Room e.sp (Slots.suffixSites (checkDepth-1) ss tail) 1 at room
  let k := Slots.focus (Slots.localMode job.job q.key) e.sp
  have ok := wantPassive k.key
  have values := wantValues k.key
  obtain ⟨prior,_,paid,pre⟩ := predicatePrefix (k := k) ok values
    (BodyExpr.Ordinary.intrinsic ok values) prev (child.cost _) room start
  have homeEq := unit.symm.trans (prior.cur.trans (Slots.modeUnit _ _))
  have key := Option.some.inj (owner.symm.trans (prior.within.trans (Slots.modeKey _ _)))
  have interval := pre.seq (first (activeOfState prior) paid)
  unfold k Slots.focus at interval
  rw [Slots.modeUnit] at interval
  exact chargedDestination p selected atPos hit cost slot enter leave homeEq key interval

theorem predicateDestination {entry : St} {ss : List SStmt}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = false) (result : q.sig.result = .bool)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (prev : BodyLayout.TailSlot.Prefix (checkDepth-1) false b entry ss)
    (run : (Check.exprAt (checkDepth-1) tail (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out tail e u)
    (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (first : let mode := Slots.localMode job.job q.key
      CommittedInterval (wantPolicy ⟨home job.job,mode.owner,e.sp,none,none⟩) b out) :
    c.wantAtRec c.unit e.sp = none := by
  apply predicateDestinationAt p selected atPos hit action result body enter prev run child unit owner
  intro k _ _
  unfold k Slots.focus
  rw [Slots.modeUnit]
  exact first

/-- The local guard interval is needed only at its actual owner.
Both final lookups start empty. Selection and the committed schedule
supply the prefix, the rest of the action and all later visits. -/
theorem guardDestinationAfter {entry : St} {ss xs : List SStmt}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result ss tail).run entry = .ok ((),z))
    (prev : Before (checkDepth-1) entry ss b (.require parent stmt :: xs))
    (run : (Check.exprAt (checkDepth-2) parent (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out parent e u)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (first : let mode := Slots.localMode job.job q.key
      CommittedInterval (wantPolicy ⟨home job.job,mode.owner,e.sp,none,none⟩) b out) :
    c.wantAtRec c.unit e.sp = none := by
  have plain := BodyStmt.plainAt (atBlockOf atPos hit)
  obtain ⟨cost,slot⟩ := guardLocalAfter plain action body enter prev run child
  obtain ⟨front,rest⟩ := guardSuffixAfter p selected atPos hit action body enter loop prev run child rfl
  exact chargedDestination p selected atPos hit cost slot enter
    (actionBoundary action body enter loop) unit key (.seq front (.seq first rest))

/-- Destination at an occurrence in the first guard. -/
theorem guardDestination {xs : List SStmt}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = true)
    (body : q.item.body = .mk (.require parent stmt :: xs) tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result (.require parent stmt :: xs) tail).run b =
      .ok ((),z))
    (run : (Check.exprAt (checkDepth-2) parent (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out parent e u)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (first : let mode := Slots.localMode job.job q.key
      CommittedInterval (wantPolicy ⟨home job.job,mode.owner,e.sp,none,none⟩) b out) :
    c.wantAtRec c.unit e.sp = none :=
  guardDestinationAfter p selected atPos hit action body enter loop .here run child unit key first

/-- A literal membership test accounts for its own destination and
those of any reached operand, including nested elements. The suffix
can check arbitrary statements and a quantified return. -/
theorem membershipDestinationAfter {entry : St} {ss xs : List SStmt}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result ss tail).run entry = .ok ((),z))
    (prev : Before (checkDepth-1) entry ss b (.require (.mk (.binary .in_ l r) sp) stmt :: xs))
    (run : (Check.exprAt (checkDepth-2) (.mk (.binary .in_ l r) sp) (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out (.mk (.binary .in_ l r) sp) e u)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (lhs : LiteralTree (fun _ => True) l) (rhs : LiteralTree (fun _ => True) r) :
    c.wantAtRec c.unit e.sp = none := by
  apply guardDestinationAfter p selected atPos hit action body enter loop prev run child unit key
  obtain ⟨_,first,_⟩ := BodyStmt.stepsCons (prev.rest loop)
  obtain ⟨_,test⟩ := BodyStmt.guardRun (d := checkDepth-2) first
  rw [run] at test
  cases test
  exact protectedGuard (d := checkDepth-6) lhs rhs first

/-- Literal membership in the first guard. -/
theorem membershipDestination {xs : List SStmt}
    (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (action : q.sig.action = true)
    (body : q.item.body = .mk (.require (.mk (.binary .in_ l r) sp) stmt :: xs) tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result
      (.require (.mk (.binary .in_ l r) sp) stmt :: xs) tail).run b = .ok ((),z))
    (run : (Check.exprAt (checkDepth-2) (.mk (.binary .in_ l r) sp) (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out (.mk (.binary .in_ l r) sp) e u)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (lhs : LiteralTree (fun _ => True) l) (rhs : LiteralTree (fun _ => True) r) :
    c.wantAtRec c.unit e.sp = none :=
  membershipDestinationAfter p selected atPos hit action body enter loop .here run child unit key lhs rhs

/-- Both sides of the guard come from the committed schedule. The
return is disjoint because this occurrence already spends the block's
single source charge. -/
theorem GuardSite.ofVisit (p : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (action : q.sig.action = true) (body : q.item.body = .mk [.require parent stmt] tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result [.require parent stmt] tail).run b =
      .ok ((),z))
    (run : (Check.exprAt (checkDepth-2) parent (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out parent e u)
    (rules : ∀ owner, owner = some q.key ∨ owner = none →
      let r : Address := ⟨home job.job,owner,e.sp,none,none⟩
      Rules (wantPolicy r) r)
    (fallback : Slots.generated job.job = true → FallbackInputs history (home job.job) e.sp) :
    GuardSite c b z tail e.sp := by
  have mem := List.mem_of_getElem? atPos
  have plain := BodyStmt.plainAt (atBlockOf atPos hit)
  obtain ⟨cost,slot⟩ := guardLocal plain action body enter run child
  constructor
  · have rest := (guardResume p selected atPos hit action body enter loop run child).2
    rw [Slots.suffixNil] at rest
    exact ⟨checkDepth-2,rest⟩
  · refine ⟨history.source,?_,?_,?_⟩
    · rw [recordingStartOfStable (w := history) (resolvedInputStability history)]; rfl
    · rw [recordingStartOfStable (w := history) (resolvedInputStability history)]; rfl
    intro owner own
    simp only [wantAddress,unit]
    rw [key] at own
    rcases own with rfl | rfl
    · exact (rules _ (.inl rfl)).charged p selected atPos hit cost slot (.inr rfl)
        (fun _ => rfl) action body enter loop
    · have ordinary := rules _ (.inr rfl)
      by_cases gen : Slots.generated job.job = true
      · have source := fallback gen
        exact ordinary.fallback p mem hit gen source.signatures source.registered source.direct
          action body enter loop
      exact ordinary.charged p selected atPos hit cost slot (.inl rfl)
        (fun h => (gen h).elim) action body enter loop

end CommittedGuard

theorem guardPlain {site : Span} (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) r) (shape : DirectResult tail)
    (run : (BodyStmt.steps (d+5) ret [.require (.mk (.binary .in_ l r) sp) pos] tail).run b =
      .ok ((),z))
    (support : GuardSite c b z tail site) : c.wantAtRec c.unit site = none := by
  have read (owner) (key : owner = some c.key ∨ owner = none) :
      wantSlot (wantAddress c site owner) c.st = none := by
    obtain ⟨start,ordinary,keyed,frames⟩ := support.outside
    obtain ⟨first,last⟩ := frames owner key
    have body := guardInterval (k := wantAddress c site owner) lhs rhs shape support.apart run
    rw [wantFrame (first.seq (body.seq last))]
    cases owner <;> simp [wantSlot,wantAddress,ordinary,keyed]
  change (wantSlot (wantAddress c site (some c.key)) c.st).orElse
    (fun _ => wantSlot (wantAddress c site none) c.st) = none
  rw [read _ (.inl rfl),read _ (.inr rfl)]
  rfl

private theorem LiteralTree.transport {p q : Span → Prop} (tree : LiteralTree p e)
    (lift : ∀ s, p s → q s) : LiteralTree q e := by
  induction tree with
  | atom leaf h => exact .atom leaf (lift _ h)
  | set h _ each => exact .set (lift _ h) each
  | map h _ _ keys values => exact .map (lift _ h) keys values

variable {xs : List SExpr} {setPos : Span} {j n : Nat} {Φ : FnTyEnv} {Γ : TyEnv}

/-- Plain literal membership has no recursive operand cases even
below a comparison or another membership probe. -/
theorem plainMemberChildren {mid : St}
    (lhs : LiteralTree (fun site => c.wantAtRec c.unit site = none) l)
    (rhs : LiteralTree (fun site => c.wantAtRec c.unit site = none) (.mk (.set xs) setPos)) :
    ProbeChildren d j n Φ Γ c b mid l (.mk (.set xs) setPos) False (NeedsTranslation c) := by
  intro x m t start expected y u order
  refine ⟨fun h => False.elim h,?_⟩
  split
  · exact ⟨fun h => False.elim h,fun _ h => False.elim (h lhs),
      fun _ h => False.elim (h rhs)⟩
  · exact fun _ _ _ => ⟨fun h => False.elim (h lhs),fun h => False.elim (h rhs)⟩

/-- The operand obligations for literal membership in a guard.
Neither scanner branch needs a child translation or a final-state
lookup premise. -/
theorem guardChildren {mid : St}
    (lhs : LiteralTree (GuardSite c b z tail) l)
    (rhs : LiteralTree (GuardSite c b z tail) (.mk (.set xs) setPos))
    (shape : DirectResult tail)
    (run : (BodyStmt.steps (d+5) ret
      [.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) pos] tail).run b = .ok ((),z)) :
    ProbeChildren d j n Φ Γ c b mid l (.mk (.set xs) setPos) False (NeedsTranslation c) := by
  have plain := fun site => guardPlain (site := site) (c := c)
    (lhs.transport (fun _ _ => trivial)) (rhs.transport (fun _ _ => trivial)) shape run
  exact plainMemberChildren (lhs.transport plain) (rhs.transport plain)

/-- At the reached guard, recover the parent lookup as well. The suffix
starts at precisely the output of the guard's own checker visit. -/
theorem framedGuardReady {st m mid : St} {rs : BodyLimits.RequestRoots st} {raw : V}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v m (n+2) Φ Γ c .bool)
    (scan : BodyLimits.Scanned (j+1) c (n+2)
      (.value (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)))
    (lhs : LiteralTree (GuardSite c b z tail) l)
    (rhs : LiteralTree (GuardSite c b z tail) (.mk (.set xs) setPos))
    (parent : GuardSite c b z tail sp) (shape : DirectResult tail)
    (run : (BodyStmt.steps (d+5) ret
      [.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) pos] tail).run b = .ok ((),z)) :
    BodyExpr.Ready (n+2) Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) .bool := by
  have plain := guardPlain (lhs.transport (fun _ _ => trivial)) (rhs.transport (fun _ _ => trivial))
    shape run parent
  apply scannedMembership here plain scan
  intro i eq _
  cases Nat.succ.inj eq
  exact probeChildrenAtVisit here (guardChildren lhs rhs shape run)

private def LiteralMemberInputs (d j k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (b mid : St) (l r : SExpr) (sp : Span) : Prop :=
  c.wantAtRec c.unit sp = none ∧
    (ProbeRun d b l r mid → ProbeChildren d j k Φ Γ c b mid l r False (NeedsTranslation c))

private theorem observedMemberInputs {st mid out : St} {rs : BodyLimits.RequestRoots st}
    {raw : V} {τ : Ty}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos))
    (read : ∀ {e post}, BodyLayout.InsideValue b out
      (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) e post → c.wantAtRec c.unit e.sp = none) :
    LiteralMemberInputs d j (n-2) Φ Γ c b mid l (.mk (.set xs) setPos) sp := by
  obtain ⟨_,_,_,run⟩ := here.continuation
  refine ⟨read (.here run),?_⟩
  intro probe
  obtain ⟨_,_,_,_,_,_,_,order⟩ := probe
  obtain ⟨left,right⟩ := order.observe (q := fun site => c.wantAtRec c.unit site = none)
    here.toTrace lhs rhs (fun child _ => read child)
  exact plainMemberChildren left right

private theorem LiteralMemberInputs.ready {st mid out : St} {rs : BodyLimits.RequestRoots st} {raw : V}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l r) sp)
      (some .bool) raw mid v out (n+2) Φ Γ c .bool)
    (scan : BodyLimits.Scanned (j+1) c (n+2) (.value (.mk (.binary .in_ l r) sp)))
    (inputs : LiteralMemberInputs d j n Φ Γ c b mid l r sp) :
    BodyExpr.Ready (n+2) Φ Γ c (.mk (.binary .in_ l r) sp) .bool := by
  apply scannedMembership here inputs.1 scan
  intro k eq probe
  cases Nat.succ.inj eq
  exact probeChildrenAtVisit here (inputs.2 probe)

open BodyHistory in
open BodyHistory.Slots (home) in
/-- One traversal of the committed interval supplies both the
parent lookup and the two operand trees in the actual probe order. -/
private theorem scheduledGuardInputs {τ : Ty} {entry : St} {ss : List SStmt}
    {g : Graph} {model : String} {history : BodyHistory.History g model c.st}
    {rs : BodyLimits.RequestRoots c.st} {job : BodyHistory.Visit} {q : BodyHistory.Block}
    {i : Nat} {stmt : Span} {rest : List SStmt} {mid out : St} {raw : V}
    (here : BodyExpr.ExprReached rs (checkDepth-6+2) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (p : Phases history) (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result ss tail).run entry = .ok ((),z))
    (prev : Before (checkDepth-1) entry ss b
      (.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) stmt :: rest))
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    LiteralMemberInputs (checkDepth-6) j (n-2) Φ Γ c b mid l (.mk (.set xs) setPos) sp := by
  obtain ⟨_,_,_,run⟩ := here.continuation
  have read {e post} (child : BodyLayout.InsideValue b out
      (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) e post) :
      c.wantAtRec c.unit e.sp = none :=
    membershipDestinationAfter p here.selected atPos hit action body enter loop prev run child
      unit key lhs rhs
  exact observedMemberInputs here lhs rhs read

open BodyHistory in
open BodyHistory.Slots (home) in
/-- Apply the committed guard intervals to every reached operand
of a literal membership test after a checked action prefix. -/
theorem scheduledGuardReadyAfter {entry : St} {ss : List SStmt}
    {g : Graph} {model : String} {history : BodyHistory.History g model c.st}
    {rs : BodyLimits.RequestRoots c.st} {job : BodyHistory.Visit} {q : BodyHistory.Block}
    {i : Nat} {stmt : Span} {rest : List SStmt} {mid out : St} {raw : V}
    (here : BodyExpr.ExprReached rs (checkDepth-6+2) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out (n+2) Φ Γ c .bool)
    (scan : BodyLimits.Scanned (j+1) c (n+2)
      (.value (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)))
    (p : Phases history) (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result ss tail).run entry = .ok ((),z))
    (prev : Before (checkDepth-1) entry ss b
      (.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) stmt :: rest))
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready (n+2) Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) .bool :=
  LiteralMemberInputs.ready here scan
    (scheduledGuardInputs here p atPos hit unit key action body enter loop prev lhs rhs)

open BodyHistory in
open BodyHistory.Slots (home) in
/-- Discharge a reached first guard using its recorded action schedule.
The checked schedule supplies the generated fallback as well as
both operand trees' nested visits and coercion lookups. -/
theorem scheduledGuardReady {g : Graph} {model : String} {history : BodyHistory.History g model c.st}
    {rs : BodyLimits.RequestRoots c.st} {job : BodyHistory.Visit} {q : BodyHistory.Block}
    {i : Nat} {stmt : Span} {rest : List SStmt} {mid out : St} {raw : V}
    (here : BodyExpr.ExprReached rs (checkDepth-6+2) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out (n+2) Φ Γ c .bool)
    (scan : BodyLimits.Scanned (j+1) c (n+2)
      (.value (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)))
    (p : Phases history) (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (action : q.sig.action = true)
    (body : q.item.body = .mk
      (.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) stmt :: rest) tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result
      (.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) stmt :: rest) tail).run b = .ok ((),z))
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready (n+2) Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) .bool :=
  scheduledGuardReadyAfter here scan p atPos hit unit key action body enter loop .here lhs rhs

open BodyHistory in
/-- The checked prefix determines the active focus and the remaining
charge at a guard. The caller only frames its own expression. -/
theorem guardPlainAt {τ : Ty} {st mid out u : St} {rs : BodyLimits.RequestRoots st}
    {raw : V} {stmt : Span} {rest : List SStmt} {Δ : TyEnv} {parent : SExpr}
    (here : BodyExpr.ExprReached rs d b parent (some .bool) raw mid v out n Φ Γ c τ)
    (path : BodyStmt.StmtPath rs tail true (d+3) b (.require parent stmt :: rest) (n+1) Δ c)
    (child : BodyLayout.InsideValue b out parent e u)
    (keep : ∀ mode, let k := Slots.focus mode e.sp
      Active k b → Slots.Room e.sp (BodyLimits.Occurrence.visit (checkDepth-1) (.expr parent)) 1 →
        CommittedInterval (wantPolicy k.key) b out) :
    c.wantAtRec c.unit e.sp = none := by
  have state := here.finalState
  subst st
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨history⟩ := checkedHistory checked
  obtain ⟨p⟩ := phases history
  obtain ⟨depth,i,q,ss,pos,entry,visit,action,body,enter,prev⟩ :=
    path.actionOccurrence history here.selected rfl
  have eq : d = checkDepth-4 := by omega
  subst d
  obtain ⟨job,atPos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  obtain ⟨_,_,block,_⟩ := blockTables (history.completed job (List.mem_of_getElem? atPos)) hit action
  rw [body,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.stepBlockRun] at block
  obtain ⟨_,_,opened,loop,_⟩ := scopeRun block
  rw [enter] at opened
  cases opened
  obtain ⟨_,_,_,run⟩ := here.continuation
  obtain ⟨room,prior,_⟩ := guardWindow p here.selected atPos hit action body enter loop prev run child
  have unit := here.unit.symm.trans (prior.cur.trans (Slots.modeUnit _ _))
  have key := Option.some.inj (here.owner.symm.trans (prior.within.trans (Slots.modeKey _ _)))
  have interval := keep _ (activeOfState prior) room
  unfold Slots.focus at interval
  rw [Slots.modeUnit] at interval
  exact guardDestinationAfter p here.selected atPos hit action body enter loop prev run child
    unit key interval

open BodyHistory in
/-- Apply the selected action's frame to a return whose negative
probe is state preserving. No equality between the returned type
and Bool is required. -/
theorem returnPlainAt {τ : Ty} {st mid out u : St} {rs : BodyLimits.RequestRoots st}
    {raw : V} {Δ : TyEnv}
    (here : BodyExpr.ExprReached rs d b tail (some rs.state) raw mid v out n Φ Γ c τ)
    (path : BodyStmt.StmtPath rs tail true (d+3) b [] (n+1) Δ c)
    (form : BodyExpr.Ordinary tail)
    (miss : (Check.actionCallAt (d+2) tail).run b = .ok (none,b))
    (child : BodyLayout.InsideValue b out tail e u)
    (keep : ∀ mode, let k := Slots.focus mode e.sp
      Active k b → Slots.Room e.sp (BodyLimits.Occurrence.visit (checkDepth-1) (.expr tail)) 1 →
        CommittedInterval (wantPolicy k.key) b out) :
    c.wantAtRec c.unit e.sp = none := by
  have state := here.finalState
  subst st
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨history⟩ := checkedHistory checked
  obtain ⟨p⟩ := phases history
  obtain ⟨_,q,_,_,_,visit,action,result,body,enter,steps⟩ :=
    returnOccurrence history here.selected path
  obtain ⟨_,atPos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  obtain ⟨_,_,_,run⟩ := here.continuation
  have depth : d+2 = checkDepth-2 := by have := statementDepth path; omega
  rw [depth] at miss run
  rw [← result] at run
  exact returnDestinationAt p here.selected atPos hit action body enter steps form miss run child
    here.unit here.owner (keep _)

private theorem membershipInterval {st mid out : St} {rs : BodyLimits.RequestRoots st}
    {raw : V} {τ : Ty}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l r) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (lhs : LiteralTree (fun _ => True) l) (rhs : LiteralTree (fun _ => True) r) :
    CommittedInterval (wantPolicy k) b out := by
  obtain ⟨_,_,_,run⟩ := here.continuation
  refine .checked run ?_
  intro s x t call
  obtain ⟨_,_,_,eq,trace⟩ := BodyExpr.traceExpr call
  cases Nat.succ.inj (Nat.succ.inj eq)
  exact membershipTables trace (.inl lhs) rhs

open BodyHistory in
/-- A reached guard supplies its own visit index, caller identity,
entry, checked prefix and complete action loop. The proof works for
direct and generated actions and any preceding statement moves. -/
private theorem pathGuardInputs {τ : Ty} {st mid out : St} {rs : BodyLimits.RequestRoots st} {raw : V}
    {stmt : Span} {rest : List SStmt} {Δ : TyEnv}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (path : BodyStmt.StmtPath rs tail true (d+5) b
      (.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) stmt :: rest) (n+1) Δ c)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    LiteralMemberInputs d j (n-2) Φ Γ c b mid l (.mk (.set xs) setPos) sp := by
  refine observedMemberInputs here lhs rhs ?_
  intro e post child
  apply guardPlainAt here path child
  intro mode k _ _
  exact membershipInterval here lhs rhs

/-- Combine the recovered guard obligations with the value scan. -/
theorem pathGuardReady {st mid out : St} {rs : BodyLimits.RequestRoots st} {raw : V}
    {stmt : Span} {rest : List SStmt} {Δ : TyEnv}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out (n+2) Φ Γ c .bool)
    (path : BodyStmt.StmtPath rs tail true (d+5) b
      (.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) stmt :: rest) (n+3) Δ c)
    (scan : BodyLimits.Scanned (j+1) c (n+2)
      (.value (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)))
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready (n+2) Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) .bool :=
  LiteralMemberInputs.ready here scan (pathGuardInputs here path lhs rhs)

/-- At a reached statement the scanner ran under the cleared caller.
Use the successful guard check there to discharge the remaining scan
in the expression's translation context. -/
theorem reachedGuardReady {st mid out : St} {rs : BodyLimits.RequestRoots st} {raw : V} {τ : Ty}
    {stmt : Span} {rest : List SStmt} {Δ : TyEnv}
    (here : BodyExpr.ExprReached rs d b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (path : BodyStmt.StmtPath rs tail true (d+3) b
      (.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) stmt :: rest) (n+1) Δ c)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready n Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) τ := by
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  rw [← here.finalState] at checked
  have guard := (path.scanned here.selected here.scan).guard
  have scan := membershipGuardScan checked lhs rhs guard
  have room := membershipRoom scan
  have depth := path.guardDepth
  obtain ⟨_,_,_,run⟩ := here.continuation
  have layout := here.layout
  rw [BodyStmt.guardBoolean run] at layout
  have result : τ = .bool := (Option.some.inj (show some Ty.bool = some τ from layout)).symm
  subst τ
  obtain ⟨i,rfl⟩ : ∃ i, d = i+2 := ⟨d-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  exact pathGuardReady here path scan lhs rhs

/-- The membership scan, operand obligations and absence of a parent
coercion follow from this expression occurrence at action depth. -/
theorem literalGuardInputs {st mid out : St} {rs : BodyLimits.RequestRoots st} {raw : V}
    {i : Nat} {τ : Ty} (state : rs.state ≠ .bool)
    (here : BodyExpr.ExprReached rs (i+1) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out (n+1) Φ Γ c τ)
    (depth : i+3 = checkDepth-2)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    c.wantAtRec c.unit sp = none ∧
      ∃ j, BodyLimits.Scanned (j+1) c (n+1) (.value (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)) ∧
        ∀ d, i = d+1 → ProbeRun d b l (.mk (.set xs) setPos) mid →
          ProbeChildren d j (n-1) Φ Γ c b mid l (.mk (.set xs) setPos)
            False (NeedsTranslation c) := by
  obtain ⟨_,_,_,_,path⟩ := guardPath state here.path depth rfl
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  rw [← here.finalState] at checked
  have scan := membershipGuardScan checked lhs rhs (path.scanned here.selected here.scan).guard
  have idx : i = checkDepth-6+1 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj depth))
  subst i
  have inputs := pathGuardInputs (j := 999) here path lhs rhs
  refine ⟨inputs.1,999,scan,?_⟩
  intro d eq
  cases Nat.succ.inj eq
  exact inputs.2

/-- The value scan of a predicate tail already has the expression's
fuel. Unlike a guard, it spends no expected-type step at the root. -/
theorem predicateMembershipScan {st mid out : St} {rs : BodyLimits.RequestRoots st}
    {raw : V} {τ : Ty}
    (here : BodyExpr.ExprReached rs d b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (depth : d+2 = checkDepth-1)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyLimits.Scanned 1000 c n (.value (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)) := by
  obtain ⟨_,path⟩ := predicatePath here.path depth rfl
  have scan := (path.scanned here.selected here.scan).tail
  obtain ⟨g,m,checked⟩ := here.path.checkedModel
  unfold BodyLimits.Scanned
  refine LiteralScan.member (g := g) (m := m) ?_ lhs rhs 1000 n ?_
  · rw [← here.finalState] at checked
    exact checked
  · exact scan

open BodyHistory in
/-- The caller proves a single local interval at the active focus.
A descendant of the tail supplies the charge for both final reads. -/
theorem predicatePlainAt {st mid out u : St} {rs : BodyLimits.RequestRoots st}
    {raw : V} {τ : Ty}
    (here : BodyExpr.ExprReached rs d b tail (some .bool) raw mid v out n Φ Γ c τ)
    (depth : d+2 = checkDepth-1)
    (child : BodyLayout.InsideValue b out tail e u)
    (keep : ∀ mode, let k := Slots.focus mode e.sp
      Active k b → Slots.Room e.sp (BodyLimits.Occurrence.visit (checkDepth-1) (.expr tail)) 1 →
        CommittedInterval (wantPolicy k.key) b out) :
    c.wantAtRec c.unit e.sp = none := by
  have state := here.finalState
  subst st
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨history⟩ := checkedHistory checked
  obtain ⟨p⟩ := phases history
  obtain ⟨_,path⟩ := predicatePath here.path depth rfl
  obtain ⟨i,q,ss,pos,entry,visit,action,result,body,enter,prev⟩ :=
    predicateOccurrence history here.selected path
  obtain ⟨job,atPos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  obtain ⟨_,_,_,run⟩ := here.continuation
  have atTail := run
  rw [depth] at atTail
  exact predicateDestinationAt p here.selected atPos hit action result body enter prev atTail child
    here.unit here.owner (keep _)

open BodyHistory in
/-- A reached literal membership tail pays for itself or a nested
operand without requiring the caller to reconstruct the schedule. -/
theorem predicateMemberPlain {st mid out u : St} {rs : BodyLimits.RequestRoots st}
    {raw : V} {τ : Ty}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l r) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (depth : d+4 = checkDepth-1)
    (lhs : LiteralTree (fun _ => True) l) (rhs : LiteralTree (fun _ => True) r)
    (child : BodyLayout.InsideValue b out (.mk (.binary .in_ l r) sp) e u) :
    c.wantAtRec c.unit e.sp = none := by
  apply predicatePlainAt here depth child
  intro mode k _ _
  exact membershipInterval here lhs rhs

/-- At predicate depth the residual scan and the actual probe order
discharge both the parent lookup and the literal operand obligations.
The predicate needs no hypothesis on the model state type. -/
theorem literalPredicateInputs {st mid out : St} {rs : BodyLimits.RequestRoots st} {raw : V}
    {i : Nat} {τ : Ty}
    (here : BodyExpr.ExprReached rs (i+1) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out (n+1) Φ Γ c τ)
    (depth : i+3 = checkDepth-1)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    c.wantAtRec c.unit sp = none ∧
      ∃ j, BodyLimits.Scanned (j+1) c (n+1) (.value (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)) ∧
        ∀ d, i = d+1 → ProbeRun d b l (.mk (.set xs) setPos) mid →
          ProbeChildren d j (n-1) Φ Γ c b mid l (.mk (.set xs) setPos)
            False (NeedsTranslation c) := by
  have scan := predicateMembershipScan here depth lhs rhs
  have idx : i = checkDepth-5+1 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj depth))
  subst i
  have inputs := observedMemberInputs (j := 999) here lhs rhs
    (fun child => predicateMemberPlain here rfl lhs rhs child)
  refine ⟨inputs.1,999,scan,?_⟩
  intro d eq
  cases Nat.succ.inj eq
  exact inputs.2

/-- Predicate membership consumes the reached suffix's fuel. Its
successful scan excludes all insufficient budgets. -/
theorem reachedPredicateReady {st mid out : St} {rs : BodyLimits.RequestRoots st}
    {raw : V} {τ : Ty}
    (here : BodyExpr.ExprReached rs d b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (depth : d+2 = checkDepth-1)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready n Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) τ := by
  have room := membershipRoom (predicateMembershipScan here depth lhs rhs)
  obtain ⟨i,rfl⟩ : ∃ i, d = i+1 := ⟨checkDepth-4,Nat.succ.inj (Nat.succ.inj depth)⟩
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  obtain ⟨plain,j,scan,operands⟩ := literalPredicateInputs here depth lhs rhs
  apply scannedMembership here plain scan
  intro d eq run
  subst i
  exact probeChildrenAtVisit here (operands d rfl run)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
