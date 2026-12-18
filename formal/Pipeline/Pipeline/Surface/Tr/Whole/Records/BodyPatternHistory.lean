import Pipeline.Surface.Tr.Whole.Records.BodyNameMethod
import Pipeline.Surface.Tr.Whole.Records.BodyQuantLookup
import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinderPath

/-! F0019, #440. Locate the pattern write immediately after the checked
domain. In particular, the suffix may revisit that source occurrence.
Its writes must preserve presence even if they trigger a conflict. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (Collect add)
open Operand Arguments
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z : St} {e x : Expr} {sp s loc : Span} {kind : ExprKind}
  {args : List Arg} {name : Option Ident} {f : Ident} {p : _root_.Surface.Path}
  {ts : List TypeExpr} {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}


namespace BinderPath
open BodyQuant (bindersFrom bindersCons bindersAppend bindersRun)
open BodyLimits.Occurrence (Node)
open BinderVisit (Visits inputs)
variable {pat : Pattern} {dom : Domain} {seq : Bool} {bs : List Binder}
  {acc out : BodyQuant.History} {start : St} {xs : List Node}

def domainAt (d : Nat) (seq : Bool) : Domain → Check.M Check.Ty
  | .in_ e => Check.valueDomainAt d e none seq
  | .type ty => Check.domainWantAt d (.type ty) none

private theorem singleNote
    (run : (bindersFrom d seq acc [.mk pat dom loc]).run b = .ok (out,z)) :
    ∃ t a m, (domainAt d seq dom).run b = .ok (t,a) ∧
      (Check.notePat pat.sp t).run a = .ok ((),m) ∧ Pass.Progress true m z := by
  cases dom <;> simp only [bindersFrom,List.forIn_cons,List.forIn_nil,bind_assoc] at run
  all_goals
    obtain ⟨t,a,domain,post⟩ := bindRun run
    obtain ⟨⟨⟩,m,note,finish⟩ := bindRun post
    have _eff := Pass.step d
    exact ⟨t,a,m,domain,note,Pass.Safe.progress (by checker_effect) finish⟩

private theorem remaining
    (run : (bindersFrom d seq acc bs).run b = .ok (out,z)) : Pass.Progress true b z := by
  have _eff := Pass.step d
  exact Pass.Safe.progress (by unfold bindersFrom; checker_effect) run

/-- The scanner may also visit ordinary constants, which have no
callable owner. Only a specialized write requires that identity. Presence alone
does not require the ordinary slot to be unshadowed. -/
structure Recording (c : ScanCx) (b : St) (exactRead : Bool := true) : Prop where
  active : b.record = true
  home : b.cur = c.unit
  owner : (b.inMono || b.synthetic) = true → b.within = some c.key
  patterns : exactRead = true → PatternFree c b

variable {exactRead : Bool}

theorem Recording.move (known : Recording c b exactRead) (progress : Pass.Progress true b a)
    (same : PathVisit.owner a = PathVisit.owner b) : Recording c a exactRead := by
  obtain ⟨within,mode⟩ := Prod.mk.inj same
  exact ⟨progress.record.trans known.active,progress.cur.trans known.home,
    (fun on => within.trans (known.owner (mode.symm.trans on))),
    fun yes off => (known.patterns yes (mode.symm.trans off)).imp within.trans
      (fun h => ⟨within.trans h.1,h.2⟩)⟩

/-- The same loop runs inside tuple maps and action choices. The
continuation need only preserve the committed checker interval. -/
structure Loop (c : ScanCx) (d : Nat) (seq : Bool) (bs : List Binder) (start : St) (exactRead : Bool := true) : Prop where
  valid : Index.State (Index.extent start) start
  known : Recording c start exactRead
  run : ∃ out last, (Check.bindersAt (d+1) bs seq).run start = .ok (out,last) ∧
    Pass.During last c.st

theorem Path.loop (path : Path d seq bs b z x start xs)
    (known : Recording c b exactRead) (later : Pass.During z c.st) : Loop c d seq bs start exactRead := by
  obtain ⟨_,_,checked,tail⟩ := path.checked
  exact ⟨path.valid,known.move (Pass.Safe.enter.progress path.enter) (by cases path.enter; rfl),
    _,_,checked,tail.progress.during.trans later⟩

theorem Loop.write {prior rest : List Binder}
    (loop : Loop c d seq bs start exactRead)
    (split : bs = prior ++ .mk pat dom loc :: rest) :
    ∃ acc r t a m, (bindersFrom d seq ([],[]) prior).run start = .ok (acc,r) ∧
      (domainAt d seq dom).run r = .ok (t,a) ∧
      (Check.notePat pat.sp t).run a = .ok ((),m) ∧ Pass.During m c.st := by
  subst bs
  obtain ⟨_,_,checked,tail⟩ := loop.run
  rw [bindersRun] at checked
  obtain ⟨_,_,pre,more⟩ := bindersAppend checked
  obtain ⟨_,_,head,last⟩ := bindersCons more
  obtain ⟨_,_,_,domain,note,finish⟩ := singleNote head
  exact ⟨_,_,_,_,_,pre,domain,note,(finish.trans (remaining last)).during.trans tail⟩

private theorem beforeNote {prior : List Binder} {r m : St} {t : Check.Ty}
    (loop : Loop c d seq bs start exactRead)
    (pre : (bindersFrom d seq ([],[]) prior).run start = .ok (acc,r))
    (domain : (domainAt d seq dom).run r = .ok (t,a))
    (note : (Check.notePat pat.sp t).run a = .ok ((),m)) :
    Pass.Progress true start m ∧ PathVisit.owner m = PathVisit.owner start := by
  have init : (Check.bindersAt (d+1) prior seq).run start = .ok (acc,r) := by
    rwa [bindersRun]
  have ready := ((Index.step _).bindersAt _ _ (Index.Extent.refl _) loop.valid init).2.1
  have step : BinderVisit.Step r (.binder (.mk pat dom pat.sp)) a := by
    cases dom with
    | in_ => exact BinderVisit.valueDomain ready Index.Good.none domain
    | type => exact BinderVisit.domainWant ready Index.Good.none domain
  have visits : Visits start (inputs prior ++ [.binder (.mk pat dom pat.sp)]) a :=
    (BinderVisit.binders loop.valid init).append (.cons step .nil)
  have last := quiet (Pass.Safe.notePat _ _) (fun {_ _} => Safe.notePatOther _ _) note
  exact ⟨visits.progress.trans last.frame.progress,PathVisit.inactiveOwner fun {_} off h =>
    last.frame.safe (visits.safe (m := 0) (fun _ _ on => (off on).elim) h)⟩

theorem Loop.recorded {prior rest : List Binder}
    (loop : Loop c d seq bs start exactRead)
    (split : bs = prior ++ .mk pat dom loc :: rest) :
    ∃ acc r t a m, (bindersFrom d seq ([],[]) prior).run start = .ok (acc,r) ∧
      (domainAt d seq dom).run r = .ok (t,a) ∧
      (Check.notePat pat.sp t).run a = .ok ((),m) ∧ Recording c m exactRead ∧ Pass.During m c.st := by
  obtain ⟨_,_,_,_,_,pre,domRun,note,finish⟩ := loop.write split
  obtain ⟨progress,same⟩ := beforeNote loop pre domRun note
  exact ⟨_,_,_,_,_,pre,domRun,note,loop.known.move progress same,finish⟩

def Noted (c : ScanCx) (sp : Span) (exactRead : Bool := true) : Prop :=
  ∃ t a m, (Check.notePat sp t).run a = .ok ((),m) ∧ Recording c m exactRead ∧ Pass.During m c.st

theorem Noted.present (marked : Noted c sp exactRead) : ∃ t, c.patTyRec c.unit sp = some t := by
  obtain ⟨_,_,_,note,atSite,post⟩ := marked
  exact BodyQuant.patternPresent (c := c.toCx) note atSite.active atSite.home atSite.owner post.patterns

def Recorded (c : ScanCx) (bs : List Binder) (exactRead : Bool := true) :=
  ∀ ⦃p dom pos⦄, Binder.mk p dom pos ∈ bs → Noted c p.sp exactRead

theorem Loop.sites (loop : Loop c d seq bs start exactRead) : Recorded c bs exactRead := by
  intro pat dom loc hit
  obtain ⟨_,_,split⟩ := List.append_of_mem hit
  obtain ⟨_,_,_,_,_,_,_,note,atSite,post⟩ := loop.recorded split
  exact ⟨_,_,_,note,atSite,post⟩

theorem Path.valueWrite {prior rest : List Binder}
    (path : Path d seq bs b z x start xs)
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (known : Recording c b) (later : Pass.During z c.st) :
    ∃ r t a m, (Check.valueDomainAt d e none seq).run r = .ok (t,a) ∧
      PartSlice b z x r a (.expr e) ∧ (Check.notePat pat.sp t).run a = .ok ((),m) ∧
      Recording c m ∧ Pass.During m c.st := by
  obtain ⟨_,_,_,_,_,pre,hit,note,active,post⟩ := (path.loop known later).recorded split
  exact ⟨_,_,_,_,hit,path.along split pre hit,note,active,post⟩

theorem choice {body : AnyBody} (trace : Choices.Trace c bs body s) :
    ∃ d start, Loop c d false bs start ∧ start.within = some c.key := by
  obtain ⟨d,_,_,_,_,_,domains,visit,scope,_,reg⟩ := trace
  cases d with
  | zero => rw [Check.bindersAt] at domains; contradiction
  | succ d =>
    exact ⟨d,_,⟨reg.valid,⟨scope.active,reg.home,(fun _ => scope.within),
      fun _ off => .inr ⟨scope.within,(scope.tables off).patterns⟩⟩,
      _,_,domains,visit.segment.progress.during.trans reg.tables⟩,scope.within⟩

variable {m : St} {t : Check.Ty} {prior rest : List Binder}

/-- A fresh translation scope may shadow a local or rename the
generated function. As for induct-quant's literalSource, only the
checker state, source unit and recording key determine this read. -/
theorem Recording.history {cx : Cx} (known : Recording c m)
    (later : Pass.During m c.st) (within : m.within = some c.key)
    (source : (cx.st,cx.unit,cx.key) = (c.st,c.unit,c.key)) :
    BodyQuant.PatternHistory m cx sp := by
  obtain ⟨state,unit,key⟩ := Prod.mk.inj source |>.imp_right Prod.mk.inj
  refine ⟨state.symm ▸ later.patterns,?_⟩
  intro off
  rcases known.patterns rfl off with outside | clear
  · exact nomatch (within.symm.trans outside)
  rw [state,unit,key]
  exact clear.2 _

theorem Recording.origin (known : Recording c m) :
    m.within = none ∨ m.within = some c.key := by
  cases flag : (m.inMono || m.synthetic) with
  | false => exact (known.patterns rfl flag).imp_right And.left
  | true => exact .inr (known.owner flag)

/-- Reuse the quantified binder check after introducing a local, even
if the translator has renamed its enclosing function. -/
theorem Recording.checked {cx : Cx} {visit : BodyLimits.ValueVisit} {n : Nat}
    (known : Recording c m) (later : Pass.During m c.st) (within : m.within = some c.key)
    (source : (cx.st,cx.unit,cx.key) = (c.st,c.unit,c.key))
    (note : (Check.notePat pat.sp t).run a = .ok ((),m))
    (scan : BodyQuant.BinderScan c visit n (.mk pat dom loc)) :
    cx.patTyRec cx.unit pat.sp = some t ∧
      (∃ τ, Front.lay cx.st Front.layDepth t = some τ) ∧
      (BodyLimits.simple pat = none → BodyLimits.pattern c true (n-1) t pat = .ok ()) := by
  obtain ⟨state,unit,key⟩ := Prod.mk.inj source |>.imp_right Prod.mk.inj
  exact scan.checked state unit key note known.active (known.home.trans unit.symm)
    (within.trans (congrArg some key.symm)) (known.history later within source)

/-- The checked prefix chooses the write, even when a later binder
has an identical domain. -/
theorem Loop.afterDomain (loop : Loop c d seq bs start)
    (split : bs = prior ++ .mk pat dom loc :: rest)
    (pre : (bindersFrom d seq ([],[]) prior).run start = .ok (acc,b))
    (domain : (domainAt d seq dom).run b = .ok (t,a)) :
    ∃ m, (Check.notePat pat.sp t).run a = .ok ((),m) ∧ Recording c m ∧
      m.within = start.within ∧ Pass.During m c.st := by
  obtain ⟨_,_,_,_,_,first,hit,written,known,later⟩ := loop.recorded split
  rw [pre] at first
  cases first
  rw [domain] at hit
  cases hit
  exact ⟨_,written,known,(Prod.mk.inj (beforeNote loop pre domain written).2).1,later⟩

theorem Loop.read (loop : Loop c d seq bs start)
    (within : start.within = some c.key)
    (split : bs = prior ++ .mk pat dom loc :: rest)
    (pre : (bindersFrom d seq ([],[]) prior).run start = .ok (acc,b))
    (domain : (domainAt d seq dom).run b = .ok (t,a))
    (clean : BodyLimits.typeSite c pat.sp .pattern = .ok ()) :
    c.patTyRec c.unit pat.sp = some t := by
  obtain ⟨_,note,known,same,later⟩ := loop.afterDomain split pre domain
  have owner := same.trans within
  have hist := known.history (cx := c.toCx) (sp := pat.sp) later owner rfl
  exact BodyQuant.patternLookup note known.active known.home owner hist.trail hist.ordinary clean

end BinderPath

open BinderPath (Recording)
variable {bs : List Binder} {seq : Bool} {filter : Option Expr}
  {q : Quant} {body : _root_.Surface.Block}

/-- Only the outer slot is needed to recover the binder's recording
mode. A repeated receiver need not supply a frame for every child. -/
def BinderPath.Entry (c : ScanCx) (x : Expr) (exactRead : Bool := true) : Prop :=
    ∃ d b v w z, (Check.exprBodyAt (d+1) x w).run b = .ok (v,z) ∧
      Index.State (Index.extent b) b ∧ Index.Good (Index.extent b) w ∧
      Recording c b exactRead ∧ Pass.During z c.st

theorem BinderPath.entryOfSaved (run : ValueRun d b x w z)
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (home : b.cur = c.unit) (later : Pass.During z c.st) (saved : Saved c z x.sp) :
    BinderPath.Entry c x := by
  obtain ⟨pass,eq⟩ := run.progressOwner
  obtain ⟨within,flags⟩ := Prod.mk.inj eq
  obtain ⟨_,_,_,_,hit,rest⟩ := StatementSlot.checkedBody run
  exact ⟨_,_,_,_,_,hit,valid,good,⟨pass.record.symm.trans saved.active,home,
    (fun on => within.symm.trans (saved.stable.1 (flags.trans on)).1),
    fun _ off => (saved.patterns (flags.trans off)).imp within.symm.trans
      (fun h => ⟨within.symm.trans h.1,h.2⟩)⟩,rest.trans later⟩

theorem Framed.patternEntry (seen : Framed c x) :
    ∃ d b v w z, (Check.exprBodyAt (d+1) x w).run b = .ok (v,z) ∧
      Index.State (Index.extent b) b ∧ Index.Good (Index.extent b) w ∧
      Recording c b ∧ Pass.During z c.st := by
  obtain ⟨_,_,_,_,run,valid,good,home,later,keep,_⟩ := seen.visit
  have site := run.choose_spec.elim (fun h => InsideValue.here h) (fun h => InsideValue.intrinsic h)
  exact BinderPath.entryOfSaved run valid good home later (keep site)

theorem BinderPath.entryOfRoot (root : RootRecording c x) : BinderPath.Entry c x := by
  obtain ⟨_,_,_,_,run,valid,good,home,later,saved⟩ := root.visit
  exact entryOfSaved run valid good home later saved

/-- The expression-to-binder edge spends one step entering the body,
and another entering bindersAt. Zero depth cannot supply a path. -/
theorem BinderPath.collectionRun {start : St}
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (enter : Check.enter.run b = .ok ((),start))
    (hit : (Check.exprBodyAt (d+1) (.mk (BinderVisit.collect seq x bs filter) s) w).run b = .ok (v,z)) :
    ∃ depth, BinderPath.Path depth seq bs b z (.mk (BinderVisit.collect seq x bs filter) s)
      start (BinderVisit.result filter x) := by
  cases d with
  | zero =>
    cases seq <;> rw [Check.exprBodyAt.eq_def] at hit <;>
      dsimp only [BinderVisit.collect,Expr.k,Bool.false_eq_true,↓reduceIte] at hit
    all_goals
      obtain ⟨_,_,_,inner,_⟩ := scopeRun hit
      obtain ⟨_,_,bad,_⟩ := bindRun inner
      rw [Check.bindersAt] at bad
      contradiction
  | succ d => exact ⟨d,BinderPath.collection valid good enter hit⟩

variable {exactRead : Bool}

theorem BinderPath.Entry.comprehensionPath
    (seen : BinderPath.Entry c (.mk (BinderVisit.collect seq x bs filter) s) exactRead) :
    ∃ d b z start, BinderPath.Path d seq bs b z (.mk (BinderVisit.collect seq x bs filter) s)
      start (BinderVisit.result filter x) ∧ Recording c b exactRead ∧ Pass.During z c.st := by
  obtain ⟨d,b,_,_,_,hit,valid,good,known,later⟩ := seen
  obtain ⟨_,path⟩ := BinderPath.collectionRun valid good (b := b) rfl hit
  exact ⟨_,_,_,_,path,known,later⟩

theorem Framed.comprehensionPath (seen : Framed c (.mk (BinderVisit.collect seq x bs filter) s)) :
    ∃ d b z start, BinderPath.Path d seq bs b z (.mk (BinderVisit.collect seq x bs filter) s)
      start (BinderVisit.result filter x) ∧ Recording c b ∧ Pass.During z c.st :=
  BinderPath.Entry.comprehensionPath seen.patternEntry

theorem BinderPath.Entry.quantifierPath (seen : BinderPath.Entry c (.mk (.quant q bs body) s) exactRead) :
    ∃ d b z start, BinderPath.Path d (BinderPath.sequence q) bs b z (.mk (.quant q bs body) s)
      start [.block body] ∧ Recording c b exactRead ∧ Pass.During z c.st := by
  obtain ⟨d,b,_,_,_,hit,valid,_,known,later⟩ := seen
  cases d with
  | zero =>
    cases q <;> rw [Check.exprBodyAt.eq_def] at hit <;> dsimp only [Expr.k] at hit
    all_goals
      obtain ⟨_,_,_,inner,_⟩ := scopeRun hit
      obtain ⟨_,_,bad,_⟩ := bindRun inner
      rw [Check.bindersAt] at bad
      contradiction
  | succ d => exact ⟨_,_,_,_,BinderPath.quantified valid (b := b) rfl hit,known,later⟩

theorem Framed.quantifierPath (seen : Framed c (.mk (.quant q bs body) s)) :
    ∃ d b z start, BinderPath.Path d (BinderPath.sequence q) bs b z (.mk (.quant q bs body) s)
      start [.block body] ∧ Recording c b ∧ Pass.During z c.st :=
  BinderPath.Entry.quantifierPath seen.patternEntry

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
