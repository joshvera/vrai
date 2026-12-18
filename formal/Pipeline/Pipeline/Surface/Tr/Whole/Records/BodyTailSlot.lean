import Pipeline.Surface.Tr.Whole.Records.BodyGuardRecorded

/-! F0019, #440. Lift a recording inside the return expression past
the statement prefix and scope exit, then across committed calls. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyStmt (Suffixes binding)
open BodyLimits (ScanCx RequestRoots roots)

namespace TailSlot
variable {d n : Nat} {b a u z : St} {x tail : Expr} {ss : List SStmt}
  {r : Check.Ty} {act : Bool} {out : Option V} {mode : Mode}

inductive Prefix (d : Nat) (act : Bool) (a : St) : St → List SStmt → Prop where
  | here : Prefix d act a a []
  | next {b : St} {ss : List SStmt} (head : (if act then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),t))
      (more : Prefix d act a t ss) : Prefix d act a b (stmt :: ss)

theorem prefixOf (run : Suffixes d r tail z act out b ss) :
    ∃ a, Prefix d act a b ss ∧ Suffixes d r tail z act out a [] := by
  induction run with
  | value run => exact ⟨_,.here,.value run⟩
  | action run => exact ⟨_,.here,.action run⟩
  | cons head _ _ ih =>
    obtain ⟨_,prev,last⟩ := ih
    exact ⟨_,.next head prev,last⟩

local notation "walk" => BodyLimits.Occurrence.visit

structure Inside (d : Nat) (r : Check.Ty) (act : Bool) (a : St) (tail x : Expr) (u : St) : Prop where
  cost : ∀ n, Cost x.sp (walk n (.expr tail)) 1
  protect : ∀ {mode n z out}, let k := focus mode x.sp
    State k a → a.record = true → Room x.sp (walk n (.expr tail)) 1 →
    Suffixes d r tail z act out a [] → State (save k u) z ∧ Recorded k x u

theorem Inside.costSuffix (site : Inside d r act a tail x u) :
    Cost x.sp (suffixSites n ss tail) 1 :=
  Cost.seq (growsList fun _ => growsStmt) (site.cost n)

theorem Prefix.keep (pre : Prefix d act a b ss) (site : Inside d r act a tail x u)
    (h : State (focus mode x.sp) b) (active : b.record = true)
    (room : Room x.sp (suffixSites n ss tail) 1) (trace : Suffixes d r tail z act out b ss) :
    State (save (focus mode x.sp) u) z ∧ Recorded (focus mode x.sp) x u := by
  induction pre with
  | here =>
    rw [suffixNil] at room
    exact site.protect h active room trace
  | next head _ ih =>
    rw [suffixCons] at room
    obtain ⟨front,rest⟩ := room.split growsStmt site.costSuffix
    obtain ⟨prior,flag⟩ := afterHead (child.stmt (k := focus mode x.sp) (d := n) fun _ => front.none growsStmt) h head
    cases trace with
    | cons run _ more =>
      rw [head] at run
      cases run
      exact ih prior (flag.trans active) rest more

theorem Prefix.indices (pre : Prefix d act a b ss)
    (ok : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) r) :
    Index.State (Index.extent a) a ∧ Index.Good (Index.extent a) r ∧ a.cur = b.cur := by
  induction pre with
  | here => exact ⟨ok,good,rfl⟩
  | @next stmt t b _ head _ ih =>
    have _ih := Index.step d
    have safe : Index.Safe (Index.extent b)
        (if act then Check.stepStmtAt d stmt else binding d stmt) := by
      cases act
      · cases stmt <;> simp only [Bool.false_eq_true,↓reduceIte,binding] <;> checker_index
      exact _ih.stepStmtAt _
    obtain ⟨le,mid,_⟩ := safe (Index.Extent.refl _) ok head
    obtain ⟨last,valid,eq⟩ := ih mid (Index.Bound.more le good)
    exact ⟨last,valid,eq.trans (BodyStmt.headEffect head).cur⟩

end TailSlot

open BodyHistory.Pass (NameSite ResFrame)
open _root_.Surface.Check (Res)

/-- Ordinary hits in the post-state are the only addresses for which
the caller's specialized table can shadow this checker's resolution. -/
def NoOverlap (c : ScanCx) (u : St) :=
  ∀ p, u.resAt.get? p ≠ none → c.st.monoRes.get? (c.key,p) = none

theorem NoOverlap.atWrite {c : ScanCx} {a u : St} {r : Res} {p : NameSite}
    (free : NoOverlap c u) (w : ResFrame.Wrote a u none p r) :
    c.st.monoRes.get? (c.key,p) = none := by
  refine free p fun miss => ?_
  exact nomatch miss.symm.trans (w.2 (.inr miss))

theorem NoOverlap.earlier {c a b}
    (free : NoOverlap c b) (frame : ResFrame a b) : NoOverlap c a := by
  intro p present
  apply free p
  intro miss
  cases read : a.resAt.get? p with
  | none => contradiction
  | some r => exact nomatch miss.symm.trans ((frame none p (.inr miss)).2 r read)

theorem atRecordedSite {c : ScanCx} {a u z : St} {sp : Span} {r : Res}
    (free : (z.inMono || z.synthetic) = false → NoOverlap c z)
    (note : (Check.noteRes sp r).run a = .ok ((),u))
    (active : a.record = true)
    (post : ResFrame u z)
    (mode : (z.inMono || z.synthetic) = (a.inMono || a.synthetic))
    (unit : a.cur = c.unit)
    (off : (a.inMono || a.synthetic) = false) :
    c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) = none := by
  rw [← unit]
  exact ((free (mode.trans off)).earlier post).atWrite (ResFrame.ordinary note active off)

/-- Ordinary callable visits exclude all specialized patterns at
their key. An assignment can instead run outside a callable. -/
def PatternFree (c : ScanCx) (u : St) : Prop :=
  (u.inMono || u.synthetic) = false → u.within = none ∨
    u.within = some c.key ∧ ∀ p, c.st.monoPat.get? (c.key,p) = none

/-- The no-shadow requirement is local to ordinary records present
after this visit, including name spans other than the expression span. -/
structure Saved (c : ScanCx) (u : St) (sp : Span) : Prop where
  active : u.record = true
  stable : BodyStmt.TypeWrite.Survives c.toCx u sp
  noShadow : (u.inMono || u.synthetic) = false → NoOverlap c u
  patterns : PatternFree c u

theorem Saved.ofCommitted {c : ScanCx} {q : BodyHistory.Block} {x : Expr} {u : St}
    (keep : Committed q x u c.st)
    (empty : (u.inMono || u.synthetic) = false → Vacant (some (q.key,none)) c.st)
    (key : q.key = c.key) (unit : q.start.cur = c.unit) : Saved c u x.sp := by
  refine ⟨keep.typed.active,keep.survives rfl (keep.unit.trans unit).symm key.symm,?_,?_⟩
  · intro off p _
    rw [← key]
    exact keep.noShadow off p
  intro off
  right
  rw [← key]
  exact ⟨keep.owner,(empty off).patterns⟩

/-- The entry owner is needed even when the enclosing action
does not write an expression type at its own span. -/
def EnteredAt (g : Graph) (m : String) (c : ScanCx) (b : St) : Prop :=
  ∃ w : History g m c.st, ∃ j q, At w j q ∧ q.key = c.key ∧
    Check.enter.run q.start = .ok ((),b)

/-- The committed interval covers both the statement list and the return.
A slot protected through that interval survives every later visit. -/
theorem RecordedSuffix.interval {g m} {c : ScanCx} {f : FnItem}
    {rs : RequestRoots c.st} {act ss tail sp}
    (evidence : RecordedSuffix g m c f act ss tail)
    (selected : roots c.st = .ok rs) (body : f.body = .mk ss tail sp) :
    ∃ b r z out, Suffixes (checkDepth-1) r tail z act out b ss ∧
      Index.State (Index.extent b) b ∧ Index.Good (Index.extent b) r ∧ b.cur = c.unit ∧
      Pass.During z c.st ∧ BodyStmt.Guard.Registry c.st ∧
      (c.unit < c.st.units.size ∧ c.st.opaqueTys = []) ∧
      EnteredAt g m c b ∧
      ∀ {x : Expr} {u : St}, Cost x.sp (suffixSites (checkDepth-1) ss tail) 1 →
        (∀ mode, let k := focus mode x.sp
          State k b → b.record = true → Room x.sp (suffixSites (checkDepth-1) ss tail) 1 →
          ∀ {a v}, Suffixes (checkDepth-1) r tail a act v b ss →
            State (save k u) a ∧ Recorded k x u) → Saved c u x.sp := by
  obtain ⟨w,j,q,b,_,_,_,visit,key,item,unit,action,ordinary,enter,_,_⟩ := evidence
  subst act
  have eq := (congrArg (·.body) item).trans body
  obtain ⟨row,hit,pos⟩ := Option.bind_eq_some_iff.mp visit.position
  have mem := List.mem_of_getElem? hit
  obtain ⟨ph⟩ := phases w
  have after := ((Pass.intervals ph).cut _ mem).2
  obtain ⟨_,_,block,finish⟩ := callableInterval (w.completed _ mem) pos
  obtain ⟨endState,_,loop,leave⟩ :=
    ordinarySuffixRun (BodyStmt.plainAt visit) ordinary eq enter block
  have tables : Pass.During endState c.st := by
    apply Pass.During.trans _ (finish.trans after)
    cases leave
    exact ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩
  obtain ⟨start,result⟩ := Index.signatureAt visit
  obtain ⟨le,entry,_⟩ := Index.Safe.enter (Index.Extent.refl _) start enter
  have loc : b.cur = c.unit := by cases enter; exact unit
  refine ⟨b,_,_,_,loop,entry,Index.Bound.more le result,loc,tables,
    BodyStmt.Guard.registered w selected,⟨unit ▸ Pass.unitAt visit,Pass.noOpaque w⟩,
    ⟨w,j,q,visit,key,enter⟩,?_⟩
  intro x u budget protect
  obtain ⟨cost,localRun⟩ := fromOrdinarySuffix (u := u) (e := x) (BodyStmt.plainAt visit)
    ordinary eq enter budget protect
  obtain ⟨keep,empty⟩ := committedWithTables selected visit cost localRun
  exact Saved.ofCommitted keep empty key unit

/-- The return state and all protected children come from the same
committed visit. A child may be the scrutinee of a match. -/
theorem RecordedSuffix.returned {g m} {c : ScanCx} {f : FnItem}
    {rs : RequestRoots c.st} {act ss tail sp}
    (evidence : RecordedSuffix g m c f act ss tail)
    (selected : roots c.st = .ok rs) (body : f.body = .mk ss tail sp) :
    ∃ a r z out, Suffixes (checkDepth-1) r tail z act out a [] ∧
      Index.State (Index.extent a) a ∧ Index.Good (Index.extent a) r ∧ a.cur = c.unit ∧
      Pass.During z c.st ∧ BodyStmt.Guard.Registry c.st ∧
      (c.unit < c.st.units.size ∧ c.st.opaqueTys = []) ∧
      ∀ {x u}, TailSlot.Inside (checkDepth-1) r act a tail x u →
        Saved c u x.sp := by
  obtain ⟨_,_,_,_,loop,entry,result,loc,tables,reg,ready,_,save⟩ := evidence.interval selected body
  obtain ⟨a,pre,returned⟩ := TailSlot.prefixOf loop
  obtain ⟨valid,ret,home⟩ := pre.indices entry result
  refine ⟨a,_,_,_,returned,valid,ret,home.trans loc,tables,reg,ready,?_⟩
  intro x u site
  exact save (x := x) site.costSuffix fun _ h active room {_ _} trace =>
    pre.keep site h active room trace

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
