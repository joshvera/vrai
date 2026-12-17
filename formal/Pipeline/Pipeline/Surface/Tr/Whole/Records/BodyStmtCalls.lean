import Pipeline.Surface.Tr.Expr
import Pipeline.Surface.Tr.Whole.Records.CheckerLemmas
import Pipeline.Surface.Tr.Whole.Records.BodyLimits

/-! F0019, #440. Identify the exact dispatch site of an action let.
The scanner consults callables, the translator consults fnDefs, and
the checker writes at the member or path span. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyHistory

private theorem bindE {α β} {x : Except BodyLimits.Problem α} {f : α → Except BodyLimits.Problem β} {y}
    (run : (x >>= f) = .ok y) : ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x with
  | error => contradiction
  | ok v => exact ⟨_,rfl,run⟩

variable {c : Cx} {e : _root_.Surface.Expr} {key : Option String}

theorem scannedKey {n p ann s xs tail} (h : BodyLimits.BlockScan c true n (.let_ p ann e s :: xs) tail)
    (plain : ∀ path fn a arg, e.k = .call (.mk (.path path) fn) [.mk a arg] →
      Check.pathText path ≠ "one_of") :
    ∃ k, BodyLimits.ActionKeyAt c e k := by
  unfold BodyLimits.BlockScan at h
  obtain ⟨_,loop,_⟩ := bindE h
  rw [List.forIn_cons] at loop
  obtain ⟨_,head,_⟩ := bindE loop
  simp only [↓reduceIte] at head
  split at head
  all_goals try
    rename_i path fn a arg eq
    rw [ite_eq_right (fun k => plain path fn a arg eq (eq_of_beq k))] at head
  all_goals
    obtain ⟨k,run,_⟩ := bindE head
    exact ⟨k,run⟩

/-- The checker probes exactly these three call shapes. -/
inductive CallSite : _root_.Surface.Expr → Span → Option _root_.Surface.Expr → List Arg → Prop where
  | method {x m args s} : CallSite (.mk (.method x m args) s) m.span (some x) args
  | direct {p f args s} : CallSite (.mk (.call (.mk (.path p) f) args) s) p.span none args
  | generic {p f ts y args s} :
      CallSite (.mk (.call (.mk (.genericPath p ts (some y)) f) args) s) p.span none args

def classify (st : St) : Option Check.Res → Option String
  | some (.fn k) => match st.callables.get? k with
    | some (.action ..) => some k
    | _ => none
  | _ => none

private theorem classified {st : St} {r : Option Check.Res}
    (last : (match r with
      | some (.fn k) => match st.callables.get? k with
        | some (.action ..) => pure (some k)
        | _ => pure none
      | _ => pure none) = (Except.ok key : Except BodyLimits.Problem _)) :
    key = classify st r := by
  unfold classify
  split <;> simp_all only [pure,Except.pure,Except.ok.injEq] <;>
    first | exact last.symm | (split <;> simp_all only [Except.ok.injEq] <;> exact last.symm)

/-- Check the history of the table supplying the read, including fallback. -/
def Clear (c : Cx) (sp : Span) : Prop :=
  let owner := if c.st.monoRes.contains (c.key,c.unit,sp.lo,sp.hi) then some c.key else none
  c.st.resClash.contains (owner,c.unit,sp.lo,sp.hi) = false

private theorem resolutionOk {sp r} (ok : BodyLimits.resolution c sp = .ok r) :
    r = BodyLimits.resolved c sp ∧ Clear c sp := by
  simp only [BodyLimits.resolution,BodyLimits.stop,Bind.bind,Except.bind,pure,Except.pure] at ok
  unfold Clear
  split at ok <;> try contradiction
  all_goals try split at ok <;> try contradiction
  all_goals cases ok; simp_all

private theorem stopOrOk {p : BodyLimits.Problem} {test : Prop} [Decidable test]
    {r res : Option Check.Res} (h : (if test then Except.error p else Except.ok res) = .ok r) :
    r = res := by
  split at h <;> cases h
  rfl

/-- Invert the actual resolution and dispatch, including the intrinsic veto. -/
theorem keyRead {sp recv args} (site : CallSite e sp recv args)
    (h : BodyLimits.ActionKeyAt c e key) : key = classify c.st (c.resAtRec c.unit sp) ∧ Clear c sp := by
  unfold BodyLimits.ActionKeyAt at h
  cases site
  all_goals
    obtain ⟨_,one,body⟩ := bindE h
    cases one
    obtain ⟨r,dispatch,last⟩ := bindE body
    obtain ⟨res,read,rest⟩ := bindE dispatch
    have eq : r = res := by
      simp only [_root_.Surface.Expr.k,BodyLimits.stop,Bind.bind,Except.bind,pure,Except.pure] at rest
      split at rest <;> first | (cases rest; rfl) | exact stopOrOk rest
    subst r
    obtain ⟨resEq,clear⟩ := resolutionOk read
    subst res
    exact ⟨classified last,clear⟩

variable {st : St} {rs : BodyLimits.RequestRoots st}

/-- Go through a committed visit at this key. The two lookup tables
are not assumed to agree. -/
theorem declarationAt {k sig} (ok : ∃ g m, Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (table : signature (st.callables.get? k) = some sig) :
    ∃ f home, st.fnDefs.get? k = some (f,home) ∧
      f.kind = (if sig.action then .action else .fn) := by
  obtain ⟨g,m,ok⟩ := ok
  obtain ⟨w⟩ := checkedHistory ok
  obtain ⟨i,p,pos,rfl⟩ := callableCoverage w selected table
  have decl := declarationPreservation selected pos
  have same := Option.some.inj (decl.callable.symm.trans table)
  subst sig
  exact ⟨_,_,decl.item,decl.kind⟩

/-- Follow the checker through receiver and generic setup to the
signature test, argument check and final write. -/
theorem probeWrite {b z : St} {call : Check.ActionCall} {d : Nat}
    (run : (Check.actionCallAt d e).run b = .ok (some call,z)) :
    ∃ sp recv args, ∃ a m : St, CallSite e sp recv args ∧
      a.callables.get? call.key = some (.action call.params call.state) ∧
      (Check.noteRes sp (.fn call.key)).run m = .ok ((),z) := by
  cases d with
  | zero => rw [Check.actionCallAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at run
    dsimp only at run
    split at run
    case' h_4 => cases run
    all_goals
      rename_i shape
      obtain ⟨k,s⟩ := e
      cases shape
    case' h_1 =>
      obtain ⟨v,_,_,run⟩ := bindRun run
      obtain ⟨dn,_,_,run⟩ := bindRun run
      split at run <;> try solve | cases run
      split at run
      case' h_1 => obtain ⟨_,_,_,run⟩ := bindRun run
    all_goals obtain ⟨key,_,_,run⟩ := bindRun run
    case' h_3 =>
      obtain ⟨_,_,_,run⟩ := bindRun run
      split at run <;> try solve | cases run
      obtain ⟨_,_,_,run⟩ := bindRun run
      split at run <;> try solve | cases run
      obtain ⟨_,_,_,run⟩ := bindRun run
      obtain ⟨f,_,_,run⟩ := bindRun run
    all_goals
      obtain ⟨a,_,read,run⟩ := bindRun run
      cases read
      split at run <;> try solve | cases run
      rename_i item
      try
        split at run
        · obtain ⟨_,_,bad,_⟩ := bindRun run
          cases bad
      obtain ⟨_,m,_,run⟩ := bindRun run
      obtain ⟨_,_,note,ret⟩ := bindRun run
      cases ret
      first
        | exact ⟨_,_,_,_,_,.method,item,note⟩
        | exact ⟨_,_,_,_,_,.direct,item,note⟩
        | exact ⟨_,_,_,_,_,.generic,item,note⟩

/-- Ordinary writes replace the slot. An instance keeps its first
resolution and records a conflicting write in the history. -/
def Written (z : St) (owner : String) (u : Nat) (sp : Span) (k : String) : Prop :=
  if z.inMono || z.synthetic then
    z.monoRes.get? (owner,u,sp.lo,sp.hi) = some (.fn k) ∨
    z.resClash.contains (some owner,u,sp.lo,sp.hi) = true
  else z.resAt.get? (u,sp.lo,sp.hi) = some (.fn k)

theorem written {z m : St} {owner : String} {u : Nat} {sp : Span} {k : String}
    (note : (Check.noteRes sp (.fn k)).run m = .ok ((),z))
    (record : z.record = true) (unit : z.cur = u)
    (within : (z.inMono || z.synthetic) = true → z.within = some owner) :
    Written z owner u sp k := by
  subst u
  have active : m.record = true := ((Pass.Safe.noteRes _ _).run (b := true) note).record.symm.trans record
  unfold Check.noteRes at note
  obtain ⟨_,_,read,note⟩ := bindRun note
  cases read
  simp only [active,Bool.not_true,Bool.false_eq_true,↓reduceIte] at note
  split at note
  · rename_i mono
    split at note
    · rename_i key found
      cases note
      have eq := within mono
      rw [found] at eq
      cases eq
      simp only [Written,mono,↓reduceIte,St.afterRes,Std.HashMap.get?_eq_getElem?,
        Std.HashMap.getElem?_insertIfNew,beq_iff_eq,true_and]
      split
      · exact .inl rfl
      · rename_i old
        have mem := Decidable.of_not_not old
        simp only [Std.HashMap.getElem?_eq_some_getElem mem]
        split
        · right; simp
        · rename_i keep
          left
          have eq {v : Check.Res} (same : ¬ (some v).any (· != Check.Res.fn k) = true) :
              v = .fn k := by
            cases v <;> try exact False.elim (same rfl)
            rename_i f
            change ¬ (!(f == k)) = true at same
            simp at same
            rw [same]
          exact congrArg some (eq keep)
    · rename_i missing
      cases note
      exact False.elim (missing _ (within mono))
  · rename_i ordinary
    cases note
    simp [Written,ordinary]

theorem noSite (h : ¬ ∃ sp recv args, CallSite e sp recv args) (a c : Cx) :
    BodyLimits.ActionKeyAt a e none ∧ calledAction c e = none := by
  obtain ⟨k,s⟩ := e
  cases k <;> try exact ⟨rfl,rfl⟩
  case method => exact False.elim (h ⟨_,_,_,.method⟩)
  rename_i f args
  obtain ⟨k,p⟩ := f
  cases k <;> try exact ⟨rfl,rfl⟩
  case path => exact False.elim (h ⟨_,_,_,.direct⟩)
  rename_i path ts mem
  cases mem
  · exact ⟨rfl,rfl⟩
  · exact False.elim (h ⟨_,_,_,.generic⟩)

theorem CallSite.bound {sp recv args k ps t}
    (site : CallSite e sp recv args)
    (ok : ∃ g m, Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (same : c.st = st)
    (read : c.resAtRec c.unit sp = some (.fn k))
    (table : c.st.callables.get? k = some (.action ps t)) :
    classify c.st (c.resAtRec c.unit sp) = some k ∧
    ∃ f home, calledAction c e = some (k,recv,args) ∧ c.st.fnDefs.get? k = some (f,home) := by
  subst st
  obtain ⟨f,home,item,kind⟩ := declarationAt (k := k) (sig := ⟨ps,true,t⟩)
    ok selected (by rw [table]; rfl)
  change f.kind = .action at kind
  refine ⟨by rw [read,classify,table],f,home,?_,item⟩
  cases site <;> simp only [calledAction,read,item,kind] <;> rfl

theorem CallSite.value {sp recv args}
    (site : CallSite e sp recv args)
    (ok : ∃ g m, Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (same : c.st = st)
    (pureCall : ∀ k, c.resAtRec c.unit sp = some (.fn k) →
      ∃ ps t, c.st.callables.get? k = some (.fn ps t)) :
    classify c.st (c.resAtRec c.unit sp) = none ∧ calledAction c e = none := by
  subst st
  by_cases found : ∃ k, c.resAtRec c.unit sp = some (.fn k)
  · obtain ⟨k,read⟩ := found
    obtain ⟨ps,t,table⟩ := pureCall k read
    obtain ⟨f,home,item,kind⟩ := declarationAt (k := k) (sig := ⟨ps,false,t⟩)
      ok selected (by rw [table]; rfl)
    change f.kind = .fn at kind
    refine ⟨by rw [read,classify,table],?_⟩
    cases site <;> simp only [calledAction,read,item,kind] <;> rfl
  constructor
  · unfold classify
    split <;> first | rfl | exact False.elim (found ⟨_,by assumption⟩)
  · cases site <;> simp only [calledAction] <;> split <;>
      first | rfl | exact False.elim (found ⟨_,by assumption⟩)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
