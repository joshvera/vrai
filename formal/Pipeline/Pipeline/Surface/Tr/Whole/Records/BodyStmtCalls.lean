import Pipeline.Surface.Tr.Whole.Records.BodyStmtLog
import Pipeline.Surface.Tr.Expr.Actions
import Pipeline.Surface.Tr.Whole.Records.BodyStmtProbe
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

/-- A direct intrinsic that consumes an inherited resolution would
have stopped the scan before the action classification. -/
def Veto : _root_.Surface.Expr → Prop
  | .mk (.call (.mk (.path p) _) _) _ =>
    ["maps","enabled","steps_to"].contains (Check.pathText p) = true
  | _ => False

theorem notVeto {sp recv args k} (site : CallSite e sp recv args)
    (h : BodyLimits.ActionKeyAt c e key) (found : c.resAtRec c.unit sp = some (.fn k)) :
    ¬ Veto e := by
  cases site with
  | method | generic => exact id
  | direct =>
    intro bad
    unfold Veto at bad
    unfold BodyLimits.ActionKeyAt at h
    obtain ⟨_,one,body⟩ := bindE h
    cases one
    obtain ⟨r,dispatch,last⟩ := bindE body
    obtain ⟨res,read,rest⟩ := bindE dispatch
    have eq : res = some (.fn k) := (resolutionOk read).1.trans found
    simp only [_root_.Surface.Expr.k,eq,Option.isSome_some,bad,↓reduceIte] at rest
    contradiction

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

/-- Ordinary writes replace the slot. An instance keeps its first
resolution and records a conflicting write in the history. -/
def Written (z : St) (owner : String) (u : Nat) (sp : Span) (tag : Check.Res) : Prop :=
  if z.inMono || z.synthetic then
    ∃ r, z.monoRes.get? (owner,u,sp.lo,sp.hi) = some r ∧ (Log.target r = Log.target tag ∨
    z.resClash.contains (some owner,u,sp.lo,sp.hi) = true)
  else z.resAt.get? (u,sp.lo,sp.hi) = some tag

theorem written {z m : St} {owner : String} {u : Nat} {sp : Span} {tag : Check.Res}
    (note : (Check.noteRes sp tag).run m = .ok ((),z))
    (record : z.record = true) (unit : z.cur = u)
    (within : (z.inMono || z.synthetic) = true → z.within = some owner) :
    Written z owner u sp tag := by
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
      · exact ⟨_,rfl,.inl rfl⟩
      · rename_i old
        have mem := Decidable.of_not_not old
        simp only [Std.HashMap.getElem?_eq_some_getElem mem]
        refine ⟨_,rfl,?_⟩
        split
        · right; simp
        · rename_i keep
          left
          exact (Log.unchanged keep).symm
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
