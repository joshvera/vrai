import Pipeline.Surface.Tr.FragmentRequestSites

/-! # Experimental F0019 / #248, recording behavior and predicate paths -/

namespace Pipeline.Surface.Tr.Fragment.Paths
open _root_.Surface _root_.Surface.Check

def key (p : _root_.Surface.Path) := "::".intercalate (p.segments.map (·.text))

def write (p : _root_.Surface.Path) (st : St) : St :=
  Capture.resolve st p.span.lo p.span.hi (key p)

def actions (ps : Paths) (st : St) : St := write ps.next (write ps.init st)

def withState (ps : Paths) (id : Nat) (st : St) : St :=
  {ps.actions st with stateTy := some (.def_ id)}

/-- The checker processes the invariant before the constraint. -/
def lowered (ps : Paths) (id : Nat) (st : St) : St :=
  write ps.allow (write ps.safe (ps.withState id st))

def Recorded (st : St) (p : _root_.Surface.Path) : Prop :=
  st.resAt.get? (0,p.span.lo,p.span.hi) = some (.fn (key p))

structure Resolved (ps : Paths) (st : St) : Prop where
  init : Recorded st ps.init
  next : Recorded st ps.next
  allow : Recorded st ps.allow
  safe : Recorded st ps.safe

variable {ps : Paths} {id : Nat} {st : St}

theorem Separate.resolved (sep : ps.Separate) (id : Nat) (st : St) :
    ps.Resolved (ps.lowered id st) := by
  constructor <;>
    simp only [Recorded, lowered, withState, actions, write, Capture.resolve, Std.HashMap.get?_insert,
      beq_iff_eq, Prod.mk.injEq, Ne.symm sep.inext, Ne.symm sep.iallow, Ne.symm sep.isafe,
      Ne.symm sep.nallow, Ne.symm sep.nsafe, sep.predicates] <;> simp

theorem Avoids.resolution {p} (away : ps.Avoids p) (id : Nat) (st : St) :
    (ps.lowered id st).resAt.get? (0,p.lo,p.hi) = st.resAt.get? (0,p.lo,p.hi) := by
  obtain ⟨i,n,c,v⟩ := away
  simp only [lowered, withState, actions, write, Capture.resolve, Std.HashMap.get?_insert,
    beq_iff_eq, Prod.mk.injEq, Ne.symm i, Ne.symm n, Ne.symm c, Ne.symm v, false_and, and_false, ↓reduceIte]

theorem Avoids.reads {p} (away : ps.Avoids p) (id : Nat) (st : St) (cx : Cx) :
    let last := ps.lowered id st
    let new := {cx with st := last}
    let old := {cx with st := st}
    new.resAtRec 0 p = old.resAtRec 0 p ∧ new.tyAtRec 0 p = old.tyAtRec 0 p ∧
      new.wantAtRec 0 p = old.wantAtRec 0 p := by
  simp only [Cx.resAtRec, Cx.tyAtRec, Cx.wantAtRec, away.resolution]
  simp only [lowered, withState, actions, write, Capture.resolve, and_self]

theorem Recorded.ref {p : _root_.Surface.Path} (saved : Recorded st p)
    {fn} (hit : st.fnDefs.get? (key p) = some (fn,0)) (sp : Span) :
    refFn st (.mk (.path p) sp) = .ok (fn,0,key p) := by
  unfold Recorded at saved
  simp only [refFn, refPath, pathKey, Bind.bind, Except.bind, pure, Except.pure, saved, hit]

structure After (ps : Paths) (cut : Nat) : Prop where
  init : cut ≤ ps.init.span.lo
  next : cut ≤ ps.next.span.lo
  allow : cut ≤ ps.allow.span.lo
  safe : cut ≤ ps.safe.span.lo

theorem After.earlier {cut} (late : ps.After cut) (id : Nat) (st : St) :
    Earlier cut st (ps.lowered id st) := by
  have init := (Earlier.refl cut st).resolve late.init ps.init.span.hi (key ps.init)
  have next := init.resolve late.next ps.next.span.hi (key ps.next)
  have set : Earlier cut st (ps.withState id st) :=
    next.trans ⟨by constructor <;> rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have safe := set.resolve late.safe ps.safe.span.hi (key ps.safe)
  exact safe.resolve late.allow ps.allow.span.hi (key ps.allow)

end Pipeline.Surface.Tr.Fragment.Paths
