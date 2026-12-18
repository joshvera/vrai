import Pipeline.Surface.Tr.Whole.Records.BodyStmtRegistration
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOccurrence

/-! F0019, #440. An ordinary resolution is visible to every owner.
Separate the selected action from all direct visits at its home and
carry a recording invariant through the actual queue transitions. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots

variable {st s t : St} {g : Graph} {m : String} {w : History g m st}
  {rs : BodyLimits.RequestRoots st} {v : Visit} {sp : Span}

/-- These steps surround the checked visits. In particular, the model
can request additional instances after the first drain. -/
structure Surrounds (p : Phases w) (P : St → Prop) : Prop where
  pop : ∀ s ms, P s → P {s with pending := ms}
  setup : P w.source → P p.declared
  model : P p.defined → P p.lowered
  finish : ∀ s fx, P s → P {s with effects := fx}

variable {P : St → Prop} {p : Phases w}

private theorem Surrounds.queue {n vs} (h : Surrounds p P)
    (run : (BodyHistory.queue n).run s = .ok (vs,t))
    (each : ∀ v ∈ vs, P v.before → P v.after) (start : P s) : P t := by
  refine (drain (P := fun a _ => P a) (Q := fun v => P v.before → P v.after)
    (xs := []) ?_ run start each).2
  intro b prev mb ms z _ prior visit
  exact visit (h.pop b ms prior)

theorem Surrounds.run (h : Surrounds p P) (start : P w.source)
    (each : ∀ v ∈ w.visits, P v.before → P v.after) : P st := by
  rw [p.visits] at each
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp each
  obtain ⟨direct,early⟩ := List.forall_mem_append.mp pre
  have before := ordinaryFold (R := fun a b => P a → P b)
    (fun _ => id) (fun first rest => rest ∘ first) p.calls direct (h.setup start)
  have lowered := h.model (h.queue p.first early before)
  have endState := h.queue p.second late lowered
  have out := w.output
  rw [p.finished] at out
  exact (congrArg P out).mpr (h.finish _ _ endState)

/-- For this ordinary lookup an instance body is inactive, but a
declaration entered while checking it can still write in its own unit. -/
def Other (u : Nat) (sp : Span) (v : Visit) :=
  Slots.generated v.job = false → home v.job = u →
    AtMost (resolution sp) (bodySites v.job.item) 0

theorem through {i q pre pat ann e pos xs tail loc recv args}
    (selected : BodyLimits.roots st = .ok rs) (p : Phases w)
    (atQ : At w i q) (site : Calls.CallSite e sp recv args)
    (body : q.item.body = .mk (pre ++ .let_ pat ann e pos :: xs) tail loc)
    (h : Surrounds p P) (start : P (BodyEntry.recordingStart st))
    (chosen : ∀ v, w.visits[i]? = some v → blockAt v = some q →
      Line st v → Completed v → P v.before → P v.after)
    (others : ∀ a v, w.visits[i]? = some a → blockAt a = some q →
      v ∈ w.visits → Line st v → Completed v → Other (home a.job) sp v → P v.before → P v.after) :
    P st := by
  obtain ⟨a,pos,hit,cut,other⟩ := neighbors selected p atQ site body
  refine h.run (by rwa [recordingStartOfStable (w := w) (resolvedInputStability w)]) ?_
  intro v mem
  have row := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  have done := w.completed v mem
  have present := mem
  rw [cut] at mem
  rcases List.mem_append.mp mem with before | rest
  · exact others a v pos hit present row done (other v (List.mem_append_left _ before))
  rcases List.mem_cons.mp rest with rfl | after
  · exact chosen _ pos hit row done
  · exact others a v pos hit present row done (other v (List.mem_append_right _ after))

/-- A transition that supplies a function target absent at its input.
An earlier non-function resolution need not have been absent. -/
def Installs (u : Nat) (sp : Span) (k : String) (s t : St) :=
  s.resAt.get? (u,sp.lo,sp.hi) ≠ some (.fn k) ∧
  t.resAt.get? (u,sp.lo,sp.hi) = some (.fn k)

inductive Writer (p : Phases w) (i u : Nat) (sp : Span) (k : String) : Prop where
  | setup : Installs u sp k w.source p.declared → Writer p i u sp k
  | model : Installs u sp k p.defined p.lowered → Writer p i u sp k
  | selected {v : Visit} : w.visits[i]? = some v → Installs u sp k v.before v.after → Writer p i u sp k
  | other {v : Visit} : v ∈ w.visits → Other u sp v →
      Installs u sp k v.before v.after → Writer p i u sp k

theorem writer {i q pre pat ann e pos xs tail loc recv args u k}
    (selected : BodyLimits.roots st = .ok rs) (p : Phases w)
    (atQ : At w i q) (site : Calls.CallSite e sp recv args)
    (body : q.item.body = .mk (pre ++ .let_ pat ann e pos :: xs) tail loc)
    (unit : q.start.cur = u)
    (hit : st.resAt.get? (u,sp.lo,sp.hi) = some (.fn k)) : Writer p i u sp k := by
  apply Classical.byContradiction
  intro absent
  let miss := fun a : St => a.resAt.get? (u,sp.lo,sp.hi) ≠ some (.fn k)
  have h : Surrounds p miss := ⟨fun _ _ => id,
    fun l r => absent (.setup ⟨l,r⟩),fun l r => absent (.model ⟨l,r⟩),fun _ _ => id⟩
  apply through selected p atQ site body h _ _ _ hit
  · simp [miss,BodyEntry.recordingStart]
  · intro v pos _ _ _ l r
    exact absent (.selected pos ⟨l,r⟩)
  · intro a v pos hit mem _ _ apart l r
    have eq := ((Log.visitLog (w.completed a (List.mem_of_getElem? pos))).block _ hit).1
    rw [← eq,unit] at apart
    exact absent (.other mem apart ⟨l,r⟩)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
