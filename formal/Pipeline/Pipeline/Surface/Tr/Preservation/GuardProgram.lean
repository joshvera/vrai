import Pipeline.Surface.Tr.Preservation.OrderedLowering
import Pipeline.Witness

/-! # Experimental #249, the literal true state constraint

The retained model still fails the plain-model check. For this fixed
family only, compare it to a separate typed model whose sole difference
is the empty list in place of the singleton literal true. No arbitrary
constraint is accepted or removed by this construction.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA
open Pipeline (SafeC Safe replayC isTraceCB)
open Pipeline.Witness (replayNamedInvC)
open Pipeline.IR (lowerModel lowerA tableOf selfScope recsA ctxOf)
open SpockIR (outs actionProg maxDepth)

namespace Order

def plainTarget (a : Step) : Pipeline.Model := { Capture.target a with constraints := [] }

private theorem same_trace (a : Step) : ∀ tr,
    isTraceCB (Capture.target a) tr = isTraceCB (plainTarget a) tr
  | [] => rfl
  | [_] => rfl
  | s :: t :: tr => by
    rw [isTraceCB,isTraceCB,same_trace a (t :: tr)]
    rfl

def Equivalent (m p : Pipeline.Model) : Prop :=
  p.Typed .int ∧ p.plain = true ∧ p = { m with constraints := [] } ∧
  (∀ s, m.stateIn s = some true ∧ (m.InitC s ↔ p.InitC s) ∧
    ∀ t, m.NextC s t ↔ p.NextC s t) ∧
  (SafeC m ↔ Safe p) ∧
  ∀ tr, replayC m tr = replayC p tr ∧ ∀ i, replayNamedInvC m tr i = replayNamedInvC p tr i

theorem equivalent (a : Step) : Equivalent (Capture.target a) (plainTarget a) := by
  have typed : (plainTarget a).Typed .int := by
    refine ⟨.ret .intLit, a.ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro φ mem
      obtain rfl := List.mem_singleton.mp mem
      exact Capture.safeTerm.ok
    all_goals simp [plainTarget,Capture.target]
  have safe : SafeC (Capture.target a) ↔ SafeC (plainTarget a) := Iff.rfl
  refine ⟨typed,rfl,rfl,fun _ => ⟨rfl,Iff.rfl,fun _ => Iff.rfl⟩,
    safe.trans (Pipeline.safeC_iff_safe rfl),?_⟩
  intro tr
  constructor
  · rw [replayC,replayC,same_trace]
    rfl
  · intro i
    rw [replayNamedInvC,replayNamedInvC,same_trace]
    rfl

variable {src : Source} {es : List SExpr} {os : List (Option Int)} {N : Nat} {a : Step}

private theorem table_empty (closed : recsA a.a = []) : tableOf (plainTarget a) = [] := by
  unfold tableOf
  change (_ ++ recsA a.a ++ _).eraseDups = []
  rw [closed]
  rfl

private theorem builds {st} (pos : 0 < N) (closed : recsA a.a = [])
    (step : lowerA N (tableOf (Capture.target a)) selfScope a.a = some st) :
    ∃ p, lowerModel (plainTarget a) N = some p := by
  have table := table_empty (a := a) closed
  change lowerA N (tableOf (plainTarget a)) selfScope (plainTarget a).next = some st at step
  rw [table] at step
  unfold lowerModel
  rw [table]
  simp only [step,pos, show (plainTarget a).plain = true from rfl, true_or, and_self, ↓reduceIte]
  exact ⟨_,rfl⟩

/-- The program's actual next action exposes all the ordered events,
including failures that collect would suppress after an earlier error. -/
theorem NextAt.program {room input} (h : NextAt input src es os (Capture.target a) N room) (pos : 0 < N) :
    ∃ p, lowerModel (plainTarget a) N = some p ∧ Pipeline.IR.Lowers (plainTarget a) (ctxOf p) ∧
      ∀ s, (∀ i, input = some i → i64 i = true ∧ s = .int i) →
        outs (actionProg (ctxOf p) maxDepth p.model.next [s]) = (live os).map event := by
  obtain ⟨_,_,closed,⟨st,lower,run⟩,_⟩ := h
  obtain ⟨p,built⟩ := builds (a := a) pos closed lower
  refine ⟨p,built,Pipeline.IR.lowerModel_lowers built,?_⟩
  obtain ⟨recs,assumes,init,next,invs,fs,gs,rfl,_,_,_,_,nx,_⟩ := Pipeline.IR.lowerModel_parts built
  obtain rfl := Option.some.inj (nx.symm.trans lower)
  intro s hs
  have fits : ¬ 1 > N := by omega
  simp [actionProg,SpockIR.actionD,ctxOf,Pipeline.IR.program,Pipeline.IR.frameLocals,fits]
  apply run
  · intro _
    simp [SpockIR.Env.ofArgs,SpockIR.Env.new,SpockIR.Env.put,Array.set!]
  · intro i hi
    obtain ⟨ok,rfl⟩ := hs i hi
    exact ⟨ok, by simp [SpockIR.Env.ofArgs,SpockIR.Env.new,SpockIR.Env.put,Array.set!,pos]⟩

theorem LexicalNext.program {room} (h : LexicalNext src es os (Capture.target a) N room) (pos : 0 < N) :
    ∃ p, lowerModel (plainTarget a) N = some p ∧ Pipeline.IR.Lowers (plainTarget a) (ctxOf p) ∧
      ∀ s, outs (actionProg (ctxOf p) maxDepth p.model.next [s]) = (live os).map event := by
  have all : NextAt none src es os (Capture.target a) N room := by
    simpa [NextAt,LexicalNext,Selected,Ordered.SelfStored] using h
  simpa using all.program pos

theorem GuardedNext.program (h : GuardedNext src es os (Capture.target a) N) (pos : 0 < N) :
    ∃ p, lowerModel (plainTarget a) N = some p ∧ Pipeline.IR.Lowers (plainTarget a) (ctxOf p) ∧
      ∀ s, outs (actionProg (ctxOf p) maxDepth p.model.next [s]) = (live os).map event := by
  have zero : LexicalNext src es os (Capture.target a) N 0 := by
    simpa only [LexicalNext,GuardedNext,Ordered.Sized,Nat.lt_irrefl,false_implies,true_implies] using h
  exact zero.program pos

end Order

theorem Trace.guarded_program {req : InputFile} {es ps xs src os N} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src)
    (shape : es.mapM (Order.scan 15 []) = some os) (pos : 0 < N) :
    ∃ t a p, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target a ∧ Order.GuardedNext src es os t.model.M N ∧
      Order.Equivalent t.model.M (Order.plainTarget a) ∧
      lowerModel (Order.plainTarget a) N = some p ∧
      Pipeline.IR.Lowers (Order.plainTarget a) (ctxOf p) ∧
      ∀ s, outs (actionProg (ctxOf p) maxDepth p.model.next [s]) = (Order.live os).map Order.event := by
  obtain ⟨t,a,c,names,model,h⟩ := trace.ordered_guards v shape N
  rw [model] at h
  obtain ⟨p,built,ok⟩ := h.program pos
  refine ⟨t,a,p,c,names,model,?_,?_,built,ok⟩
  · rwa [model]
  · rw [model]; exact Order.equivalent a

/-- Slot zero is self. Each arm starts with the same remaining slots.
Even an unreachable binding must fit the frame for lowering to succeed. -/
theorem Trace.lexical_program {req : InputFile} {es ps xs src os N} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src)
    (shape : es.mapM (Order.walk 15 (N-1) [] []) = some os) (pos : 0 < N) :
    ∃ t a p, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target a ∧ Order.LexicalNext src es os t.model.M N (N-1) ∧
      Order.Equivalent t.model.M (Order.plainTarget a) ∧
      lowerModel (Order.plainTarget a) N = some p ∧
      Pipeline.IR.Lowers (Order.plainTarget a) (ctxOf p) ∧
      ∀ s, outs (actionProg (ctxOf p) maxDepth p.model.next [s]) = (Order.live os).map Order.event := by
  obtain ⟨t,a,c,names,model,h⟩ := trace.ordered_in v (N := N) (by simp [Ordered.Capacity,selfScope]; omega) shape
  rw [model] at h
  obtain ⟨p,built,ok⟩ := h.program pos
  refine ⟨t,a,p,c,names,model,?_,?_,built,ok⟩
  · rwa [model]
  · rw [model]; exact Order.equivalent a

/-- Receiver reads return the stored value without an arithmetic check.
Supply a representable integer at the source and IR entry points. -/
theorem Trace.receiver_program {req : InputFile} {es ps xs src os N n} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src)
    (fits : i64 n = true)
    (shape : es.mapM (Order.walkAt (some n) 15 (N-1) [] []) = some os) (pos : 0 < N) :
    ∃ t a p, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target a ∧ Order.NextAt (some n) src es os t.model.M N (N-1) ∧
      Order.Equivalent t.model.M (Order.plainTarget a) ∧
      lowerModel (Order.plainTarget a) N = some p ∧
      Pipeline.IR.Lowers (Order.plainTarget a) (ctxOf p) ∧
      outs (actionProg (ctxOf p) maxDepth p.model.next [.int n]) = (Order.live os).map Order.event := by
  obtain ⟨t,a,c,names,model,h⟩ := trace.ordered_at v (N := N) (by simp [Ordered.Capacity,selfScope]; omega) shape
  rw [model] at h
  obtain ⟨p,built,ok,run⟩ := h.program pos
  refine ⟨t,a,p,c,names,model,?_,?_,built,ok,run _ ?_⟩
  · rwa [model]
  · rw [model]; exact Order.equivalent a
  · intro i hi
    cases hi
    exact ⟨fits,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
