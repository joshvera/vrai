import Pipeline.Surface.Tr.Preservation.ScalarIR

/-! # Experimental #249, two edges of the same scalar request

The graph is a Lean term. No parser or external IR identity is assumed.
Replay lists in Pipeline put the destination first.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
open Pipeline (SafeC isTraceCB verifyCK refuteCB)
open Pipeline.Witness (clean replayNamedInvC)

variable {q : Int} {src : Source} {t : TFull}

theorem source_next {req : InputFile} (v : Valid (requestFor req q) req.key src) (n : Int) :
    successors src (row "n" n) = Order.raw (outcome q n) := by
  have fields := (Witness.select_methods (i := implementation (stmts q) useX) (template v)).fields
  rw [selected_execute (ss := stmts q) (e := useX) v]
  have first := outer_value src.layout n 12
  have name : one (Witness.path "x" 122) = some "x" := rfl
  have next : one (Witness.path "x" 149) = some "x" := rfl
  simp only [execute,stmts,firstLet,statements,bindLocal,name,next,Option.mapM_none,
    Option.bind_eq_bind,Option.bind_some,pure,first]
  cases a : i64 (n+1) <;> cases b : i64 (n+1+1) <;> cases c : i64 q <;>
    simp [value,Order.raw,outcome,checked,a,b,c,return_value 14 fields]

/-- Total raw evaluation, before filtering by the constraint. An
out-of-range label denotes the first failed checked operation. -/
def Reading (q : Int) (src : Source) (m : Pipeline.Model) (n : Int) : Prop :=
  predicate src.layout src.constraint (row "n" n) = some true ∧
  m.stateIn (.int n) = some true ∧ (ctx q).stateIn (.int n) = .ok true ∧
  predicate src.layout src.invariant (row "n" n) = some (decide (n < 2)) ∧
  m.allOf (targetEnv n) m.invs = some (decide (n < 2)) ∧
  (ctx q).predicate 1 (.int n) = .ok (decide (n < 2)) ∧
  successors src (row "n" n) = Order.raw (outcome q n) ∧
  m.evA (targetEnv n) m.next = Order.typed (outcome q n) ∧
  SpockIR.outs (SpockIR.actionProg (ctx q) SpockIR.maxDepth (program q).model.next [.int n]) =
    [Order.event (outcome q n)] ∧
  (ctx q).successors (.int n) = SpockIR.collect [Order.event (outcome q n)]

structure Bridge (q : Int) (src : Source) (t : TFull) (req : InputFile := .demo) : Prop where
  valid : Valid (requestFor req q) req.key src
  accepted : Corresponds (name := req.key) (requestFor req q) src (letWrites true) t
  constraint : src.constraint.path = ["S","allowed"]
  invariant : src.invariant.path = ["S","safe"]
  names : t.invNames = ["safe"]
  exactModel : t.model.M = Capture.target (step q)
  lowered : Lowered q t.model.M
  start : initial src = ([row "n" 0],false)
  typedStart : t.model.M.evA (fun _ => none) t.model.M.init = ([.int 0],false)
  irStart : (ctx q).initStates = .ok [.int 0]
  all : ∀ n, Reading q src t.model.M n

theorem bridge {req : InputFile} (v : Valid (requestFor req q) req.key src) : ∃ t, Bridge (req := req) q src t := by
  obtain ⟨t,c,names,model⟩ := accepted v
  obtain ⟨reset,allow,safe,preds⟩ := fixed (ss := stmts q) (e := useX) v
  refine ⟨t,v,c,allow,safe,names,model,by rw [model]; exact lowering q,
    reset,by rw [model]; rfl,ir_init q,fun n => ?_⟩
  have raw := source_next v n
  refine ⟨(preds n).1,by rw [model]; rfl,rfl,(preds n).2,?_,ir_safe q n,raw,?_,ir_stream q n,ir_next q n⟩
  · rw [model]
    let m := Capture.target (step q)
    have eval : m.ev (targetEnv n) Capture.safeTerm.e = .ok (.bool (decide (n < 2))) := rfl
    change m.allOf (targetEnv n) [Capture.safeTerm.e] = _
    rw [Pipeline.Model.allOf,eval]
    cases decide (n < 2) <;> rfl
  · unfold Order.raw at raw
    unfold Order.typed
    split at raw <;> rename_i test <;> simp only [test,↓reduceIte]
    · exact c.outcome (ns := [outcome q n]) raw
    · exact c.outcome (ns := []) raw

def Edge (q : Int) (src : Source) (m : Pipeline.Model) (n : Int) (safe : Bool) : Prop :=
  predicate src.layout src.invariant (row "n" n) = some safe ∧
  m.allOf (targetEnv n) m.invs = some safe ∧ (ctx q).predicate 1 (.int n) = .ok safe ∧
  successors src (row "n" n) = ([row "n" q],false) ∧
  expansion (successors src (row "n" n)) = some [row "n" q] ∧
  m.evA (targetEnv n) m.next = ([.int q],false) ∧ m.inModel (.int n) (.int q) = some true ∧
  (ctx q).successors (.int n) = .ok [.int q] ∧ (ctx q).inModel (.int n) (.int q) = .ok true

theorem Bridge.edge {req : InputFile} (h : Bridge (req := req) q src t) {n : Int}
    (first : i64 (n+1) = true) (second : i64 (n+1+1) = true) (fits : i64 q = true) :
    Edge q src t.model.M n (decide (n < 2)) := by
  obtain ⟨_,_,_,p,u,w,a,b,_,c⟩ := h.all n
  simp only [outcome,first,second,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    Order.raw,Order.typed,Order.event,fits] at a b c
  exact ⟨p,u,w,a,by rw [a]; rfl,b,by rw [h.exactModel]; rfl,c,rfl⟩

private theorem build {k : Int} (bound : (bounded (request k) "demo").isSome) :
    ∃ src t, Bridge k src t := by
  obtain ⟨src,b⟩ := Option.isSome_iff_exists.mp bound
  exact ⟨src,bridge (bounded_iff.mp b)⟩

/-- The retained request admits the full edge. Its endpoint fails safe,
and replay of the spurious 0 to 1 edge is rejected. -/
theorem violation :
    ∃ src t, Valid (letGraph true) "demo" src ∧ Corresponds (letGraph true) src (letWrites true) t ∧
      Bridge 2 src t ∧ Edge 2 src t.model.M 0 true ∧ Edge 2 src t.model.M 2 false ∧
      clean t.model.M [.int 2,.int 0] = true ∧
      replayNamedInvC t.model.M [.int 2,.int 0] 0 = true ∧
      isTraceCB t.model.M [.int 1,.int 0] = false ∧
      refuteCB t.model.M 16 = true ∧ verifyCK t.model.M 16 = false ∧ ¬ SafeC t.model.M := by
  obtain ⟨src,t,h⟩ := build (k := 2) (by decide +kernel)
  refine ⟨src,t,h.valid,h.accepted,h,h.edge (n := 0) rfl rfl rfl,h.edge (n := 2) rfl rfl rfl,?_⟩
  rw [h.exactModel]
  have named : replayNamedInvC (Capture.target (step 2)) [.int 2,.int 0] 0 = true := by decide +kernel
  obtain ⟨ok,_,_,bad⟩ := Pipeline.Witness.replayNamedInvC_sound named
  exact ⟨ok,named,by decide +kernel,by decide +kernel,by decide +kernel,bad⟩

/-- Changing only the shadowing literal to 1 gives the closed set
{0,1}. Both complete expansions yield 1 and both states satisfy safe. -/
theorem control :
    ∃ src t, Bridge 1 src t ∧ Edge 1 src t.model.M 0 true ∧ Edge 1 src t.model.M 1 true ∧
      isTraceCB t.model.M [.int 1,.int 0] = true ∧
      replayNamedInvC t.model.M [.int 1,.int 0] 0 = false ∧
      isTraceCB t.model.M [.int 2,.int 0] = false ∧
      refuteCB t.model.M 16 = false ∧ verifyCK t.model.M 16 = true ∧ SafeC t.model.M := by
  obtain ⟨src,t,h⟩ := build (k := 1) (by decide +kernel)
  refine ⟨src,t,h,h.edge (n := 0) rfl rfl rfl,h.edge (n := 1) rfl rfl rfl,?_⟩
  rw [h.exactModel]
  have good : verifyCK (Capture.target (step 1)) 16 = true := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    good,Pipeline.verifyCK_sound good⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
