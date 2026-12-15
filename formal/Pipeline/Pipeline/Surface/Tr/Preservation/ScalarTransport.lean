import SpockIR.Group
import Pipeline.Surface.Tr.Preservation.ScalarExport
import Pipeline.Surface.Tr.Preservation.ScalarReplay

/-! # Experimental #249/#273, constrained struct states

This is a second IR evaluation of the scalar fixture. The exported
program keeps the constraint and uses a struct even for a single field.
It need not be the output of Lean's lowerModel.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Export
open SpockIR (stepD sem semAt evalF evalsF budget maxDepth)

def state (n : Int) : SpockIR.Val := .struct 1 [.int n]

def context (p : SpockIR.Program) : SpockIR.Ctx := { prog := p, consts := #[] }

/-- Change only the model token. The concrete byte recognizer continues
to check the original export, including its name. -/
def fixtureFor (name : String) (q : Int) : SpockIR.Program :=
  { fixture q with model := { (fixture q).model with name := name } }

theorem reset (name : String) (q : Int) : (context (fixtureFor name q)).initStates = .ok [state 0] := by
  change SpockIR.collect (SpockIR.outs (stepD (sem (context (fixtureFor name q)) maxDepth)
    (SpockIR.Env.new 0) (record (int 0)))) = _
  simp only [int,stepD,sem,show budget - 1 = (budget-4)+3 from rfl,semAt,evalF,
    evalsF,List.mapM_cons,List.mapM_nil]
  rfl

theorem safe (name : String) (q n : Int) :
    (context (fixtureFor name q)).predicate 1 (state n) = .ok (decide (n < 2)) := by
  unfold SpockIR.Ctx.predicate SpockIR.eval
  rw [show budget = (budget-3)+3 from rfl]
  simp [context,fixtureFor,fixture,self,int,evalF]
  rfl

def event (i : Int) : Option (Composed.Out SpockIR.Val SpockIR.Err Unit) :=
  if i64 i then some (.ok () (state i)) else some (.err (Ordered.overflow i) default)

theorem stream (name : String) (q n : Int) :
    SpockIR.outs (SpockIR.actionProg (context (fixtureFor name q)) maxDepth
      (fixtureFor name q).model.next [state n]) = [event (outcome q n)] := by
  change SpockIR.outs (stepD (sem (context (fixtureFor name q)) maxDepth)
    ((SpockIR.Env.new 3).put 0 (state n))
    (.let_ 1 sum (.let_ 2 (int q) (record (.mk (.local_ 2) 1))))) = _
  simp only [int,self,sum,stepD,sem,show budget - 1 = (budget-5)+4 from rfl,semAt,
    evalF,evalsF,List.mapM_cons,List.mapM_nil]
  change SpockIR.outs (SpockIR.Prog.lift
    (do SpockIR.binaryVals .add (← SpockIR.chk (n+1)) (.int 1))
    (fun _ => SpockIR.Prog.lift (SpockIR.chk q) (fun v => Composed.Act.set (.struct 1 [v])))) = _
  rw [Ordered.checked_ir (n+1),Ordered.checked_ir q]
  cases a : i64 (n+1)
  · simp only [outcome,a,Bool.not_false,↓reduceIte,event]
    rfl
  · change SpockIR.outs (SpockIR.Prog.lift (SpockIR.chk (n+1+1)) _) = _
    rw [Ordered.checked_ir]
    cases b : i64 (n+1+1) <;> cases c : i64 q <;>
      simp only [outcome,a,b,c,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,event] <;> rfl

variable {p : SpockIR.Program} {q : Int} {src : Source} {t : TFull}

/-- Relate the three earlier readings and the constrained export by the
same field value, predicate result and first failed checked operation. -/
structure Transport (p : SpockIR.Program) (q : Int) (src : Source) (t : TFull) (req : InputFile := .demo) : Prop where
  scalar : Bridge (req := req) q src t
  load : SpockIR.Ctx.load p = .ok (context p)
  model : p.model.name = req.key ∧ p.model.constraints = [0] ∧ p.model.stepConstraints = [] ∧
    p.model.invariants = [1] ∧ p.model.deadlock = true ∧ p.model.terminal = none
  names : p.fns.toList.map (·.name) = ["S::allowed","S::safe"]
  start : (context p).initStates = .ok [state 0]
  all : ∀ n, (context p).stateIn (state n) = .ok true ∧
    (context p).predicate 1 (state n) = .ok (decide (n < 2)) ∧
    SpockIR.outs (SpockIR.actionProg (context p) maxDepth p.model.next [state n]) =
      [event (outcome q n)] ∧
    (context p).successors (state n) = SpockIR.collect [event (outcome q n)] ∧
    ∀ k, (context p).inModel (state n) (state k) = .ok true

theorem transport {req : InputFile} (b : Bridge (req := req) q src t) :
    Transport (fixtureFor req.key q) q src t req := by
  refine ⟨b,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,reset req.key q,fun n => ?_⟩
  have allowed (k : Int) : (context (fixtureFor req.key q)).predicate 0 (state k) = .ok true := by
    unfold SpockIR.Ctx.predicate SpockIR.eval
    rw [show budget = (budget-1)+1 from rfl]
    simp [context,fixtureFor,fixture,evalF]
    rfl
  have allow (k : Int) : (context (fixtureFor req.key q)).stateIn (state k) = .ok true := by
    change SpockIR.holdAll _ [0] = _
    rw [SpockIR.holdAll,allowed]
    rfl
  refine ⟨allow n,safe req.key q n,stream req.key q n,congrArg SpockIR.collect (stream req.key q n),fun k => ?_⟩
  rw [SpockIR.Ctx.inModel,allow]
  rfl

/-- The entire expansion is a single allowed edge, with the predicate
read at its origin. Use at 0 and q to cover the closed reachable set. -/
def AtState (p : SpockIR.Program) (q : Int) (src : Source) (t : TFull) (n : Int) (ok : Bool) :=
  Edge q src t.model.M n ok ∧
  (context p).predicate 1 (state n) = .ok ok ∧
  (context p).successors (state n) = .ok [state q] ∧
  (context p).inModel (state n) (state q) = .ok true

theorem Transport.edge {req : InputFile} (h : Transport p q src t req) {n : Int}
    (first : i64 (n+1) = true) (second : i64 (n+1+1) = true) (fits : i64 q = true) :
    AtState p q src t n (decide (n < 2)) := by
  obtain ⟨_,pred,_,next,allow⟩ := h.all n
  simp only [outcome,first,second,Bool.not_true,Bool.false_eq_true,↓reduceIte,event,fits] at next
  exact ⟨h.scalar.edge first second fits,pred,next,allow q⟩

def Run (p : SpockIR.Program) (q : Int) : Prop :=
  ∃ src t, Transport p q src t ∧ AtState p q src t 0 true ∧
    AtState p q src t q (decide (q < 2)) ∧
    Pipeline.Witness.replayNamedInvC t.model.M [.int q,.int 0] 0 = decide (q = 2) ∧
    (Pipeline.SafeC t.model.M ↔ q = 1)

/-- Plain evaluator reachability is exact here. The reset passes the
constraint and every reachable origin has a single admitted successor. -/
theorem Run.reach (run : Run p q) (s : SpockIR.Val) :
    (context p).Reach s ↔ s = state 0 ∨ s = state q := by
  obtain ⟨src,t,h,zero,last,_⟩ := run
  constructor
  · intro r
    induction r with
    | init init mem =>
      rw [h.start] at init
      cases init
      exact .inl (List.mem_singleton.mp mem)
    | step _ next mem ih =>
      rcases ih with rfl | rfl
      · rw [zero.2.2.1] at next
        cases next
        exact .inr (List.mem_singleton.mp mem)
      · rw [last.2.2.1] at next
        cases next
        exact .inr (List.mem_singleton.mp mem)
  · have start : (context p).Reach (state 0) := .init h.start (.head _)
    rintro (rfl | rfl)
    · exact start
    · exact .step start zero.2.2.1 (.head _)

theorem Run.expansion (run : Run p q) {s : SpockIR.Val} (r : (context p).Reach s) :
    (context p).stateIn s = .ok true ∧
    (context p).successors s = .ok [state q] ∧ (context p).inModel s (state q) = .ok true := by
  have either := (run.reach s).mp r
  obtain ⟨_,_,h,zero,last,_⟩ := run
  rcases either with rfl | rfl
  · exact ⟨(h.all 0).1,zero.2.2⟩
  · exact ⟨(h.all q).1,last.2.2⟩

theorem Run.named (run : Run p q) :
    (∀ s, (context p).Reach s → (context p).predicate 1 s = .ok true) ↔ q < 2 := by
  have reach := run.reach
  obtain ⟨_,_,_,zero,last,_⟩ := run
  constructor
  · intro all
    have safe := all (state q) ((reach _).mpr (.inr rfl))
    rw [last.2.1] at safe
    exact of_decide_eq_true (Except.ok.inj safe)
  · intro small s r
    rcases (reach s).mp r with rfl | rfl
    · exact zero.2.1
    · rw [last.2.1,decide_eq_true small]

theorem violation : Run (fixture 2) 2 := by
  obtain ⟨src,t,_,_,b,_,_,_,named,_,_,_,bad⟩ := ScalarDemo.violation
  have h := transport b
  exact ⟨src,t,h,h.edge (n := 0) rfl rfl rfl,h.edge (n := 2) rfl rfl rfl,named,
    iff_of_false bad (by decide)⟩

theorem control : Run (fixture 1) 1 := by
  obtain ⟨src,t,b,_,_,_,named,_,_,_,good⟩ := ScalarDemo.control
  have h := transport b
  exact ⟨src,t,h,h.edge (n := 0) rfl rfl rfl,h.edge (n := 1) rfl rfl rfl,named,
    iff_of_true good rfl⟩

theorem decoded {bytes : String} (pass : check bytes = some q) (case : q = 2 ∨ q = 1) :
    ∃ p, decode bytes = .ok p ∧ Run p q := by
  refine ⟨fixture q,checked.mp pass,?_⟩
  rcases case with rfl | rfl
  · exact violation
  · exact control

/-- The reset expansion alone rules out pairing either export with
the other request, even though both have the same reset and predicate. -/
theorem unique {k : Int} (a : Run p q) (b : Run p k) : q = k := by
  obtain ⟨_,_,_,⟨_,_,x,_⟩,_⟩ := a
  obtain ⟨_,_,_,⟨_,_,y,_⟩,_⟩ := b
  have eq := x.symm.trans y
  simp [state] at eq
  exact eq

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Export
