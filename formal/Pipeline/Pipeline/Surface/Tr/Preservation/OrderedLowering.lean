import Pipeline.Surface.Tr.Preservation.OrderedArms
import Pipeline.Surface.Tr.Preservation.ReplayModel

/-! # Experimental #249, ordered events of the retained step -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA Ordered
open Pipeline.IR (lowerA selfScope tableOf)

namespace Order

variable {id : Nat} {es : List SExpr} {is : List Int}

/-- This concerns the exact step used by lowerModel. The retained
constraint makes the whole model non-plain, even though it is true. -/
def Next (src : Source) (es : List SExpr) (is : List Int) (m : Pipeline.Model) (N : Nat) : Prop :=
  (∀ n, successors src (row "n" n) =
    ((is.filter i64).map (row "n"), is.any (fun i => !i64 i))) ∧
  (∃ as, m.next = .any as ∧ ∀ n,
    es.map (action src.layout true 15 (entry src.next.decl (row "n" n))) = is.map raw ∧
    as.map (m.evA (targetEnv n)) = is.map typed) ∧
  (∃ st, lowerA N (tableOf m) selfScope m.next = some st ∧
    ∀ c env, events c env st = is.map event) ∧
  Pipeline.IR.lowerModel m N = none

def LexicalNext (src : Source) (es : List SExpr) (os : List (Option Int)) (m : Pipeline.Model) (N room : Nat) : Prop :=
  (∀ n, successors src (row "n" n) =
    (((live os).filter i64).map (row "n"), (live os).any (fun i => !i64 i))) ∧
  (∃ as, m.next = .any as ∧ ∀ n,
    es.map (action src.layout true 15 (entry src.next.decl (row "n" n))) = os.map sourcePart ∧
    as.map (m.evA (targetEnv n)) = os.map typedPart) ∧
  Pipeline.IR.recsA m.next = [] ∧
  (∃ st, lowerA N (tableOf m) selfScope m.next = some st ∧
    ∀ c env, Sized N room env → events c env st = (live os).map event) ∧
  Pipeline.IR.lowerModel m N = none

/-- A receiver-dependent classification applies only at its input.
Field-free classifications work at every input. -/
def Selected (input : Option Int) (n : Int) :=
  ∀ i, input = some i → i64 i = true ∧ n = i

def NextAt (input : Option Int) (src : Source) (es : List SExpr) (os : List (Option Int))
    (m : Pipeline.Model) (N room : Nat) : Prop :=
  (∀ n, Selected input n → successors src (row "n" n) =
    (((live os).filter i64).map (row "n"), (live os).any (fun i => !i64 i))) ∧
  (∃ as, m.next = .any as ∧ ∀ n, Selected input n →
    es.map (action src.layout true 15 (entry src.next.decl (row "n" n))) = os.map sourcePart ∧
    as.map (m.evA (targetEnv n)) = os.map typedPart) ∧
  Pipeline.IR.recsA m.next = [] ∧
  (∃ st, lowerA N (tableOf m) selfScope m.next = some st ∧
    ∀ c env, Sized N room env → SelfStored input env → events c env st = (live os).map event) ∧
  Pipeline.IR.lowerModel m N = none

def GuardedNext (src : Source) (es : List SExpr) (os : List (Option Int)) (m : Pipeline.Model) (N : Nat) : Prop :=
  (∀ n, successors src (row "n" n) =
    (((live os).filter i64).map (row "n"), (live os).any (fun i => !i64 i))) ∧
  (∃ as, m.next = .any as ∧ ∀ n,
    es.map (action src.layout true 15 (entry src.next.decl (row "n" n))) = os.map sourcePart ∧
    as.map (m.evA (targetEnv n)) = os.map typedPart) ∧
  Pipeline.IR.recsA m.next = [] ∧
  (∃ st, lowerA N (tableOf m) selfScope m.next = some st ∧
    ∀ c env, events c env st = (live os).map event) ∧
  Pipeline.IR.lowerModel m N = none

theorem LexicalNext.zero {src m os N} (h : LexicalNext src es os m N 0) :
    GuardedNext src es os m N := by
  simpa only [LexicalNext,GuardedNext,Sized,Nat.lt_irrefl,false_implies,true_implies] using h

theorem GuardedNext.returns {src m N} (h : GuardedNext src es (is.map some) m N) :
    Next src es is m N := by
  unfold GuardedNext at h
  simp only [live_some,List.map_map] at h
  exact ⟨h.1,h.2.1,h.2.2.2⟩

private theorem constrained {m : Pipeline.Model} (h : m.plain = false) (N : Nat) :
    Pipeline.IR.lowerModel m N = none := by
  cases eq : Pipeline.IR.lowerModel m N with
  | none => rfl
  | some p =>
    simp only [Pipeline.IR.lowerModel,Option.bind_eq_bind,Option.bind_eq_some_iff,h,
      Bool.false_eq_true,and_false,false_and,↓reduceIte] at eq
    simp at eq

private theorem translate {k cx ts} (trArms : es.mapM (stepTr Γ cx k) = .ok ts) :
    blockTr Γ cx (k+3) [] (choice es) = .ok (Ta.any ts) := by
  unfold blockTr choice
  rw [trBlockA.eq_def]
  simp only [trA.eq_def, trAny.eq_def]
  unfold stepTr at trArms
  rw [trArms]
  rfl

private theorem retained {src : Source} {last : Check.St} {t : TFull} {ts : List Step}
    (kept : Retains src last t) (ty : t.model.S = .int)
    (built : stepActOf last .int src.next.resolved Γ true = .ok (Ta.any ts)) :
    t.model.M.next = .any (Ta.branches ts).val ∧ t.model.M.cfg = elabCfg ∧ t.model.M.plain = false := by
  obtain ⟨a,b,p,q,_,next,_,_,model,_⟩ := kept
  generalize t.model.S = S at ty a b p q next model
  subst S
  obtain rfl := Except.ok.inj (next.symm.trans built)
  rw [model]
  exact ⟨rfl,rfl,rfl⟩

private theorem selected {req : InputFile} {src : Source} {last : Check.St} {ts : List Step}
    (v : Valid (graphAt req [] (choice es)) req.key src)
    (layout : Witness.Action.Layout id (Capture.stepCx last))
    (trArms : es.mapM (stepTr Γ (Capture.stepCx last) 997) = .ok ts) :
    stepActOf last .int src.next.resolved Γ true = .ok (Ta.any ts) := by
  have decl := next_decl v
  rw [selected_block (st := last) (i := implementation [] (choice es)) (ss := []) (e := choice es)
    (sp := ⟨112,233⟩) (template v) (by rw [decl]; rfl) (by rw [decl]) layout.plain.effects]
  exact translate trArms

private theorem formsOf {cx d k} (form : Body id "n" cx Γ (d+1) (k+3) [] (choice es)) :
    ∀ a ∈ es, Body id "n" cx Γ d (k+1) [] a := by
  cases form with | any _ _ hs => exact hs

private theorem raw_next {req : InputFile} {src : Source} {e : SExpr} (v : Valid (graphAt req [] e) req.key src)
    (n : Int) : successors src (row "n" n) = action src.layout true 16 (receiver "n" n) e := by
  have sel := Witness.select_methods (i := implementation [] e) (template v)
  have method : (src.next.path.length == 2) = true := by rw [sel.roles.next.path]; rfl
  have env : entry src.next.decl (row "n" n) = receiver "n" n := by rw [next_decl v]; rfl
  rw [successors,env,run,method,next_decl v]
  rfl

private theorem assembled {req : InputFile} {os} {src : Source} {last : Check.St} {t : TFull}
    (v : Valid (graphAt req [] (choice es)) req.key src)
    (layout : Witness.Action.Layout id (Capture.stepCx last))
    (form : Body id "n" (Capture.stepCx last) Γ 16 1000 [] (choice es))
    (kept : Retains src last t) (ty : t.model.S = .int)
    {room N input} (cap : Capacity N selfScope room)
    (shape : es.mapM (walkAt input 15 room [] []) = some os) : NextAt input src es os t.model.M N room := by
  have sel := Witness.select_methods (i := implementation [] (choice es)) (template v)
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields, ⟨layout.plain, ?_⟩, rfl⟩
    rw [sel.state]
    exact layout.slot
  have forms : ∀ a ∈ es, Body id "n" (Capture.stepCx last) Γ 15 998 [] a := by
    exact formsOf (k := 997) form
  obtain ⟨ts,trArms,results,closed,bs,lower,runIR⟩ := branches_at l forms cap shape (tableOf t.model.M)
  have decl := next_decl v
  have built := selected v layout trArms
  obtain ⟨actual,cfg,plain⟩ := retained kept ty built
  have obs (n : Int) (sel : Selected input n) :=
    results _ _ (RelatedEnv.start "n" n last) (fun i hi => ⟨(sel i hi).1,by rw [(sel i hi).2]; rfl⟩)
  refine ⟨?_, ⟨_,actual,?_⟩, ?_, ⟨.any bs, ?_, ?_⟩, constrained plain N⟩
  · intro n hn
    exact (raw_next v n).trans (guarded_aggregate (obs n hn).1)
  · intro n hn
    rw [decl]
    unfold Pipeline.Model.evA
    rw [cfg]
    exact obs n hn
  · rw [actual,Pipeline.IR.recsA,closed]
  · rw [actual,lowerA,lower]; rfl
  · intro c env size recv
    rw [events, SpockIR.stepD, runIR c env size recv]

end Order

/-- Use the actual fixed terms as well as the selected next action. -/
theorem Trace.ordered_at {req : InputFile} {es ps xs src os} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src)
    {room N input} (cap : Capacity N selfScope room)
    (shape : es.mapM (Order.walkAt input 15 room [] []) = some os) :
    ∃ t a, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target a ∧ Order.NextAt input src es os t.model.M N room := by
  obtain ⟨t,a,c,names,model⟩ := trace.replay_model v
  obtain ⟨last,id,front,_,layout,reads,_,_,_,dispatch,locals,_⟩ := trace.front v
  refine ⟨t,a,c,names,model,?_⟩
  obtain ⟨other,_,run,_,_,_,_,_,_,kept,ty,_⟩ := c
  obtain rfl := Except.ok.inj (front.symm.trans run)
  exact Order.assembled v layout (trace.form reads.1 dispatch locals) kept ty cap shape

theorem Trace.ordered_in {req : InputFile} {es ps xs src os} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src)
    {room N} (cap : Capacity N selfScope room) (shape : es.mapM (Order.walk 15 room [] []) = some os) :
    ∃ t a, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target a ∧ Order.LexicalNext src es os t.model.M N room := by
  have old : Order.walkAt none 15 room [] [] = Order.walk 15 room [] [] :=
    funext (Order.walk_none 15 room [] [])
  rw [← old] at shape
  obtain ⟨t,a,c,names,model,h⟩ := trace.ordered_at v cap shape
  exact ⟨t,a,c,names,model,by
    simpa [Order.NextAt,Order.LexicalNext,Order.Selected,SelfStored] using h⟩

theorem Trace.ordered_guards {req : InputFile} {es ps xs src os} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src)
    (shape : es.mapM (Order.scan 15 []) = some os) (N : Nat) :
    ∃ t a, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target a ∧ Order.GuardedNext src es os t.model.M N := by
  have old : Order.walk 15 0 [] [] = Order.scan 15 [] := funext (Order.walk_zero 15 [])
  rw [← old] at shape
  obtain ⟨t,a,c,names,model,h⟩ := trace.ordered_in v (N := N) (by simp [Capacity]) shape
  exact ⟨t,a,c,names,model,h.zero⟩

/-- The independent source check and existing checker trace suffice.
Neither a table, a successful lowering nor a clean run is a premise. -/
theorem Trace.ordered_next {req : InputFile} {es ps xs src is} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src) (shape : es.mapM Order.label = some is)
    (N : Nat) :
    ∃ t, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ Order.Next src es is t.model.M N := by
  obtain ⟨t,_,c,_,_,h⟩ := trace.ordered_guards v (Order.scan_returns shape) N
  exact ⟨t,c,h.returns⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
