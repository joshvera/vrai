import Pipeline.Surface.Tr.Preservation.OrderedArms
import Pipeline.Surface.Tr.Preservation.Front

/-! # Experimental #249, ordered events of the retained step -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA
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

private theorem selected {src : Source} {last : Check.St} {ts : List Step}
    (v : Valid (graph [] (choice es)) "demo" src)
    (layout : Witness.Action.Layout id (Capture.stepCx last))
    (trArms : es.mapM (stepTr Γ (Capture.stepCx last) 997) = .ok ts) :
    stepActOf last .int src.next.resolved Γ true = .ok (Ta.any ts) := by
  have decl := next_decl v
  rw [selected_block (st := last) (i := implementation [] (choice es)) (ss := []) (e := choice es)
    (sp := ⟨112,233⟩) v (by rw [decl]; rfl) (by rw [decl]) layout.plain.effects]
  exact translate trArms

private theorem formsOf {cx d k} (form : Body id "n" cx Γ (d+1) (k+3) [] (choice es)) :
    ∀ a ∈ es, Body id "n" cx Γ d (k+1) [] a := by
  cases form with | any _ _ hs => exact hs

private theorem raw_next {src : Source} {e : SExpr} (v : Valid (graph [] e) "demo" src)
    (n : Int) : successors src (row "n" n) = action src.layout true 16 (receiver "n" n) e := by
  have sel := Witness.select_methods (i := implementation [] e) v
  have method : (src.next.path.length == 2) = true := by rw [sel.roles.next.path]; rfl
  have env : entry src.next.decl (row "n" n) = receiver "n" n := by rw [next_decl v]; rfl
  rw [successors,env,run,method,next_decl v]
  rfl

private theorem assembled {src : Source} {last : Check.St} {t : TFull}
    (v : Valid (graph [] (choice es)) "demo" src)
    (layout : Witness.Action.Layout id (Capture.stepCx last))
    (form : Body id "n" (Capture.stepCx last) Γ 16 1000 [] (choice es))
    (kept : Retains src last t) (ty : t.model.S = .int)
    (shape : es.mapM label = some is) (N : Nat) : Next src es is t.model.M N := by
  have sel := Witness.select_methods (i := implementation [] (choice es)) v
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields, ⟨layout.plain, ?_⟩, rfl⟩
    rw [sel.state]
    exact layout.slot
  have forms : ∀ a ∈ es, Body id "n" (Capture.stepCx last) Γ 15 998 [] a := by
    exact formsOf (k := 997) form
  obtain ⟨ts,trArms,results,bs,lower,runIR⟩ := branches l forms shape N (tableOf t.model.M)
  have decl := next_decl v
  have built := selected v layout trArms
  obtain ⟨actual,cfg,plain⟩ := retained kept ty built
  have obs (n : Int) := results _ _ (RelatedEnv.start "n" n last)
  refine ⟨?_, ⟨_,actual,?_⟩, ⟨.any bs, ?_, ?_⟩, constrained plain N⟩
  · intro n
    exact (raw_next v n).trans (aggregate (obs n).1)
  · intro n
    rw [decl]
    unfold Pipeline.Model.evA
    rw [cfg]
    exact obs n
  · rw [actual,lowerA,lower]; rfl
  · intro c env
    rw [events, SpockIR.stepD, runIR]

end Order

/-- The independent source check and existing checker trace suffice.
Neither a table, a successful lowering nor a clean run is a premise. -/
theorem Trace.ordered_next {es ps xs src is} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graph [] (choice es)) "demo" src) (shape : es.mapM Order.label = some is)
    (N : Nat) :
    ∃ t, Corresponds (graph [] (choice es)) src ps t ∧ Order.Next src es is t.model.M N := by
  obtain ⟨t,c⟩ := trace.accepted v
  obtain ⟨last,id,front,_,layout,reads,_,_,_,dispatch,names,_⟩ := trace.front v
  refine ⟨t,c,?_⟩
  obtain ⟨other,_,run,_,_,_,_,_,_,kept,ty,_⟩ := c
  obtain rfl := Except.ok.inj (front.symm.trans run)
  exact Order.assembled v layout (trace.form reads.1 dispatch names) kept ty shape N

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
