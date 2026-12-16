import Pipeline.Surface.Tr.Preservation.ReceiverPrefix

/-! # Experimental #249, order of strict receiver guards

At MAX the upper bound disables the arm. Evaluating the other guard
first overflows. Both cases leave the same three successful siblings.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.Receiver
open _root_.Surface Order
open SpockIR (outs actionProg maxDepth i64max)

def below (p : Nat) : SExpr :=
  .mk (.binary .lt (Witness.field p) (.mk (.int 2) ⟨p+8,p+9⟩)) ⟨p,p+9⟩

def increment (p : Nat) : SExpr :=
  .mk (.binary .lt (.mk (.int 1) ⟨p,p+1⟩)
    (.mk (.binary .add (Witness.field (p+3)) (.mk (.int 1) ⟨p+11,p+12⟩)) ⟨p+3,p+12⟩)) ⟨p,p+12⟩

def upperFirst : Guards := [(below 119,⟨117,133⟩),(increment 135,⟨133,150⟩)]
def sumFirst : Guards := [(increment 119,⟨117,133⟩),(below 135,⟨133,150⟩)]

def labels (o : Option Int) : List (Option Int) := [o,some 1,some 2,some 1]

def Control (req : InputFile) (gs : Guards) (n : Int) (os : List (Option Int)) : Prop :=
  ∃ src ps t a p, Valid (graphAt req [] (choice (arms gs))) req.key src ∧
    Corresponds (name := req.key) (graphAt req [] (choice (arms gs))) src (siblings ++ ps) t ∧
    t.model.M = Capture.target a ∧ NextAt (some n) src (arms gs) os t.model.M 3 2 ∧
    successors src (row "n" n) =
      (((live os).filter i64).map (row "n"), (live os).any (fun i => !i64 i)) ∧
    Equivalent t.model.M (plainTarget a) ∧ Pipeline.IR.lowerModel (plainTarget a) 3 = some p ∧
    outs (actionProg (Pipeline.IR.ctxOf p) maxDepth p.model.next [.int n]) = (live os).map event

private theorem control (req : InputFile) {gs n os}
    (bound : (bounded (graphAt req [] (choice (arms gs))) req.key).isSome)
    (fits : i64 n = true) (shape : (arms gs).mapM (walkAt (some n) 15 2 [] []) = some os) :
    Control req gs n os := by
  obtain ⟨src,h⟩ := Option.isSome_iff_exists.mp bound
  have v := bounded_iff.mp h
  obtain ⟨_,ps,t,a,p,c,_,model,step,eq,low,_,run⟩ := program (N := 3) v fits shape
  exact ⟨src,ps,t,a,p,v,c,model,step,step.1 n (by simp [Selected,fits]),eq,low,run⟩

/-- Recover the prior flattened receiver example from its syntax scan
without calling field_trace or supplying its checker writes. -/
theorem chain (req : InputFile) (n : Int) (fits : i64 n = true) :
    Control req [(chainGuard,⟨119,150⟩)] n (fieldLabels n) :=
  control req (by rw [bounded_at]; decide +kernel) fits (field_shape n)

theorem controls (req : InputFile) :
    Control req upperFirst 1 (labels (some 4)) ∧ Control req sumFirst 0 (labels none) ∧
    Control req upperFirst i64max (labels none) ∧ Control req sumFirst i64max (labels (some (i64max+1))) := by
  have a : (bounded (graphAt req [] (choice (arms upperFirst))) req.key).isSome := by rw [bounded_at]; decide +kernel
  have b : (bounded (graphAt req [] (choice (arms sumFirst))) req.key).isSome := by rw [bounded_at]; decide +kernel
  refine ⟨control req a (by decide) ?_,control req b (by decide) ?_,
    control req a (by decide) ?_,control req b (by decide) ?_⟩
  all_goals
    simp only [arms,statements,upperFirst,sumFirst,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,below,increment,fieldTail,Levels.shadow,Levels.shift,result,useX,
      Witness.field,Witness.ret,Witness.ref,Witness.path,List.mapM_cons,List.mapM_nil,
      walkAt,Ordered.testAt,Ordered.computeAt]
    rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.Receiver
