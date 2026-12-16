import Pipeline.Surface.Tr.Preservation.NestedLet
import Pipeline.Surface.Tr.Preservation.MultiLet

/-!
# Experimental #249, intermediate overflow despite cancellation

The checker flattens x + y on the left and visits y before the deferred
literal on the right. Evaluation must still check (x + y) + (1 - y).
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface LocalTail

def nested : SExpr := .mk (.binary .add (localPair true)
    (.mk (.binary .sub (.mk (.int 1) ⟨166,167⟩) (Witness.ref "y" 167)) ⟨166,168⟩)) ⟨163,168⟩

def nestedMarks : Writes :=
  ⟨[(⟨163,168⟩,.number),(⟨166,168⟩,.number),(⟨166,167⟩,.number),
    (⟨167,168⟩,.number),(⟨165,166⟩,.number),(⟨163,164⟩,.number)],
    [(⟨167,168⟩,"y"),(⟨165,166⟩,"y"),(⟨163,164⟩,"x")]⟩

theorem nested_location : Syntax.Located ⟨162,168⟩ nested :=
  ⟨3,⟨163,168⟩,rfl,by unfold Syntax.Inside; decide⟩

theorem nested_tree : ∃ flat, Operand nested nestedMarks flat 3 := by
  let x : LocalRef := ⟨Witness.ident "x" 163,⟨163,164⟩,⟨163,164⟩⟩
  let y : LocalRef := ⟨Witness.ident "y" 165,⟨165,166⟩,⟨165,166⟩⟩
  let z : LocalRef := ⟨Witness.ident "y" 167,⟨167,168⟩,⟨167,168⟩⟩
  exact ⟨_,.more _ (.inl rfl) rfl (.pair _ (.inl rfl) rfl (.use x) (.use y))
    (.pair _ (.inr rfl) rfl (.lit 1 _) (.use z))⟩

variable {src : Source} {q : Int}

theorem nested_recordings {req : InputFile} (v : Valid (graphAt req [] (withSiblings (nestedBlock q nested))) req.key src) :
    ∃ last id, Front.run (graphAt req [] (withSiblings (nestedBlock q nested))) req.key = .ok last ∧
      last.stateTy = some (.def_ id) ∧ Recorded id last (siblings ++ nestedWrites nestedMarks) ∧
      (Capture.stepCx last).tyAtRec 0 ⟨163,166⟩ = none ∧
      (Capture.stepCx last).tyAtRec 0 ⟨166,168⟩ = some .int ∧
      Mixed.Names (Capture.stepCx last) (nestedNames nestedMarks) := by
  obtain ⟨_,tree⟩ := nested_tree
  obtain ⟨last,id,front,state,_,reads,_,_,_,_,names,_⟩ :=
    (nested_choice_trace tree nested_location v).front v
  refine ⟨last,id,front,state,reads,reads.2 _ (by unfold Syntax.Inside; decide) ?_,
    reads.1 (⟨166,168⟩,.number) ?_,names⟩
  all_goals simp [siblings,returned,nestedWrites,nestedTypes,nestedMarks,incrementWrites,
    sumWrites,flatWrites,Span.mk.injEq]

theorem nested_value (s : Schema) (ρ : Locals) (x y : Int) (d : Nat) :
    value s true (d+3) (("y",.scalar (.int y))::("x",.scalar (.int x))::ρ) none nested =
      if i64 (x+y) && i64 (1-y) then checked ((x+y)+(1-y)) else none := by
  simp +decide [value,nested,localPair,lookup,Witness.ref,Witness.path,Witness.ident,
    List.lookup,applyBinary,checked]
  cases i64 (x+y) <;> cases i64 (1-y) <;> simp

def nestedOutcome (q n : Int) : List Int × Bool :=
  let x := n+1+1
  let y := x+q
  let z := (x+y)+(1-y)
  if i64 (n+1) && i64 x && i64 q && i64 y && (i64 (x+y) && i64 (1-y)) && i64 z then
    ([z],false)
  else ([],true)

theorem nested_execute {s : Schema} (fields : s.fields = [("n",.int)]) (q n : Int) (d : Nat) :
    execute s (d+4) (receiver "n" n) (nestedBlock q nested) useX =
      ((nestedOutcome q n).1.map (row "n"),(nestedOutcome q n).2) := by
  have first := outer_value s n d
  have name : one (Witness.path "x" 122) = some "x" := rfl
  have next : one (Witness.path "y" 149) = some "y" := rfl
  have last : one (Witness.path "x" 161) = some "x" := rfl
  simp only [execute,nestedBlock,nestedTail,firstLet,statements,bindLocal,name,next,last,
    Option.mapM_none,Option.bind_eq_bind,Option.bind_some,pure,first,nestedOutcome]
  cases (i64 (n+1) && i64 (n+1+1)) <;> simp [increment_value s _ _ q (d+2)]
  cases i64 q <;> simp [checked]
  cases i64 (n+1+1+q) <;> simp [nested_value s _ _ _ (d+1)]
  let x := n+1+1
  let y := x+q
  by_cases ok : i64 (x+y) = true ∧ i64 (1-y) = true
  · simp [x,y] at ok
    simp [ok,checked]
    cases i64 (x+y+(1-y)) <;> simp [return_value (d+2) fields]
  · simp only [x,y] at ok
    simp [ok]

theorem nested_source {req : InputFile} (v : Valid (graphAt req (nestedBlock q nested) useX) req.key src) (n : Int) :
    successors src (row "n" n) = ((nestedOutcome q n).1.map (row "n"),(nestedOutcome q n).2) := by
  rw [selected_execute v]
  exact nested_execute (Witness.select_methods (template v)).fields q n 12

theorem nested_outcomes {req : InputFile} (v : Valid (graphAt req (nestedBlock q nested) useX) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req (nestedBlock q nested) useX) src (nestedWrites nestedMarks) t ∧
      ∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((nestedOutcome q n).1.map TypedTLA.Val.int,(nestedOutcome q n).2) := by
  obtain ⟨_,tree⟩ := nested_tree
  obtain ⟨t,c⟩ := (nested_accepted tree nested_location v).2
  exact ⟨t,c,fun n => c.outcome (nested_source v n)⟩

theorem nested_choice_source {req : InputFile} (v : Valid (graphAt req [] (withSiblings (nestedBlock q nested))) req.key src)
    (n : Int) :
    successors src (row "n" n) =
      (((nestedOutcome q n).1 ++ [1,2,1]).map (row "n"),(nestedOutcome q n).2) := by
  have fields := (Witness.select_methods (template v)).fields
  rw [selected_execute v,sibling_execute fields,nested_execute fields q n 10]
  simp [combine]

theorem nested_choice_outcomes {req : InputFile}
    (v : Valid (graphAt req [] (withSiblings (nestedBlock q nested))) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req [] (withSiblings (nestedBlock q nested))) src
      (siblings ++ nestedWrites nestedMarks) t ∧ ∀ n,
        t.model.M.evA (targetEnv n) t.model.M.next =
          (((nestedOutcome q n).1 ++ [1,2,1]).map TypedTLA.Val.int,(nestedOutcome q n).2) := by
  obtain ⟨_,tree⟩ := nested_tree
  obtain ⟨t,c⟩ := (nested_choice_accepted tree nested_location v).2
  exact ⟨t,c,fun n => c.outcome (nested_choice_source v n)⟩

/-- With q = 2 the old x, the new x and y are all distinct. -/
theorem nested_control :
    ∃ src t, Valid (graph (nestedBlock 2 nested) useX) "demo" src ∧
      Corresponds (graph (nestedBlock 2 nested) useX) src (nestedWrites nestedMarks) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 10],false) ∧
      (∀ wrong ∈ ([9,11,8,12] : List Int),
        ¬ Same "n" (successors src (row "n" 7)) ([.int wrong],false)) ∧
      t.model.M.evA (targetEnv 4611686018427387901) t.model.M.next = ([],true) := by
  have valid : ∃ src, Valid (graph (nestedBlock 2 nested) useX) "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,c,out⟩ := nested_outcomes v
  refine ⟨src,t,v,c,out _,?_,out _⟩
  rintro wrong mem ⟨ns,rows,values,_⟩
  have eq : [wrong] = ns := (List.map_inj_right (f := TypedTLA.Val.int) (by simp)).mp values
  subst ns
  rw [nested_source v 7] at rows
  change [row "n" 10] = [row "n" wrong] at rows
  simp [row] at rows
  simp [← rows] at mem

/-- The left child reaches MAX, then overflows. Cancelling y would
return a representable x + 1 and silently lose the mixed error. -/
theorem nested_choice_control :
    ∃ src t, Valid (graph [] (withSiblings (nestedBlock 1 nested))) "demo" src ∧
      Corresponds (graph [] (withSiblings (nestedBlock 1 nested))) src
        (siblings ++ nestedWrites nestedMarks) t ∧
      t.model.M.evA (targetEnv 4611686018427387901) t.model.M.next =
        ([.int 4611686018427387904,.int 1,.int 2,.int 1],false) ∧
      t.model.M.evA (targetEnv 4611686018427387902) t.model.M.next =
        ([.int 1,.int 2,.int 1],true) ∧
      expansion (successors src (row "n" 4611686018427387902)) = none ∧
      ¬ Same "n" (successors src (row "n" 4611686018427387902))
        ([.int 1,.int 2,.int 1],false) ∧
      ¬ Same "n" (successors src (row "n" 4611686018427387902))
        ([.int 4611686018427387905,.int 1,.int 2,.int 1],false) := by
  have valid : ∃ src, Valid (graph [] (withSiblings (nestedBlock 1 nested))) "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,c,out⟩ := nested_choice_outcomes v
  refine ⟨src,t,v,c,out _,out _,?_,?_,?_⟩
  · rw [nested_choice_source v]; rfl
  all_goals
    rw [nested_choice_source v]
    exact fun ⟨_,_,_,err⟩ => Bool.noConfusion (show true = false from err)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
