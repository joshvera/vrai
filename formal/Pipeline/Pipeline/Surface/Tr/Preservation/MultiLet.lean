import Pipeline.Surface.Tr.Preservation.Rebind

/-!
# Experimental #249, two visible names and a shadowing initializer

    let x = self.n + 1 + 1
    let y = x + q
    let x = x + y   -- or x - y
    S { n = x }

The third initializer must find x past y. The return must find x before y.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface

def localPair (add : Bool) : SExpr :=
  .mk (.binary (if add then .add else .sub) (Witness.ref "x" 163) (Witness.ref "y" 165)) ⟨163,166⟩

def localTail (add : Bool) (q : Int) : List SStmt := [
  .let_ (.mk (.path (Witness.path "y" 149)) ⟨149,150⟩) none (increment q) ⟨145,159⟩,
  .let_ (.mk (.path (Witness.path "x" 161)) ⟨161,162⟩) none (localPair add) ⟨160,167⟩]

def localBlock (add : Bool) (q : Int) := firstLet :: localTail add q

def pairTypes : TypeWrites := [(⟨163,166⟩,.number),(⟨165,166⟩,.number),(⟨163,164⟩,.number)]
def localTypes := (returned 168 ++ pairTypes) ++ incrementWrites.types
def localWrites := localTypes ++ sumWrites
def localNames : LocalWrites :=
  (letNames ++ [(⟨165,166⟩,"y"),(⟨163,164⟩,"x")]) ++ incrementWrites.names

theorem local_suffix (add : Bool) (q : Int) (m d k : Nat) :
    Suffix m (d+2) (k+12) [("x",.int)] (localTail add q) localTypes localNames := by
  let l : LocalRef := ⟨Witness.ident "x" 163,⟨163,164⟩,⟨163,164⟩⟩
  let r : LocalRef := ⟨Witness.ident "y" 165,⟨165,166⟩,⟨165,166⟩⟩
  have pair := Suffix.pair (sc := [("y",.int),("x",.int)]) (k := k+2)
    (Witness.ident "x" 161) ⟨161,162⟩ ⟨161,162⟩ ⟨160,167⟩ l r ⟨163,166⟩ add rfl
    (by decide) rfl rfl (by unfold Syntax.Inside; decide) (by unfold Syntax.Inside; decide)
    (Suffix.done m d k [("y",.int),("x",.int)])
  exact Suffix.increment d (k+4) q "y" rfl (by decide) (sc := [("x",.int)]) rfl pair

theorem local_trace (add : Bool) (q : Int) :
    Trace (localBlock add q) useX localWrites localNames := by
  apply (local_suffix add q 99971 14 986).trace
  · constructor <;> simp [localTypes,pairTypes,incrementWrites,returned,sumWrites,flatWrites,
      Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  · constructor <;> simp [localNames,incrementWrites,letNames,Syntax.Inside,Span.mk.injEq]

theorem local_choice_trace (add : Bool) (q : Int) :
    Trace [] (withSiblings (localBlock add q)) (siblings ++ localWrites) localNames := by
  apply (local_suffix add q 99968 12 982).choice
  · constructor <;> simp [siblings,localTypes,pairTypes,incrementWrites,returned,sumWrites,flatWrites,
      Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  · exact (local_trace add q).paths

variable {src : Source} {add : Bool} {q : Int}

/-- The effective resolutions after all bodies and requests, for either
trace. A matching name alone cannot distinguish two different x values. -/
def LocalReadings (g : Graph) (ps : TypeWrites) (name : String := "demo") : Prop :=
  ∃ last id, Front.run g name = .ok last ∧
    last.stateTy = some (.def_ id) ∧ Recorded id last ps ∧
    (Capture.stepCx last).resAtRec 0 ⟨153,154⟩ = some (.local_ "x") ∧
    (Capture.stepCx last).resAtRec 0 ⟨163,164⟩ = some (.local_ "x") ∧
    (Capture.stepCx last).resAtRec 0 ⟨165,166⟩ = some (.local_ "y") ∧
    (Capture.stepCx last).resAtRec 0 ⟨175,176⟩ = some (.local_ "x")

theorem Trace.local_readings {req : InputFile} {ss e ps} (t : Trace ss e ps localNames)
    (v : Valid (graphAt req ss e) req.key src) : LocalReadings (name := req.key) (graphAt req ss e) ps := by
  obtain ⟨last,id,front,state,_,reads,_,_,_,_,names,_⟩ := t.front v
  exact ⟨last,id,front,state,reads,names _ (.tail _ (.tail _ (.tail _ (.head _)))),
    names _ (.tail _ (.tail _ (.head _))),names _ (.tail _ (.head _)),names _ (.head _)⟩

theorem local_recordings {req : InputFile} (v : Valid (graphAt req (localBlock add q) useX) req.key src) :
    LocalReadings (name := req.key) (graphAt req (localBlock add q) useX) localWrites :=
  (local_trace add q).local_readings v

theorem local_choice_recordings {req : InputFile} (v : Valid (graphAt req [] (withSiblings (localBlock add q))) req.key src) :
    LocalReadings (name := req.key) (graphAt req [] (withSiblings (localBlock add q))) (siblings ++ localWrites) :=
  (local_choice_trace add q).local_readings v

def pairResult (add : Bool) (x y : Int) := if add then x+y else x-y

/-- Independent lexical evaluation of any two local reads, including
reads past more recent bindings with different names. -/
theorem local_pair_value {ρ : Locals} {x y : Int} (s : Schema) (l r : LocalRef)
    (sp : Span) (add : Bool) (d : Nat)
    (left : ρ.lookup l.use.text = some (.scalar (.int x)))
    (right : ρ.lookup r.use.text = some (.scalar (.int y))) :
    value s true (d+2) ρ none (.mk (.binary (if add then .add else .sub) l.name r.name) sp) =
      checked (pairResult add x y) := by
  cases add <;> simp +decide [LocalRef.name,value,lookup,left,right,applyBinary,pairResult]

def localOutcome (add : Bool) (q n : Int) : List Int × Bool :=
  let x := n+1+1
  let y := x+q
  let z := pairResult add x y
  if i64 (n+1) && i64 x && i64 q && i64 y && i64 z then ([z],false) else ([],true)

theorem local_execute {s : Schema} (fields : s.fields = [("n",.int)]) (add : Bool) (q n : Int)
    (d : Nat) :
    execute s (d+4) (receiver "n" n) (localBlock add q) useX =
      ((localOutcome add q n).1.map (row "n"),(localOutcome add q n).2) := by
  have pair (ρ : Locals) (i j : Int) :
      value s true (d+4) (("y",.scalar (.int j))::("x",.scalar (.int i))::ρ) none (localPair add) =
        checked (pairResult add i j) :=
    local_pair_value s ⟨Witness.ident "x" 163,⟨163,164⟩,⟨163,164⟩⟩
      ⟨Witness.ident "y" 165,⟨165,166⟩,⟨165,166⟩⟩ ⟨163,166⟩ add (d+2) rfl rfl
  have first := outer_value s n d
  have name : one (Witness.path "x" 122) = some "x" := rfl
  have next : one (Witness.path "y" 149) = some "y" := rfl
  have last : one (Witness.path "x" 161) = some "x" := rfl
  simp only [execute,localBlock,localTail,firstLet,statements,bindLocal,name,next,last,
    Option.mapM_none,Option.bind_eq_bind,Option.bind_some,pure,first,localOutcome]
  cases (i64 (n+1) && i64 (n+1+1)) <;> simp [increment_value s _ _ q (d+2)]
  cases i64 q <;> simp [checked]
  cases i64 (n+1+1+q) <;> simp [pair]
  unfold checked
  cases i64 (pairResult add (n+1+1) (n+1+1+q)) <;> simp [return_value (d+2) fields]

theorem local_source {req : InputFile} (v : Valid (graphAt req (localBlock add q) useX) req.key src) (n : Int) :
    successors src (row "n" n) =
      ((localOutcome add q n).1.map (row "n"),(localOutcome add q n).2) := by
  rw [selected_execute v]
  exact local_execute (Witness.select_methods (template v)).fields add q n 12

theorem local_outcomes {req : InputFile} (v : Valid (graphAt req (localBlock add q) useX) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req (localBlock add q) useX) src localWrites t ∧ ∀ n,
      t.model.M.evA (targetEnv n) t.model.M.next =
        ((localOutcome add q n).1.map TypedTLA.Val.int,(localOutcome add q n).2) := by
  obtain ⟨t,c⟩ := (local_trace add q).accepted v
  exact ⟨t,c,fun n => c.outcome (local_source v n)⟩

theorem local_choice_source {req : InputFile} (v : Valid (graphAt req [] (withSiblings (localBlock add q))) req.key src)
    (n : Int) :
    successors src (row "n" n) =
      (((localOutcome add q n).1 ++ [1,2,1]).map (row "n"),(localOutcome add q n).2) := by
  have fields := (Witness.select_methods (template v)).fields
  rw [selected_execute v,sibling_execute fields,local_execute fields add q n 10]
  simp [combine]

theorem local_choice_outcomes {req : InputFile} (v : Valid (graphAt req [] (withSiblings (localBlock add q))) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req [] (withSiblings (localBlock add q))) src (siblings ++ localWrites) t ∧
      ∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        (((localOutcome add q n).1 ++ [1,2,1]).map TypedTLA.Val.int,(localOutcome add q n).2) := by
  obtain ⟨t,c⟩ := (local_choice_trace add q).accepted v
  exact ⟨t,c,fun n => c.outcome (local_choice_source v n)⟩

/-- The incoming x is 9, y is 10. Neither stale value nor either
duplicated operand explains the result. Subtraction detects reversal. -/
theorem local_control (add : Bool) :
    ∃ src t, Valid (graph (localBlock add 1) useX) "demo" src ∧
      Corresponds (graph (localBlock add 1) useX) src localWrites t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int (if add then 19 else -1)],false) ∧
      (∀ wrong ∈ ([9,10,18,20,0,1] : List Int),
        ¬ Same "n" (successors src (row "n" 7)) ([.int wrong],false)) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next = ([],true) := by
  have valid : ∃ src, Valid (graph (localBlock add 1) useX) "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    cases add <;> decide +kernel
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,c,out⟩ := local_outcomes v
  refine ⟨src,t,v,c,?_,?_,out _⟩
  · rw [out]; cases add <;> rfl
  intro wrong mem same
  obtain ⟨ns,rows,values,_⟩ := same
  have eq : [wrong] = ns := (List.map_inj_right (f := TypedTLA.Val.int) (by simp)).mp values
  subst ns
  rw [local_source v 7] at rows
  cases add
  · change [row "n" (-1)] = [row "n" wrong] at rows
    simp [row] at rows
    simp [← rows] at mem
  · change [row "n" 19] = [row "n" wrong] at rows
    simp [row] at rows
    simp [← rows] at mem

/-- The sum reaches MAX, then overflows while both inputs still fit.
Later alternatives retain their order, duplicates and the error. -/
theorem local_choice_control :
    ∃ src t, Valid (graph [] (withSiblings (localBlock true 1))) "demo" src ∧
      Corresponds (graph [] (withSiblings (localBlock true 1))) src (siblings ++ localWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 19,.int 1,.int 2,.int 1],false) ∧
      t.model.M.evA (targetEnv 4611686018427387901) t.model.M.next =
        ([.int 9223372036854775807,.int 1,.int 2,.int 1],false) ∧
      t.model.M.evA (targetEnv 4611686018427387902) t.model.M.next =
        ([.int 1,.int 2,.int 1],true) ∧
      expansion (successors src (row "n" 4611686018427387902)) = none ∧
      ¬ Same "n" (successors src (row "n" 4611686018427387902))
        ([.int 1,.int 2,.int 1],false) := by
  have valid : ∃ src, Valid (graph [] (withSiblings (localBlock true 1))) "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,c,out⟩ := local_choice_outcomes v
  refine ⟨src,t,v,c,out _,out _,out _,?_,?_⟩
  · rw [local_choice_source v]; rfl
  · rw [local_choice_source v]
    exact fun ⟨_,_,_,err⟩ => Bool.noConfusion (show true = false from err)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
