import Pipeline.Surface.Tr.Preservation.LocalScope

/-!
# Experimental #249, a strict initializer reading the previous x

The two reads resolve to the same name. The first takes place before
the second binding, the return after it. Keep the increment symbolic.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface _root_.Surface.Check

def increment (q : Int) : SExpr :=
  .mk (.binary .add (Witness.ref "x" 153) (.mk (.int q) ⟨157,158⟩)) ⟨153,158⟩

def rebind (q : Int) : List SStmt := [firstLet, .let_ (.mk (.path (Witness.path "x" 149))
  ⟨149,150⟩) none (increment q) ⟨145,159⟩]

def incrementWrites : LocalTail.Writes :=
  ⟨[(⟨153,158⟩,.number),(⟨157,158⟩,.number),(⟨153,154⟩,.number)],[(⟨153,154⟩,"x")]⟩

def rebindWrites := (returned 168 ++ incrementWrites.types) ++ sumWrites
def rebindNames := letNames ++ incrementWrites.names

namespace Recording

theorem increment_tree (q : Int) :
    ∃ flat, LocalTail.Operand (increment q) incrementWrites flat 2 := by
  let old : LocalRef := ⟨Witness.ident "x" 153,⟨153,154⟩,⟨153,154⟩⟩
  exact ⟨_,.pair _ (.inl rfl) rfl (.use old) (.lit q ⟨157,158⟩)⟩

theorem increment_block {s h id st} (q : Int) (outer : Span) (d : Nat)
    (a : Slots s h id st rebindWrites) (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+29) (.mk (rebind q) useX outer) (.def_ id)).run st =
      .ok ((),Mixed.write id (headerKey h) st rebindWrites rebindNames) := by
  obtain ⟨_,tree⟩ := increment_tree q
  exact rebind_block ⟨145,159⟩ outer d tree
    (by simp [LocalTail.Bound,incrementWrites]) (by omega) a self

end Recording

/-- The increment can rebind x or introduce a different local.
Both cases read x in the incoming scope. -/
theorem Suffix.increment {m sc ss ps xs} (d k : Nat) (q : Int) (y : String)
    (name : one (Witness.path y 149) = some y) (src : y ≠ "self")
    (prior : List.lookup "x" sc = some Check.Ty.int)
    (rest : Suffix m (d+2) (k+6) ((y,.int)::sc) ss ps xs) :
    Suffix m (d+2) (k+8) sc (.let_ (.mk (.path (Witness.path y 149)) ⟨149,150⟩) none
      (Cases.increment q) ⟨145,159⟩ :: ss) (ps ++ incrementWrites.types)
        (xs ++ incrementWrites.names) := by
  obtain ⟨_,tree⟩ := Recording.increment_tree q
  refine Suffix.cons (Witness.ident y 149) (Witness.ident y 149).span ⟨149,150⟩ ⟨145,159⟩ name src tree
    (by omega) (List.forall_mem_singleton.mpr prior) ?_ rest
  intro id cx Δ env dispatch names
  let old : LocalRef := ⟨Witness.ident "x" 153,⟨153,154⟩,⟨153,154⟩⟩
  obtain ⟨_,read⟩ := env.read (id := id) (d := d) (k := k) old (names _ (.head _)) prior
  refine ⟨_,.op _ true read (.lit q ?_) ?_ ?_⟩
  · exact dispatch ⟨157,158⟩ (by unfold Syntax.Inside; decide)
  · exact dispatch ⟨153,154⟩ (by unfold Syntax.Inside; decide)
  · exact dispatch ⟨157,158⟩ (by unfold Syntax.Inside; decide)

theorem increment_form {id st} (q : Int) (d k : Nat)
    (hits : Mixed.Reads id (Capture.stepCx st) rebindWrites)
    (dispatch : Dispatch st) (names : Mixed.Names (Capture.stepCx st) rebindNames) :
    Preservation.Body id "n" (Capture.stepCx st) Γ (d+4) (k+16) (rebind q) useX := by
  have tail := Suffix.increment (d+2) (k+6) q "x" rfl (by decide) (sc := [("x",.int)]) rfl
    (Suffix.done 0 (d+2) (k+4) [("x",.int)])
  exact Suffix.start (d := d) (k := k+4) tail hits dispatch names

theorem rebind_trace (q : Int) : Trace (rebind q) useX rebindWrites rebindNames := by
  constructor
  · constructor <;> simp [rebindWrites,incrementWrites,returned,sumWrites,flatWrites,
      Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  · constructor <;> simp [rebindNames,incrementWrites,letNames,Syntax.Inside,Span.mk.injEq]
  · exact fun a => Recording.increment_block q _ 99971 a rfl
  · exact fun hits dispatch names => increment_form q 12 984 hits dispatch names

theorem rebind_choice_trace (q : Int) :
    Trace [] (withSiblings (rebind q)) (siblings ++ rebindWrites) rebindNames := by
  constructor
  · constructor <;> simp [siblings,rebindWrites,incrementWrites,returned,sumWrites,flatWrites,
      Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  · exact (rebind_trace q).paths
  · exact fun a => Recording.sibling_block 99968 a
      (fun b => Recording.increment_block q _ 99968 b rfl)
  · intro id st hits dispatch names
    exact sibling_form hits dispatch
      (increment_form q 10 980 (fun w mem => hits w (List.mem_append_right _ mem)) dispatch names)

variable {src : Source} {q : Int}

theorem rebind_recordings {req : InputFile} (v : Valid (graphAt req (rebind q) useX) req.key src) :
    ∃ last id, Front.run (graphAt req (rebind q) useX) req.key = .ok last ∧
      last.stateTy = some (.def_ id) ∧ Recorded id last rebindWrites ∧
      (Capture.stepCx last).resAtRec 0 ⟨153,154⟩ = some (.local_ "x") ∧
      (Capture.stepCx last).resAtRec 0 ⟨175,176⟩ = some (.local_ "x") ∧
      (Capture.stepCx last).tyAtRec 0 ⟨153,158⟩ = some .int ∧
      (Capture.stepCx last).tyAtRec 0 ⟨128,132⟩ = some (.def_ id) ∧
      (Capture.stepCx last).tyAtRec 0 ⟨168,178⟩ = some (.def_ id) := by
  obtain ⟨last,id,front,state,_,reads,_,_,_,_,names,_⟩ := (rebind_trace q).front v
  refine ⟨last,id,front,state,reads,names _ (.tail _ (.head _)),names _ (.head _),
    reads.1 (⟨153,158⟩,.number) ?_,reads.1 (⟨128,132⟩,.state) ?_,reads.1 (⟨168,178⟩,.state) ?_⟩
  all_goals simp [rebindWrites,incrementWrites,returned,sumWrites,flatWrites]

theorem rebind_choice_recordings {req : InputFile} (v : Valid (graphAt req [] (withSiblings (rebind q))) req.key src) :
    ∃ last id, Front.run (graphAt req [] (withSiblings (rebind q))) req.key = .ok last ∧
      last.stateTy = some (.def_ id) ∧ Recorded id last (siblings ++ rebindWrites) ∧
      (Capture.stepCx last).resAtRec 0 ⟨153,154⟩ = some (.local_ "x") ∧
      (Capture.stepCx last).resAtRec 0 ⟨175,176⟩ = some (.local_ "x") := by
  obtain ⟨last,id,front,state,_,reads,_,_,_,_,names,_⟩ := (rebind_choice_trace q).front v
  exact ⟨last,id,front,state,reads,names _ (.tail _ (.head _)),names _ (.head _)⟩

/-- With any older bindings, the initializer reads the incoming x. -/
theorem increment_value (s : Schema) (ρ : Locals) (i q : Int) (d : Nat) :
    value s true (d+2) (("x",.scalar (.int i))::ρ) none (increment q) =
      if i64 q then checked (i+q) else none := by
  unfold increment
  change (do
    let .scalar b ← checked q | none
    applyBinary .add (.int i) b) = _
  unfold checked
  cases i64 q <;> rfl

def rebindOutcome (q n : Int) : List Int × Bool :=
  if i64 (n+1) && i64 (n+1+1) && i64 q && i64 (n+1+1+q) then ([n+1+1+q],false)
  else ([],true)

theorem rebind_execute {s : Schema} (fields : s.fields = [("n",.int)]) (q n : Int) (d : Nat) :
    execute s (d+4) (receiver "n" n) (rebind q) useX =
      ((rebindOutcome q n).1.map (row "n"),(rebindOutcome q n).2) := by
  have first := outer_value s n d
  have name : one (Witness.path "x" 122) = some "x" := rfl
  have next : one (Witness.path "x" 149) = some "x" := rfl
  simp only [execute,rebind,firstLet,statements,bindLocal,name,next,Option.mapM_none,
    Option.bind_eq_bind,Option.bind_some,pure,first,rebindOutcome]
  cases (i64 (n+1) && i64 (n+1+1)) <;> simp [increment_value s _ _ q (d+2)]
  unfold checked
  cases i64 q <;> cases i64 (n+1+1+q) <;> simp [return_value (d+2) fields]

theorem rebind_source {req : InputFile} (v : Valid (graphAt req (rebind q) useX) req.key src) (n : Int) :
    successors src (row "n" n) =
      ((rebindOutcome q n).1.map (row "n"), (rebindOutcome q n).2) := by
  rw [selected_execute v]
  exact rebind_execute (Witness.select_methods (template v)).fields q n 12

theorem rebind_outcomes {req : InputFile} (v : Valid (graphAt req (rebind q) useX) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req (rebind q) useX) src rebindWrites t ∧ ∀ n,
      t.model.M.evA (targetEnv n) t.model.M.next =
        ((rebindOutcome q n).1.map TypedTLA.Val.int,(rebindOutcome q n).2) := by
  obtain ⟨t,c⟩ := (rebind_trace q).accepted v
  exact ⟨t,c,fun n => c.outcome (rebind_source v n)⟩

theorem sibling_execute {s : Schema} (fields : s.fields = [("n",.int)])
    (ss : List SStmt) (n : Int) :
    execute s 16 (receiver "n" n) [] (withSiblings ss) =
      combine (execute s 14 (receiver "n" n) ss useX) ([1,2,1].map (row "n"),false) := by
  let arm := action s true 15 (receiver "n" n)
  change combine (execute s 14 (receiver "n" n) ss useX)
    (combine (arm (result 185 1)) (combine (arm (result 200 2))
      (combine (arm (result 215 1)) ([],false)))) = _
  have lit (lo : Nat) (i : Int) (ok : checked i = some (.scalar (.int i))) :
      arm (result lo i) = ([row "n" i],false) := by
    unfold arm result Witness.ret
    rw [action] <;> try solve | simp
    change (match buildRecord s (value s true 14) (receiver "n" n)
        [(Witness.ident "n" (lo+4), some (.mk (.int i) ⟨lo+7,lo+8⟩))] with
      | some (.state r) => ([r],false)
      | _ => ([],true)) = _
    unfold buildRecord
    rw [fields]
    have val : value s true 14 (receiver "n" n) (some .int)
        (.mk (.int i) ⟨lo+7,lo+8⟩) = some (.scalar (.int i)) := ok
    simp [val,Witness.ident,row]
  rw [lit 185 1 rfl,lit 200 2 rfl,lit 215 1 rfl]
  rfl

/-- Later alternatives are evaluated even if either initializer fails. -/
theorem rebind_choice_source {req : InputFile} (v : Valid (graphAt req [] (withSiblings (rebind q))) req.key src)
    (n : Int) :
    successors src (row "n" n) =
      (((rebindOutcome q n).1 ++ [1,2,1]).map (row "n"), (rebindOutcome q n).2) := by
  have fields := (Witness.select_methods (template v)).fields
  rw [selected_execute v]
  rw [sibling_execute fields,rebind_execute fields q n 10]
  simp [combine]

theorem rebind_choice_outcomes {req : InputFile} (v : Valid (graphAt req [] (withSiblings (rebind q))) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req [] (withSiblings (rebind q))) src (siblings ++ rebindWrites) t ∧ ∀ n,
      t.model.M.evA (targetEnv n) t.model.M.next =
        (((rebindOutcome q n).1 ++ [1,2,1]).map TypedTLA.Val.int,(rebindOutcome q n).2) := by
  obtain ⟨t,c⟩ := (rebind_choice_trace q).accepted v
  exact ⟨t,c,fun n => c.outcome (rebind_choice_source v n)⟩

/-- Removing the previous x leaves the initializer without a binding.
The independent validity boundary rejects that program. -/
theorem rebind_requires_old : ¬ Valid (graph (rebind 1).tail useX) "demo" src := by
  have absent : bounded (graph (rebind 1).tail useX) "demo" = none := by decide +kernel
  rw [← bounded_iff,absent]
  simp

/-- At MAX-2 the incoming x is MAX. Only the second initializer
overflows. Returning the old x instead would also change the result at 7. -/
theorem rebind_control :
    ∃ src t, Valid (graph (rebind 1) useX) "demo" src ∧
      Corresponds (graph (rebind 1) useX) src rebindWrites t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 10],false) ∧
      t.model.M.evA (targetEnv 9223372036854775804) t.model.M.next =
        ([.int 9223372036854775807],false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next = ([],true) ∧
      t.model.M.evA (targetEnv 9223372036854775806) t.model.M.next = ([],true) ∧
      t.model.M.evA (targetEnv 9223372036854775807) t.model.M.next = ([],true) ∧
      ¬ Same "n" (successors src (row "n" 7)) ([.int 9],false) := by
  have valid : ∃ src, Valid (graph (rebind 1) useX) "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,c,out⟩ := rebind_outcomes v
  refine ⟨src,t,v,c,out _,out _,out _,out _,out _,?_⟩
  rw [rebind_source v]
  change ¬ Same "n" ([row "n" 10],false) _
  rintro ⟨ns,rows,values,_⟩
  have eq : [9] = ns := (List.map_inj_right (f := TypedTLA.Val.int) (by simp)).mp values
  subst ns
  simp [row] at rows

theorem rebind_choice_control :
    ∃ src t, Valid (graph [] (withSiblings (rebind 1))) "demo" src ∧
      Corresponds (graph [] (withSiblings (rebind 1))) src (siblings ++ rebindWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 10,.int 1,.int 2,.int 1],false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        ([.int 1,.int 2,.int 1],true) ∧
      expansion (successors src (row "n" 9223372036854775805)) = none ∧
      ¬ Same "n" (successors src (row "n" 9223372036854775805))
        ([.int 1,.int 2,.int 1],false) := by
  have valid : ∃ src, Valid (graph [] (withSiblings (rebind 1))) "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,c,out⟩ := rebind_choice_outcomes v
  refine ⟨src,t,v,c,out _,out _,?_,?_⟩
  · rw [rebind_choice_source v]; rfl
  · rw [rebind_choice_source v]
    exact fun ⟨_,_,_,err⟩ => Bool.noConfusion (show true = false from err)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
