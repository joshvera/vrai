import Pipeline.Surface.Tr.Preservation.Sequence

/-!
# Experimental #249, a nested action sequence and a sibling reading outer x

The first alternative inherits x and may shadow it repeatedly. Its writes
survive the scope exit, but the second alternative sees the original x.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface LocalTail

-- Leave one byte before the first arm, as required by Syntax.ordered.
def lexicalLet : SStmt :=
  .let_ (.mk (.path (Witness.path "x" 122)) ⟨122,123⟩) none outerSum ⟨118,142⟩

def outerRead := Witness.ret 185 195 (Witness.ref "x" 192)
def outerNames : LocalWrites := [(⟨192,193⟩,"x")]

def lexicalChoice (ss : List SStmt) : SExpr :=
  .mk (.any [] (.arms [.mk (.block (.mk ss useX ⟨143,181⟩)) ⟨143,181⟩,outerRead])) ⟨142,230⟩

def lexicalGraph (ss : List SStmt) := graph [lexicalLet] (lexicalChoice ss)

variable {s : Schema} {ss : List SStmt} {w : Writes} {src : Source}

/-- Descend through the actual let, choice and first arm in the independent
size check. The loop starts with the outer x and no inner declarations. -/
theorem lexical_input (input : SmallBlock s 16 [lexicalLet] (lexicalChoice ss) ⟨112,233⟩) :
    ∃ (f : BlockStep) (final : Env × List Size), LetStep s 14 f ∧
      forIn ss ([("x",SortTy.int),("self",.state)],[]) f = some final ∧
      ∀ z ∈ final.2, z.depth < 14 := by
  obtain ⟨_,run,depth⟩ := input
  simp only [block,lexicalLet,List.forIn_cons,List.forIn_nil,Option.mapM_none,
    Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,⟨_,⟨_,name,_,rfl,a,init,_,_,rfl⟩,rest⟩,r,arms,rfl⟩ := run
  cases name
  cases rest
  rw [(sum_input (Or.inl rfl) (l := firstSum) init).1] at arms
  unfold lexicalChoice at arms
  rw [expr] at arms
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at arms
  obtain ⟨_,_,sizes,branches,rfl⟩ := arms
  obtain ⟨_,first,small⟩ := sized_member branches _ (.head _)
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at first
  obtain ⟨_,inner,_,_,rfl⟩ := first
  rw [expr] at inner
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at inner
  obtain ⟨v,hit,rfl⟩ := inner
  have b := child_depth (x := v.size) (.head [])
  change (node [v.size]).depth < (node sizes).depth at small
  have c := child_depth (x := node sizes) (.head [node [leaf,a.size]])
  change (node [node sizes,node [leaf,a.size]]).depth ≤ 16 at depth
  have limit : v.size.depth ≤ 14 := by omega
  simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
  obtain ⟨final,loop,t,_,rfl⟩ := hit
  refine ⟨_,final,?_,loop,?_⟩
  · intro x p pat stmt e env sizes out step
    simp only [one,Option.mapM_none,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq] at step
    obtain ⟨_,⟨_,short,rfl⟩,_,rfl,u,check,_,_,rfl⟩ := step
    refine ⟨?_,u,check,rfl⟩
    simp only [one,Option.bind_eq_bind,short,Option.bind_some,pure]
  · intro z mem
    exact Nat.lt_of_lt_of_le (child_depth (x := z) (.tail t.size mem)) limit

namespace Recording
open _root_.Surface.Check
open IntLet (inScope)
open Mixed (write save)

variable {h : Header} {id d : Nat} {st : St} {ps : TypeWrites} {xs : LocalWrites}

/-- Both alternatives begin with the same outer stack. The second reads
through the empty choice frame after all the first arm's writes. -/
theorem Framed.choice (inner : Framed d [("x",.int)] ss ps xs)
    (a : Slots s h id st (returned 185 ++ ps))
    (live : Nested.Available ["x"] [] st) :
    (stepAt (d+31) (lexicalChoice ss) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (returned 185 ++ ps) (outerNames ++ xs)) := by
  let key := headerKey h
  let start := inScope [] st
  let mid := write id key start ps xs
  obtain ⟨before,after⟩ := a.pushScope.split
  have first : (stepBranchAt (d+30)
      (.mk (.block (.mk ss useX ⟨143,181⟩)) ⟨143,181⟩) (.def_ id)).run start =
      .ok ((),mid) := by
    rw [stepBranchAt]
    exact inner.block _ before live.enter
  have later : Slots s h id mid (returned 185) := by
    unfold mid
    rw [← Mixed.commute]
    exact after.afterNames xs
  have see : (mid.body.scopes.findSome? fun sc => sc.lookup "x") = some (.int,.none) := by
    unfold mid write
    rw [(Mixed.frame _ _ _ _).2.2.2.2,(Mixed.local_frame _ _ _).2.2.1]
    exact live "x" (.head _)
  have second : (stepBranchAt (d+30) outerRead (.def_ id)).run mid =
      .ok ((),write id key mid (returned 185) outerNames) := by
    rw [stepBranchAt]
    exact return_local (d+20) 185 see later
  have empty : (bindersAt (d+30) [] false).run start = .ok (([],[]),start) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  have frame : write id key mid (returned 185) outerNames =
      inScope [] (write id key st (returned 185 ++ ps) (outerNames ++ xs)) := by
    rw [← write_scope,Mixed.write_append]
  rw [stepAt]
  simp only [lexicalChoice,Expr.k]
  rw [arm_scope]
  unfold start inScope at first empty
  simp only [StateT.run_bind,empty,ok_bind,List.forIn_cons,List.forIn_nil,first,second,
    StateT.run_pure,pure_bind,frame]
  rfl

theorem Framed.outer (inner : Framed d [("x",.int)] ss ps xs)
    (a : Slots s h id st ((returned 185 ++ ps) ++ sumWrites))
    (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+32) (.mk [lexicalLet] (lexicalChoice ss) ⟨112,233⟩) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st ((returned 185 ++ ps) ++ sumWrites) (outerNames ++ xs)) := by
  obtain ⟨before,after⟩ := a.split
  have first : (stepStmtAt (d+31) lexicalLet).run (inScope [] st) =
      .ok ((),inScope [("x",.int,.none)] (save id (headerKey h) st sumWrites)) :=
    bind_int (Witness.ident "x" 122) ⟨122,123⟩ ⟨122,123⟩ ⟨118,142⟩ [] (d+27)
      sum_shape (sum_run self a.fields) before (by omega)
  have last := inner.choice (after.withFrame [("x",.int,.none)]) (by
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    rfl)
  rw [write_scope] at last
  rw [show outerNames ++ xs = (outerNames ++ xs) ++ [] by simp,Mixed.write_append]
  rw [stepBlockAt,arm_scope]
  unfold inScope at first last
  simp only [List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_pure,first,ok_bind,pure_bind,last]
  rfl

end Recording

/-- The inner body may extend the incoming visible scope many times.
Both arms translate in the environment after just the outer let. -/
theorem Suffix.lexical {ps xs id st m}
    (seq : Suffix m 14 994 [("x",.int)] ss ps xs)
    (hits : Mixed.Reads id (Capture.stepCx st) ((returned 185 ++ ps) ++ sumWrites))
    (dispatch : Dispatch st) (names : Mixed.Names (Capture.stepCx st) (outerNames ++ xs)) :
    Preservation.Body id "n" (Capture.stepCx st) Γ 16 1000 [lexicalLet] (lexicalChoice ss) := by
  obtain ⟨both,first⟩ := List.forall_mem_append.mp hits
  obtain ⟨later,inner⟩ := List.forall_mem_append.mp both
  obtain ⟨outer,uses⟩ := List.forall_mem_append.mp names
  obtain ⟨_,sum⟩ := sum_form 12 988 (id := id) (first (⟨128,132⟩,.state)
    (by simp [sumWrites,flatWrites])) dispatch
  have empty : Visible [] (Capture.stepCx st) Γ := by simp [Visible]
  refine .bind (Witness.ident "x" 122) _ _ _ rfl (by decide)
    (by change "step.x" ≠ "self"; decide) sum (.any _ _ ?_)
  intro arm mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact .block _ _ (seq.form (empty.push "x") rfl inner dispatch uses)
  · refine .ret _ _ rfl (later _ (.head _))
      (.read (Witness.ident "x" 192) ?_ rfl rfl)
    exact outer _ (.head _)

theorem lexical_trace (syntaxOK : Series ss 143 w)
    (v : Valid (lexicalGraph ss) "demo" src) :
    Trace [lexicalLet] (lexicalChoice ss) ((returned 185 ++ w.types) ++ sumWrites)
      (outerNames ++ w.names) := by
  obtain ⟨enums,input⟩ := step_size v
  obtain ⟨f,final,step,loop,depth⟩ := lexical_input input
  obtain ⟨_,fits,seq,frames⟩ := syntaxOK.framed (m := 99968) (k := 994)
    enums step Aligned.start loop depth (by decide) (by decide) (by decide) (by decide) (by decide)
  have initial : Mixed.Range ⟨89,143⟩ sumWrites := by
    constructor <;> simp [sumWrites,flatWrites,Mixed.Distinct,List.pairwise_cons,
      Syntax.Inside,Span.mk.injEq]
  have last : Fits ⟨185,195⟩ ⟨returned 185,outerNames⟩ := by
    constructor <;> constructor <;> simp [returned,outerNames,Syntax.Inside,Mixed.Distinct]
  have both : Mixed.Range ⟨143,233⟩ (returned 185 ++ w.types) :=
    (Mixed.join .number fits.1 last.1 (by unfold Syntax.Inside; decide)
      (by unfold Syntax.Inside; decide) (by decide)).2
  exact ⟨(Mixed.join .number initial both (by unfold Syntax.Inside; decide)
      (by unfold Syntax.Inside; decide) (by decide)).2,
    (Mixed.local_join (by unfold Syntax.Inside; decide) (by unfold Syntax.Inside; decide)
      (by decide) fits.2 last.2).1,
    fun a => frames.outer a rfl,fun hits dispatch names => seq.lexical hits dispatch names⟩

theorem lexical_accepted (syntaxOK : Series ss 143 w)
    (v : Valid (lexicalGraph ss) "demo" src) :
    Resolved (lexicalGraph ss) src ((returned 185 ++ w.types) ++ sumWrites) (outerNames ++ w.names) :=
  (lexical_trace syntaxOK v).resolved v

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
