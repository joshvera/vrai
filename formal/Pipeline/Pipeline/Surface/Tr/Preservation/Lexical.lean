import Pipeline.Surface.Tr.Preservation.Branch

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

def lexicalGraphFor (req : InputFile) (ss : List SStmt) := graphAt req [lexicalLet] (lexicalChoice ss)
def lexicalGraph (ss : List SStmt) := lexicalGraphFor .demo ss

variable {s : Schema} {ss : List SStmt} {w : Writes} {src : Source}

/-- A single independent block check supplies both statement rules,
including when the return is under a shadowing outer scope. -/
theorem statement_loop_tail {tail d env p v}
    (hit : block s true (expr s true d) env true (some .state) (.mk ss tail p) = some v) :
    ∃ (f : BlockStep) (final : Env × List Size), LetStep s d f ∧
      (∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
        ∃ t, expr s true d env false (some .bool) e = some t ∧
          out = .yield (env,node [t.size] :: sizes)) ∧
      forIn ss (env,[]) f = some final ∧ (∀ z ∈ final.2, z.depth < v.size.depth) ∧
      ∃ t, expr s true d final.1 true (some .state) tail = some t ∧ t.size.depth < v.size.depth := by
  simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
  obtain ⟨final,loop,t,ret,rfl⟩ := hit
  refine ⟨_,final,?_,?_,loop,?_,t,ret,child_depth (x := t.size) (.head final.2)⟩
  · intro x p pat stmt e env sizes out step
    simp only [one,Option.mapM_none,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq] at step
    obtain ⟨_,⟨_,short,rfl⟩,_,rfl,u,check,_,_,rfl⟩ := step
    refine ⟨?_,u,check,rfl⟩
    simp only [one,Option.bind_eq_bind,short,Option.bind_some,pure]
  · intro e stmt env sizes res step
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at step
    obtain ⟨_,_,u,check,_,_,rfl⟩ := step
    exact ⟨u,check,rfl⟩
  · intro z mem
    exact child_depth (x := z) (.tail t.size mem)

theorem statement_loop_at {pos d env p v}
    (hit : block s true (expr s true d) env true (some .state) (.mk ss (readX pos) p) = some v) :
    2 ≤ v.size.depth ∧ ∃ (f : BlockStep) (final : Env × List Size), LetStep s d f ∧
      (∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
        ∃ t, expr s true d env false (some .bool) e = some t ∧
          out = .yield (env,node [t.size] :: sizes)) ∧
      forIn ss (env,[]) f = some final ∧ ∀ z ∈ final.2, z.depth < v.size.depth := by
  obtain ⟨f,final,step,req,loop,limit,t,ret,child⟩ := statement_loop_tail hit
  refine ⟨?_,f,final,step,req,loop,limit⟩
  suffices 1 ≤ t.size.depth from Nat.lt_of_le_of_lt this child
  cases d with
  | zero => contradiction
  | succ d =>
    unfold readX Witness.ret at ret
    rw [expr] at ret
    simp only [record,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ret
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := ret
    exact Nat.le_add_right _ _

theorem statement_loop {d env p v}
    (hit : block s true (expr s true d) env true (some .state) (.mk ss useX p) = some v) :
    2 ≤ v.size.depth ∧ ∃ (f : BlockStep) (final : Env × List Size), LetStep s d f ∧
      (∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
        ∃ t, expr s true d env false (some .bool) e = some t ∧
          out = .yield (env,node [t.size] :: sizes)) ∧
      forIn ss (env,[]) f = some final ∧ ∀ z ∈ final.2, z.depth < v.size.depth :=
  statement_loop_at (pos := 168) hit

theorem series_loop {d env p v}
    (hit : block s true (expr s true d) env true (some .state) (.mk ss useX p) = some v) :
    2 ≤ v.size.depth ∧ ∃ (f : BlockStep) (final : Env × List Size), LetStep s d f ∧
      forIn ss (env,[]) f = some final ∧ ∀ z ∈ final.2, z.depth < v.size.depth := by
  obtain ⟨size,f,final,step,_,loop,limit⟩ := statement_loop hit
  exact ⟨size,f,final,step,loop,limit⟩

/-- Descend through the actual let, choice and first arm in the independent
size check. The loop starts with the outer x and no inner declarations. -/
theorem lexical_input (input : SmallBlock s 16 [lexicalLet] (lexicalChoice ss) ⟨112,233⟩) :
    ∃ (f : BlockStep) (final : Env × List Size), LetStep s 14 f ∧
      forIn ss ([("x",SortTy.int),("self",.state)],[]) f = some final ∧
      ∀ z ∈ final.2, z.depth < 14 := by
  obtain ⟨_,run,depth⟩ := input
  obtain ⟨_,hit,small⟩ := branch_input (d := 14) (l := firstSum) (binder := 122)
    (ss := ss) (e := useX) (lo := 185) (p := ⟨143,181⟩) run
  obtain ⟨_,f,final,step,loop,limit⟩ := series_loop hit
  exact ⟨f,final,step,loop,fun z mem => Nat.lt_of_lt_of_le (limit z mem) (by omega)⟩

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
  exact branch_run (ss := ss) (e := useX) (p := ⟨143,181⟩) (lo := 185) (sp := ⟨142,230⟩)
    (fun b seen => inner.block _ b seen) a live

theorem outer_run {tail : SExpr}
    (run : ∀ {t}, Slots s h id t ps → Nested.Available ["x"] [] t →
      (stepAt (d+31) tail (.def_ id)).run t = .ok ((),write id (headerKey h) t ps xs))
    (a : Slots s h id st (ps ++ sumWrites)) (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+32) (.mk [lexicalLet] tail ⟨112,233⟩) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (ps ++ sumWrites) xs) := by
  obtain ⟨before,after⟩ := a.split
  have first : (stepStmtAt (d+31) lexicalLet).run (inScope [] st) =
      .ok ((),inScope [("x",.int,.none)] (save id (headerKey h) st sumWrites)) :=
    bind_int (Witness.ident "x" 122) ⟨122,123⟩ ⟨122,123⟩ ⟨118,142⟩ [] (d+27)
      sum_shape (sum_run self a.fields) before (by omega)
  have last := run (after.withFrame [("x",.int,.none)]) (by
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    rfl)
  rw [write_scope] at last
  rw [show xs = xs ++ [] by simp,Mixed.write_append]
  rw [stepBlockAt,arm_scope]
  unfold inScope at first last
  simp only [List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_pure,first,ok_bind,pure_bind,last]
  rfl

theorem Framed.outer (inner : Framed d [("x",.int)] ss ps xs)
    (a : Slots s h id st ((returned 185 ++ ps) ++ sumWrites))
    (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+32) (.mk [lexicalLet] (lexicalChoice ss) ⟨112,233⟩) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st ((returned 185 ++ ps) ++ sumWrites) (outerNames ++ xs)) := by
  exact outer_run (ps := returned 185 ++ ps) (d := d) (fun b live => inner.choice b live) a self

end Recording

/-- The inner body may extend the incoming visible scope many times.
Both arms translate in the environment after just the outer let. -/
theorem Suffix.lexical {ps xs id st m}
    (seq : Suffix m 14 994 [("x",.int)] ss ps xs)
    (hits : Mixed.Reads id (Capture.stepCx st) ((returned 185 ++ ps) ++ sumWrites))
    (dispatch : Dispatch st) (names : Mixed.Names (Capture.stepCx st) (outerNames ++ xs)) :
    Preservation.Body id "n" (Capture.stepCx st) Γ 16 1000 [lexicalLet] (lexicalChoice ss) := by
  obtain ⟨both,first⟩ := List.forall_mem_append.mp hits
  obtain ⟨_,sum⟩ := sum_form 12 988 (id := id) (first (⟨128,132⟩,.state)
    (by simp [sumWrites,flatWrites])) dispatch
  have empty : Visible [] (Capture.stepCx st) Γ := by simp [Visible]
  refine .bind (Witness.ident "x" 122) _ _ _ rfl (by decide)
    (by change "step.x" ≠ "self"; decide) sum ?_
  exact branch_form (d := 13) (k := 988) (ss := ss) (e := useX) (p := ⟨143,181⟩)
    (sp := ⟨142,230⟩) (lo := 185) (empty.push "x") both names
    (fun inner uses => seq.form (empty.push "x") rfl inner dispatch uses)

theorem lexical_trace {req : InputFile} (syntaxOK : Series ss 143 w)
    (v : Valid (lexicalGraphFor req ss) req.key src) :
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

theorem lexical_accepted {req : InputFile} (syntaxOK : Series ss 143 w)
    (v : Valid (lexicalGraphFor req ss) req.key src) :
    Resolved (name := req.key) (lexicalGraphFor req ss) src ((returned 185 ++ w.types) ++ sumWrites) (outerNames ++ w.names) :=
  (lexical_trace syntaxOK v).resolved v

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
