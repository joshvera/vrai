import Pipeline.Surface.Tr.Preservation.ReturnControl

/-!
# Experimental #249, guarded actions under a variable number of choices

The list of spans runs from the outside in. Each extra choice has one
child. The innermost choice has heterogeneous children and the outermost
one may have siblings. No checker or translator enters the source syntax.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail

def enclose (p : Span) (ps : List Span) (es : List SExpr) : SExpr :=
  match ps with
  | [] => anyAt p es
  | q::qs => anyAt p [enclose q qs es]

/-- The remaining source depth is exact. The size bound on the first
child gives at least four levels there, so the caller can reduce the
syntax scan even when the number of enclosing choices is unknown.
Unwinding restores the incoming scope and writes the outer siblings last. -/
theorem Supported.enclosed {s env j d p ps a as}
    (input : InputIn s env j d (enclose p ps (a::as))) (depth : 15 ≤ d+j) :
    ∃ k, d = ps.length + 1 + (k+4) ∧
      ∀ {u inner legacy es w room}, Supported s false env (k+4) (a::as) u inner →
        Supported s legacy env d es w room →
        ∃ bounds, Supported s legacy env d (enclose p ps (a::as) :: es) (u.thenWrite w) bounds := by
  induction ps generalizing j d p with
  | nil =>
    cases d with
    | zero => obtain ⟨_,run,_⟩ := input; contradiction
    | succ d =>
      rw [enclose] at input
      obtain ⟨_,_,bound⟩ := input.children.2.2 a (.head _)
      obtain ⟨k,rfl⟩ : ∃ k, d = k+4 := ⟨d-4,by omega⟩
      exact ⟨k,by simp only [List.length_nil]; omega,fun children rest => ⟨_,.fork p children rest⟩⟩
  | cons q qs ih =>
    cases d with
    | zero => obtain ⟨_,run,_⟩ := input; contradiction
    | succ d =>
      rw [enclose] at input
      obtain ⟨k,len,lift⟩ := ih (input.children.2.2 _ (.head _)) (by omega)
      refine ⟨k,by simp only [List.length_cons]; omega,?_⟩
      intro u inner legacy es w room children rest
      obtain ⟨_,branch⟩ := lift (legacy := false) children .nil
      exact ⟨_,.fork p branch rest⟩

/-- All fields are conclusions. In particular the body uses the actual
checker state after the predicate and request writes. -/
structure ChoiceDerivation (es : List SExpr) (src : Source) (w : Writes) (req : InputFile := .demo) : Prop where
  arms : Arms 143 es w
  trace : Trace [lexicalLet] (choiceOf es) (w.types ++ sumWrites) w.names
  body : ∃ st id, Front.run (modelFor req es) req.key = .ok st ∧ st.stateTy = some (.def_ id) ∧
    Witness.Action.Layout id (Capture.stepCx st) ∧ Recorded id st (w.types ++ sumWrites) ∧
    Mixed.Names (Capture.stepCx st) w.names ∧ Dispatch st ∧
    Preservation.Body id "n" (Capture.stepCx st) Γ 16 1000 [lexicalLet] (choiceOf es)
  resolved : Resolved (name := req.key) (modelFor req es) src (w.types ++ sumWrites) w.names

theorem Supported.realize {req : InputFile} {src es w room}
    (tree : Supported src.layout true [("x",.int),("self",.state)] 15 es w room)
    (v : Valid (modelFor req es) req.key src) : ChoiceDerivation (req := req) es src w := by
  obtain ⟨_,arms,_,_,step⟩ := tree.trace v
  obtain ⟨st,id,front,state,layout,reads,_,_,_,dispatch,names,_⟩ := step.front v
  exact ⟨arms rfl,step,⟨st,id,front,state,layout,reads,names,dispatch,
      step.form reads.1 dispatch names⟩,
    ⟨⟨st,front,names⟩,step.accepted v⟩⟩

/-- The outer siblings and the innermost children have independent
syntax scans. The latter uses the residual depth from the source walk. -/
private theorem enclose_root {req : InputFile} {src p ps a as es}
    (v : Valid (modelFor req (enclose p ps (a::as) :: es)) req.key src) :
    ∃ k, 15 = ps.length + 1 + (k+4) ∧ ∀ {u inner w room},
      choiceTrace false [("x",.int),("self",.state)] (k+4) (a::as) = some (u,inner) →
      choiceTrace true [("x",.int),("self",.state)] 15 es = some (w,room) →
      ChoiceDerivation (req := req) (enclose p ps (a::as) :: es) src (u.thenWrite w) := by
  have input : InputIn src.layout [("x",.int),("self",.state)] 0 15 (enclose p ps (a::as)) :=
    (inputs v).2.2.2 _ (.head _)
  obtain ⟨k,len,lift⟩ := Supported.enclosed input (by decide)
  refine ⟨k,len,?_⟩
  intro u inner w room children rest
  obtain ⟨_,tree⟩ := lift (.ofSyntax children) (.ofSyntax rest)
  exact tree.realize v

private def below (x : String) (lo : Nat) (limit : Int) : SStmt :=
  .require (.mk (.binary .lt (Witness.ref x lo) (.mk (.int limit) ⟨lo+1,lo+2⟩)) ⟨lo,lo+2⟩) ⟨lo,lo+2⟩

/-- Copy x before the first guard. The second guard reads the shifted
x and can disable the last strict initializer before it overflows. -/
def guardedShifts (lo : Nat) (first delta second bump : Int) :=
  [setInt "y" lo (lo+2) (Witness.ref "x" (lo+1)),below "y" (lo+2) first,
   Levels.shadow (lo+4) delta,below "x" (lo+7) second,Levels.shadow (lo+11) bump]

/-- The guarded child inherits a shifted x. Its nearest sibling sees
that shift, but the two siblings outside the block do not. -/
def directAt (ps : List Span) (first delta second bump : Int) :=
  [enclose ⟨143,212⟩ ps [nestedAt 150 (guardedShifts 154 first delta second bump) [1],readX 198],readX 213]

/-- A literal and a local precede the block. The final sibling must
restore the same x as the earlier local, even on failure. -/
def lateAt (ps : List Span) (first delta second bump : Int) :=
  [enclose ⟨143,229⟩ ps [result 149 14,readX 159,
    blockAt ⟨188,213⟩ (guardedShifts 188 first delta second bump,readX 202),readX 213]]

theorem direct_guarded_at {req : InputFile} {ps first delta second bump src}
    (v : Valid (modelFor req (directAt ps first delta second bump)) req.key src) :
    ∃ w, ChoiceDerivation (req := req) (directAt ps first delta second bump) src w ∧ w.names =
      [(⟨220,221⟩,"x"),(⟨205,206⟩,"x"),(⟨192,193⟩,"x"),(⟨175,176⟩,"x"),
        (⟨166,167⟩,"x"),(⟨161,162⟩,"x"),(⟨159,160⟩,"x"),(⟨156,157⟩,"y"),
        (⟨155,156⟩,"x"),(⟨151,152⟩,"x")] := by
  obtain ⟨_,_,derive⟩ := enclose_root v
  exact ⟨_,derive rfl rfl,rfl⟩

theorem late_sites_at {req : InputFile} {ps first delta second bump src}
    (v : Valid (modelFor req (lateAt ps first delta second bump)) req.key src) :
    ∃ w, ChoiceDerivation (req := req) (lateAt ps first delta second bump) src w ∧ w.names =
      [(⟨220,221⟩,"x"),(⟨209,210⟩,"x"),(⟨200,201⟩,"x"),(⟨195,196⟩,"x"),
        (⟨193,194⟩,"x"),(⟨190,191⟩,"y"),(⟨189,190⟩,"x"),(⟨166,167⟩,"x")] := by
  obtain ⟨_,_,derive⟩ := enclose_root v
  exact ⟨_,derive rfl rfl,rfl⟩

/-- Shorter enclosures than the full-depth examples. At both sites the
second guard compares 5 with the limit. Changing only that limit exposes
the overflow without losing or reordering any surviving sibling. -/
theorem enclosed_guard_control :
    let direct := fun limit => model (directAt [] 5 1 limit 9223372036854775804)
    let late := fun limit => model (lateAt [⟨144,228⟩] 5 1 limit 9223372036854775804)
    observed (direct 5) 1 ([4,3,3].map (row "n"),false) ∧
    observed (direct 6) 1 ([4,3,3].map (row "n"),true) ∧
    observed (late 5) 2 ([14,4,4].map (row "n"),false) ∧
    observed (late 6) 2 ([14,4,4].map (row "n"),true) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals rw [observed_iff]; decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
