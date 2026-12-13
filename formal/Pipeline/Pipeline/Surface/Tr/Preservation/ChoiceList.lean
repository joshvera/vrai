import Pipeline.Surface.Tr.Preservation.ChoiceArm

/-!
# Experimental #249, ordered heterogeneous alternatives

Compose checker effects in visit order, retaining the enclosing scope
after each alternative. Translate every arm against the same pre-choice
environment using the final tables. Body.any handles ordered concatenation
and error accumulation, including repeated states.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail
open Mixed (write)
open IntLet (inScope)

def visitArms (id : Nat) (es : List SExpr) : Check.M Unit := do
  for e in es do Check.stepBranchAt (99968+30) e (.def_ id)

structure CheckedList (lo : Nat) (es : List SExpr) (w : Writes) : Prop where
  fit : Fits ⟨lo,233⟩ w
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available ["x"] [] st →
    (visitArms id es).run st = .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    ∀ e ∈ es, Preservation.Body id "n" cx Δ 15 996 [] e

variable {lo : Nat} {es : List SExpr} {w : Writes} {s : Schema}

theorem CheckedList.cons {e u} (first : Checked e u) (placed : Syntax.Inside ⟨lo,230⟩ e.sp)
    (rest : CheckedList e.sp.hi es w) : CheckedList lo (e::es) (u.thenWrite w) := by
  constructor
  · have left : Syntax.Inside ⟨lo,233⟩ e.sp :=
      Syntax.Inside.trans (by unfold Syntax.Inside at placed ⊢; dsimp at placed ⊢; omega) placed
    have right : Syntax.Inside ⟨lo,233⟩ ⟨e.sp.hi,233⟩ := by
      unfold Syntax.Inside at placed ⊢
      dsimp at placed ⊢
      omega
    exact ⟨(Mixed.join .number first.fit.1 rest.fit.1 left right (Nat.le_refl _)).2,
      (Mixed.local_join left right (Nat.le_refl _) first.fit.2 rest.fit.2).1⟩
  · intro s h id st a live
    obtain ⟨before,after⟩ := Recording.Slots.split (ps := u.types) (qs := w.types) a
    have head := first.run before live
    have next := after.afterNames u.names
    rw [Mixed.commute] at next
    have tail := rest.run next (by
      unfold Nested.Available write
      rw [(Mixed.frame _ _ _ _).2.2.2.2,(Mixed.local_frame _ _ _).2.2.1]
      exact live)
    simp only [Writes.thenWrite]
    rw [Mixed.write_append]
    unfold visitArms at tail ⊢
    simp only [List.forIn_cons,StateT.run_bind,head,Recording.ok_bind]
    exact tail
  · intro id cx Δ visible fn hits dispatch names a mem
    simp only [Writes.thenWrite] at hits names
    obtain ⟨later,earlier⟩ := List.forall_mem_append.mp hits
    obtain ⟨right,left⟩ := List.forall_mem_append.mp names
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first.form visible fn earlier dispatch left
    · exact rest.form visible fn later dispatch right a mem

theorem Arms.checked (shape : Arms lo es w) (enums : s.enums = [("E",["A","B"])])
    (lower : 143 ≤ lo) (inputs : ∀ e ∈ es, Input s e) : CheckedList lo es w := by
  induction shape with
  | nil =>
    refine ⟨⟨⟨by simp,by simp [Mixed.Distinct]⟩,by simp [Mixed.LocalRange]⟩,?_,?_⟩
    · intro s h id st a live
      simp only [visitArms,List.forIn_nil,Check.M]
      rfl
    · intro id cx Δ vis fn hits dispatch names e mem
      contradiction
  | cons arm placed _ ih =>
    have inside := Syntax.Inside.trans (a := ⟨143,230⟩) (by
      unfold Syntax.Inside at placed ⊢
      dsimp at placed ⊢
      omega) placed
    exact CheckedList.cons (arm.checked enums inside (inputs _ (.head _))) placed
      (ih (by unfold Syntax.Inside at placed; dsimp at placed; omega)
        (fun e mem => inputs e (.tail _ mem)))

open _root_.Surface.Check in
theorem CheckedList.choice {h id st} (all : CheckedList lo es w)
    (a : Recording.Slots s h id st w.types) (live : Nested.Available ["x"] [] st) :
    (stepAt (99968+31) (choiceOf es) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  have run := all.run a.pushScope live.enter
  rw [Recording.write_scope] at run
  have empty : (bindersAt (99968+30) [] false).run (inScope [] st) =
      .ok (([],[]),inScope [] st) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  rw [stepAt]
  simp only [choiceOf,Expr.k]
  rw [arm_scope]
  unfold visitArms at run
  unfold inScope at run empty
  simp only [StateT.run_bind] at run
  simp only [StateT.run_bind,empty,Recording.ok_bind]
  rw [run]
  rfl

theorem CheckedList.trace (all : CheckedList 143 es w) :
    Trace [lexicalLet] (choiceOf es) (w.types ++ sumWrites) w.names := by
  have initial : Mixed.Range ⟨89,143⟩ sumWrites := by
    constructor <;> simp [sumWrites,flatWrites,Mixed.Distinct,List.pairwise_cons,
      Syntax.Inside,Span.mk.injEq]
  refine ⟨(Mixed.join .number initial all.fit.1 (by unfold Syntax.Inside; decide)
      (by unfold Syntax.Inside; decide) (by decide)).2,
    ⟨fun x mem => Syntax.Inside.trans (b := ⟨143,233⟩) (by unfold Syntax.Inside; decide)
      (all.fit.2.1 x mem),all.fit.2.2⟩,?_,?_⟩
  · intro s id st a
    exact Recording.outer_run (d := 99968) (fun slots live => all.choice slots live) a rfl
  · intro id st hits dispatch names
    obtain ⟨both,first⟩ := List.forall_mem_append.mp hits
    obtain ⟨_,sum⟩ := sum_form 12 988 (id := id) (first (⟨128,132⟩,.state)
      (by simp [sumWrites,flatWrites])) dispatch
    have empty : Visible [] (Capture.stepCx st) Γ := by simp [Visible]
    exact .bind (Witness.ident "x" 122) _ _ _ rfl (by decide)
      (by change "step.x" ≠ "self"; decide) sum
      (.any _ es (all.form (empty.push "x") rfl both dispatch names))

theorem accepted {src} (shape : Arms 143 es w) (v : Valid (model es) "demo" src) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ Resolved (model es) src (w.types ++ sumWrites) w.names := by
  obtain ⟨enums,min,max,each⟩ := inputs v
  exact ⟨min,max,(shape.checked enums (by decide) each).trace.resolved v⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
