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

private theorem CheckedList.atRoot (a : CheckedList lo es w) :
    CheckedListAt 99968 15 996 lo 233 es w := ⟨a.fit,a.run,a.form⟩

theorem CheckedList.cons {e u} (first : Checked e u) (placed : Syntax.Inside ⟨lo,230⟩ e.sp)
    (rest : CheckedList e.sp.hi es w) : CheckedList lo (e::es) (u.thenWrite w) := by
  have part : Syntax.Inside ⟨lo,233⟩ e.sp :=
    ⟨placed.1,placed.2.1,Nat.le_trans placed.2.2 (by dsimp; decide)⟩
  have all := CheckedListAt.cons (u := u) ⟨first.fit,first.run,first.form⟩ part
    (Nat.lt_of_le_of_lt placed.2.2 (by dsimp; decide)) rest.atRoot
  exact ⟨all.fit,all.run,all.form⟩

theorem Arms.checked (shape : Arms lo es w) (enums : s.enums = [("E",["A","B"])])
    (field : s.fields.lookup "n" = some .int)
    (lower : 143 ≤ lo) (inputs : ∀ e ∈ es, Input s e) : CheckedList lo es w := by
  induction shape with
  | nil start =>
    have empty := CheckedListAt.nil (m := 99968) (d := 15) (k := 996) (lo := start) (hi := 233)
    exact ⟨empty.fit,empty.run,empty.form⟩
  | cons arm placed _ ih =>
    have inside := Syntax.Inside.trans (a := ⟨143,230⟩) (by
      unfold Syntax.Inside at placed ⊢
      dsimp at placed ⊢
      omega) placed
    exact CheckedList.cons (arm.checked enums field inside (inputs _ (.head _))) placed
      (ih (by unfold Syntax.Inside at placed; dsimp at placed; omega)
        (fun e mem => inputs e (.tail _ mem)))

open _root_.Surface.Check in
theorem CheckedList.choice {h id st} (all : CheckedList lo es w)
    (a : Recording.Slots s h id st w.types) (live : Nested.Available ["x"] [] st) :
    (stepAt (99968+31) (choiceOf es) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  exact all.atRoot.runChoice ⟨142,230⟩ a live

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
  have field : src.layout.fields.lookup "n" = some .int := by
    rw [(Witness.select_methods v).fields]
    rfl
  exact ⟨min,max,(shape.checked enums field (by decide) each).trace.resolved v⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
