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

private theorem map_head {visit : SExpr → Option Span} {e : SExpr} {es : List SExpr}
    {walk : List (Option Span) → Option Nat} {last}
    (hit : walk ((e::es).map visit) = some last) (fail : walk (none :: es.map visit) = none) :
    ∃ q, visit e = some q ∧ walk (some q :: es.map visit) = some last := by
  rw [List.map_cons] at hit
  cases h : visit e with
  | none => rw [h,fail] at hit; contradiction
  | some q => exact ⟨q,rfl,by rwa [h] at hit⟩

/-- Project the strict child ranges from a successful syntax walk.
The visitor and its ordered-list helper are private to FragmentSyntax.
Reduce the outer bind and each nonempty step, keeping the visit itself
abstract until Mixed.within identifies the returned span. -/
theorem choice_placed {outer p es} (loc : Syntax.Located outer (anyAt p es)) :
    ∀ e ∈ es, Syntax.Located p e ∧ p.lo + 1 ≤ e.sp.lo ∧ e.sp.hi < p.hi := by
  obtain ⟨d,sp,hit,sub⟩ := loc
  cases d with
  | zero => contradiction
  | succ d =>
    unfold anyAt at hit
    conv at hit => lhs; whnf
    split at hit
    · contradiction
    rename_i last order
    have bound : last < p.hi := by
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
      obtain ⟨_,ok,_⟩ := hit
      unfold guard at ok
      split at ok <;> first | assumption | contradiction
    have lower : p.lo ≤ p.lo+1 := Nat.le_succ _
    generalize p.lo+1 = lo at order lower ⊢
    suffices lo ≤ last ∧ ∀ e ∈ es, Syntax.Located p e ∧ lo ≤ e.sp.lo ∧ e.sp.hi < p.hi from this.2
    induction es generalizing lo with
    | nil =>
      change some lo = some last at order
      simp [Option.some.inj order]
    | cons e es ih =>
      obtain ⟨q,visit,order⟩ := map_head order rfl
      conv at order => lhs; whnf
      split at order
      · contradiction
      rename_i ok
      unfold guard at ok
      split at ok <;> try contradiction
      rename_i checked
      simp at checked
      obtain ⟨stop,tail⟩ := ih q.hi order (by omega)
      refine ⟨by omega,?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · have inside := Mixed.within (show Syntax.Located ⟨lo,last⟩ x from
          ⟨d,q,visit,checked.1,checked.2,stop⟩)
        exact ⟨⟨d,q,visit,by unfold Syntax.Inside; omega⟩,inside.1,Nat.lt_of_le_of_lt inside.2.2 bound⟩
      obtain ⟨loc,l,r⟩ := tail x later
      exact ⟨loc,by omega,r⟩

theorem root_placed {es src} (v : Valid (model es) "demo" src) :
    ∀ e ∈ es, Syntax.Located ⟨142,230⟩ e ∧ 143 ≤ e.sp.lo ∧ e.sp.hi < 230 := by
  have placed := (header_ranges v.2.1 (f := Witness.fileOf (implementation [lexicalLet] (choiceOf es))) rfl).1
    (stepHeader [lexicalLet] (choiceOf es)) (.tail _ (.head _))
  exact choice_placed (p := ⟨142,230⟩) (es := es)
    (placed.tail (stmts := [lexicalLet]) (b := ⟨112,233⟩) rfl)

/-- Sibling order is supplied by Arms. The final strict byte comes
from the source walk, since Arms by itself permits an end at 230. -/
theorem Arms.directIn (shape : Arms lo es w) (strict : ∀ e ∈ es, e.sp.hi < 230) :
    DirectIn ["x"] lo 230 es w := by
  induction shape with
  | nil => exact .nil _ _
  | cons arm inside _ ih =>
    exact arm.prepend inside.1 (strict _ (.head _)) (Nat.le_refl _)
      (ih (fun e h => strict e (.tail _ h)))

/-- The same scoped induction visits the outer and nested choices.
Only the final write range is widened for the enclosing step. -/
theorem DirectIn.atRoot (tree : DirectIn ["x"] 143 230 es w)
    (enums : s.enums = [("E",["A","B"])]) (field : s.fields.lookup "n" = some .int)
    (each : ∀ e ∈ es, Input s e) : CheckedList 143 es w := by
  have all := tree.scoped (j := 0) (d := 15) (m := 99968) (k := 996) enums field
    Aligned.start Earlier.start (by decide) (by decide) each
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨Sequential.widen all.fit (by unfold Syntax.Inside; decide),all.run,all.form⟩

theorem accepted {src} (shape : Arms 143 es w) (v : Valid (model es) "demo" src) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ Resolved (model es) src (w.types ++ sumWrites) w.names := by
  obtain ⟨enums,min,max,each⟩ := inputs v
  have field : src.layout.fields.lookup "n" = some .int := by
    rw [(Witness.select_methods v).fields]
    rfl
  have tree := shape.directIn (fun e h => (root_placed v e h).2.2)
  exact ⟨min,max,(tree.atRoot enums field each).trace.resolved v⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
