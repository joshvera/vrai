import Pipeline.Surface.Tr.Preservation.BodyBudget
import Pipeline.Surface.Tr.Preservation.ChoiceShape
import Pipeline.Surface.Tr.Preservation.ScalarSafety

/-! # Experimental F0019 / #249, ordered choices with state-dependent leaves

Unlike the reset-only safety criterion, step agreement quantifies over every
receiver. The grammar supplies syntax and type reads. Valid supplies depth.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ForestStep
open _root_.Surface TypedTLA ChoiceList ChoiceShape

variable {s : Schema} {cx : Cx} {id d k : Nat} {e : SExpr} {src : Source}

/-- A local obligation at exactly the budgets delivered by choice descent. -/
def AtArm (s : Schema) (cx : Cx) (e : SExpr) : Prop :=
  ∀ {j d k}, InputIn s [("self",.state)] j d e → 15 ≤ d+j → 2*d+10 ≤ k →
    Preserves s d k Γ cx "n" [] e

private theorem choice_step (p : Span) {es}
    (pieces : ∀ a ∈ es, Preserves s d (k+1) Γ cx "n" [] a) :
    Preserves s (d+1) (k+3) Γ cx "n" [] (anyAt p es) := by
  obtain ⟨ts, built, same⟩ := alternatives es pieces
  refine ⟨Ta.any ts, ?_, same⟩
  unfold blockTr
  rw [trBlockA.eq_def]
  simp only [anyAt, trA.eq_def, trAny.eq_def]
  unfold stepTr at built
  rw [built]
  rfl

private theorem nest (p : Span) (es) (inner : ∀ e ∈ es, AtArm s cx e) :
    AtArm s cx (anyAt p es) := by
  intro j d k input depth fuel
  have bound : j ≤ 11 := by obtain ⟨_,_,size⟩ := input; omega
  obtain ⟨d,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  obtain ⟨_,_,each⟩ := input.children
  exact choice_step p (fun a mem => inner a mem (each a mem) (by omega) (by omega))

theorem plain (layout : Layout s id cx "n") (body : Body id "n" cx Γ 4 10 [] e) :
    AtArm s cx e := by
  intro j d k input depth fuel
  obtain ⟨_,_,size⟩ := input
  obtain ⟨d,rfl⟩ : ∃ a, d = a+4 := ⟨d-4,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+10 := ⟨k-10,by omega⟩
  exact (body.recombine d k body).preserves layout

/-- One selected translation, with the entire ordered list and error bit
preserved for every input, including inputs outside the reachable set. -/
theorem selected {es leaf} {st : Check.St}
    (shape : Forest leaf anyAt es) (v : Valid (graph [] (choice es)) "demo" src)
    (pureState : st.effects = [])
    (one : ∀ {a}, leaf a → AtArm src.layout (Capture.stepCx st) a) :
    ∃ t, stepActOf st .int src.next.resolved Γ true = .ok t ∧ ∀ n,
      Same "n" (successors src (row "n" n)) (evalActionM elabCfg (targetEnv n) t.a) := by
  obtain ⟨_,_,ran,size⟩ := step_depth v
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at ran
  obtain ⟨t,arms,rfl⟩ := ran
  have child := child_depth (x := t.size) (.head [])
  change (node [t.size]).depth + 3 ≤ 16 at size
  obtain ⟨_,_,each⟩ := choice_children (p := ⟨114,230⟩) (es := es) (r := 0) arms (by omega)
  have all := shape.all (P := AtArm src.layout (Capture.stepCx st)) one nest
  have ok : Preserves src.layout 16 1000 Γ (Capture.stepCx st) "n" [] (choice es) :=
    choice_step (k := 997) ⟨114,230⟩ (fun a mem => all a mem (each a mem) (by decide) (by decide))
  obtain ⟨a,built,agree⟩ := ok
  have decl := next_decl (ss := []) (e := choice es) v
  have role := (Witness.select_methods (i := implementation [] (choice es)) v).roles.next
  refine ⟨a, ?_, fun n => ?_⟩
  · rw [selected_block (i := implementation [] (choice es)) (ss := []) (e := choice es)
      (sp := ⟨112,233⟩) v (by rw [decl]; rfl) (by rw [decl]) pureState]
    exact built
  · simp only [successors, run, role.path, entry, decl]
    exact agree (RelatedEnv.start "n" n st)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ForestStep
