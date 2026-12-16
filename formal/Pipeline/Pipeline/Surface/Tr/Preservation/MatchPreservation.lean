import Pipeline.Surface.Tr.Preservation.MatchInputs
import Pipeline.Surface.Tr.Preservation.BodyBudget
import Pipeline.Surface.Tr.FragmentComplete
import Pipeline.Surface.Tr.Preservation.ChoiceBridge

/-! Experimental F0019 / #249. First-match preservation at the selected
receiver step, with the source and translator's production budgets. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch
open _root_.Surface TypedTLA
open Capture (stepCx)

variable {src : Source} {st : Check.St} {key owner tag : String}
  {tags : List String} {id j k : Nat} {p : Path} {sp outer block : Span} {arms : List Arm}

theorem Arms.imp {s : Schema} {P Q : SExpr → Prop}
    (h : Arms s owner P tags arms) (f : ∀ e, P e → Q e) : Arms s owner Q tags arms := by
  induction h with
  | done => exact .done
  | wild body => exact .wild (f _ body)
  | named resolved last body _ ih => exact .named resolved last (f _ body) ih

/-- Discharge the semantic arm premise using syntax and recorded sites.
Different branches can use different depth and fuel derivations. -/
theorem Arms.ofBodies {s : Schema} {cx : Cx} {Δ : TyEnv} {d : Nat}
    (layout : Layout s id cx key)
    (hs : Arms s owner (fun e => ∃ D K, Body id key cx Δ D K [] e ∧ D ≤ d ∧ K ≤ k)
      tags arms) :
    Arms s owner (Preserves s d k Δ cx key []) tags arms := by
  apply hs.imp
  rintro e ⟨_,_,h,hd,hk⟩
  exact h.preservesAbove layout hd hk

private def Agrees (d : Nat) (s : Schema) (key : String) (st : Check.St) (e : SExpr)
    (a : TypedTLA.Action) : Prop :=
  ∀ {ρ η}, RelatedEnv key (stepCx st) ρ η →
    Same key (action s true d ρ e) (evalActionM elabCfg η a)

private theorem selected {tail : SExpr}
    (path : src.next.path = ["S","step"]) (name : src.next.decl.name.text = "step")
    (params : src.next.decl.params = []) (no : st.effects = [])
    (body : src.next.decl.body = .mk [] tail block) :
    stepActOf st .int src.next.resolved Γ true = blockTr Γ (stepCx st) 1000 [] tail := by
  unfold Binding.resolved
  rw [path]
  refine ChoiceBridge.stepActOf_receiver_block .int Γ ?_ body
  rw [name]
  simp only [Cx.checkedState,no,List.isEmpty_nil,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,Cx.bindState,params]
  cases src.next.decl.selfParam <;> rfl

private theorem blockMatch {d : Nat} (outer : Span)
    (source : ∀ n, lookup src.layout (receiver key n) p none = some (.scalar (.tag owner tag)))
    (rec : Recorded (stepCx st) owner tags id j p sp) (idx : tags[j]? = some tag)
    (hs : Arms src.layout owner
      (Preserves src.layout (d+1) (k+3) (inner Γ (stepCx st) (payloads tags)) (stepCx st) key [])
      tags arms) :
    ∃ a, blockTr Γ (stepCx st) (k+5) []
        (.mk (.match_ (.mk (.path p) sp) arms) outer) = .ok a ∧ ∀ n,
      Same key (action src.layout true (d+2) (receiver key n)
        (.mk (.match_ (.mk (.path p) sp) arms) outer)) (evalActionM elabCfg (targetEnv n) a.a) := by
  have parts : Arms src.layout owner (BodyAt (inner Γ (stepCx st) (payloads tags))
      (stepCx st) (k+2) (Agrees (d+1) src.layout key st)) tags arms := by
    apply hs.imp
    intro e h
    obtain ⟨a,hit,ok⟩ := h
    unfold blockTr at hit
    rw [trBlockA.eq_def] at hit
    exact ⟨a,hit,fun {_ _} env => ok env⟩
  obtain ⟨a,hit,runMatch⟩ := recordedMatch rec idx parts
  have built : blockTr Γ (stepCx st) (k+5) []
      (.mk (.match_ (.mk (.path p) sp) arms) outer) = .ok a := by
    unfold blockTr
    simp only [trBlockA.eq_def,trA.eq_def]
    exact hit
  refine ⟨a,built,fun n => ?_⟩
  obtain ⟨e,b,sel,agree,out⟩ := runMatch (targetEnv n)
  rw [out]
  have val : value src.layout true (d+1) (receiver key n) none (.mk (.path p) sp) =
      some (.scalar (.tag owner tag)) := by rw [value]; exact source n
  rw [action]
  simp only [val,sel]
  exact agree ⟨⟨n,rfl,rfl⟩,fun _ hit => by cases hit⟩

/-- A match spends one source level. The enclosing block, action and
match each descend once before an arm action. Preserves budgets include
the body's empty statement list, which costs one extra translation step. -/
theorem preserves
    (path : src.next.path = ["S","step"]) (name : src.next.decl.name.text = "step")
    (params : src.next.decl.params = []) (no : st.effects = [])
    (body : src.next.decl.body = .mk [] (.mk (.match_ (.mk (.path p) sp) arms) outer) block)
    (source : ∀ n, lookup src.layout (receiver key n) p none = some (.scalar (.tag owner tag)))
    (rec : Recorded (stepCx st) owner tags id j p sp) (idx : tags[j]? = some tag)
    (fuel : k+5 ≤ 1000)
    (hs : Arms src.layout owner
      (Preserves src.layout 15 (k+3) (inner Γ (stepCx st) (payloads tags)) (stepCx st) key [])
      tags arms) :
    ∃ a, stepActOf st .int src.next.resolved Γ true = .ok a ∧ ∀ n,
      Same key (successors src (row key n)) (evalActionM elabCfg (targetEnv n) a.a) := by
  obtain ⟨a,built,ok⟩ := blockMatch (d := 14) outer source rec idx hs
  refine ⟨a,?_,fun n => ?_⟩
  · rw [selected path name params no body]
    exact trBlockA_mono fuel built
  · simp only [successors,run,path,entry,params,body]
    exact ok n

end Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch
