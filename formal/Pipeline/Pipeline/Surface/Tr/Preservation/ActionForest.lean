import Std.Do
import Std.Tactic.Do
import Pipeline.Surface.Tr.Preservation.ActionComposition
import Pipeline.Surface.Tr.Preservation.ChoiceShape
import Pipeline.Surface.Tr.Preservation.ChoiceInput

/-! Experimental F0019 / #249, one traversal for call sites and other action leaves. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Composition
open _root_.Surface TypedTLA ChoiceShape Cases.ChoiceList
open Std.Do

variable {cx : Cx} {s : Schema} {defs : Definitions} {es : List SExpr} {e : SExpr}
  {d k b id : Nat}

private theorem okOfWp {α : Type} {p : Except String α} {x : α}
    (h : ⦃⌜True⌝⦄ p ⦃⇓ y => ⌜y = x⌝⦄) : p = .ok x := by
  cases p with
  | ok y =>
    change True → y = x at h
    rw [h trivial]
  | error _ =>
    change True → False at h
    exact False.elim (h trivial)

private theorem spec {α : Type} {p : Except String α} {x : α} (hit : p = .ok x)
    (Q : PostCond α (.except String .pure)) : Triple p (Q.1 x) Q := by
  rw [hit]
  exact fun h => h

private theorem choiceWp (p : Span) {ts : List Step}
    (branches : es.mapM (stepTr Γ cx k) = .ok ts)
    (Q : PostCond Step (.except String .pure)) :
    Triple (stepTr Γ cx (k+2) (anyAt p es)) (Q.1 (Ta.any ts)) Q := by
  unfold stepTr at *
  have children := spec branches
  rw [trA.eq_def]
  simp only [anyAt,trAny.eq_def]
  mvcgen [children] <;> exact fun h => h

/-- Siblings share both budgets and the original receiver. Keep duplicates
and every successful sibling even after an earlier action fails. -/
theorem siblings (arms : ∀ a ∈ es, Agrees s defs cx d k a) :
    ∃ ts, es.mapM (stepTr Γ cx k) = .ok ts ∧ ∀ n,
      Same "n" (es.foldr (fun a r => combine (expand s defs n d a) r) ([],false))
        (evalActionsM elabCfg (targetEnv n) (Ta.branches ts).val) := by
  induction es with
  | nil => exact ⟨[],rfl,fun _ => ⟨[],rfl,rfl,rfl⟩⟩
  | cons a es ih =>
    obtain ⟨t,first,same⟩ := arms a (.head _)
    obtain ⟨ts,later,rest⟩ := ih (fun e mem => arms e (.tail _ mem))
    refine ⟨t :: ts,?_,fun n => (same n).append (rest n)⟩
    rw [List.mapM_cons,first,later]
    rfl

theorem choice (p : Span) (arms : ∀ a ∈ es, Agrees s defs cx d k a) :
    Agrees s defs cx (d+1) (k+2) (anyAt p es) := by
  obtain ⟨ts,built,same⟩ := siblings arms
  refine ⟨Ta.any ts,?_,fun n => ?_⟩
  · apply okOfWp
    have children := choiceWp p built
    mvcgen [children] <;> trivial
  · rw [anyAt,expand]
    exact same n

/-- Only nesting consumes depth. Helper-body depth is checked independently. -/
def Fits : Nat → SExpr → Prop
  | 0, _ => False
  | d+1, .mk (.any [] (.arms es)) _ => ∀ a ∈ es, Fits d a
  | _+1, _ => True

def Sized (s : Schema) (defs : Definitions) (cx : Cx) (b : Nat) (e : SExpr) : Prop :=
  ∀ d k, Fits d e → b + 2*d ≤ k → Agrees s defs cx d k e

private theorem nest (p : Span) (es : List SExpr)
    (children : ∀ a ∈ es, Sized s defs cx b a) : Sized s defs cx b (anyAt p es) := by
  intro d k fits bound
  cases d with
  | zero => cases fits
  | succ d =>
    obtain ⟨k,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    rw [anyAt,Fits] at fits
    exact choice p fun a mem => children a mem d k (fits a mem) (by omega)

/-- No recursion on the supported leaf grammar. -/
theorem forest {leaf : SExpr → Prop} (p : Span) (shape : Forest leaf anyAt es)
    (one : ∀ {a}, leaf a → Leaf s defs cx b a) :
    Sized s defs cx b (anyAt p es) := by
  apply nest
  refine shape.all (P := Sized s defs cx b) ?_ nest
  intro a h d k fits bound
  cases d with
  | zero => cases fits
  | succ d => exact one h d k (by omega)

variable {ss : List (SExpr × Span)} {outer : Span}

def requires (xs : List (SExpr × Span)) := xs.map fun (c, p) => _root_.Surface.Stmt.require c p

/-- Require prefixes can disable or fail before any call is evaluated. -/
def BlockAgrees (s : Schema) (defs : Definitions) (cx : Cx) (depth fuel : Nat)
    (ss : List (SExpr × Span)) (e : SExpr) :=
  ∃ t, blockTr Γ cx fuel (requires ss) e = .ok t ∧ ∀ n,
    Same "n" (statements s true (value s true 16) (fun _ => expand s defs n depth e)
      (receiver "n" n) (requires ss)) (evalActionM elabCfg (targetEnv n) t.a)

theorem bare (h : Agrees s defs cx d k e) : BlockAgrees s defs cx d (k+1) [] e := by
  obtain ⟨t,hit,same⟩ := h
  refine ⟨t,?_,same⟩
  unfold blockTr
  rw [trBlockA.eq_def]
  exact hit

private theorem requireWp {c : SExpr} {t : Term .bool} {a : Step} (sp : Span)
    (test : trAt (k+1) .empty Γ cx .bool c = .ok t)
    (rest : blockTr Γ cx (k+1) (requires ss) e = .ok a)
    (Q : PostCond Step (.except String .pure)) :
    Triple (blockTr Γ cx (k+2) (.require c sp :: requires ss) e) (Q.1 (Ta.req t a)) Q := by
  unfold blockTr at *
  have first := spec test
  have later := spec rest
  rw [trBlockA.eq_def]
  mvcgen [first,later] <;> exact fun h => h

theorem guarded {c : SExpr} {t : Term .bool} (sp : Span)
    (layout : Layout s id cx "n") (empty : cx.locals = [])
    (test : Guard id cx "n" Γ 16 k c t) (rest : BlockAgrees s defs cx d (k+1) ss e) :
    BlockAgrees s defs cx d (k+2) ((c,sp) :: ss) e := by
  obtain ⟨a,hit,same⟩ := rest
  refine ⟨Ta.req t a,?_,fun n => ?_⟩
  · apply okOfWp
    rw [show requires ((c,sp) :: ss) = _root_.Surface.Stmt.require c sp :: requires ss from rfl]
    have children := requireWp sp (test.translate layout) hit
    mvcgen [children] <;> trivial
  · have env : RelatedEnv "n" cx (receiver "n" n) (targetEnv n) :=
      ⟨⟨n,rfl,rfl⟩,fun _ h => by rw [empty] at h; cases h⟩
    have g := test.evaluate s env
    simp only [requires,List.map_cons] at same ⊢
    rw [statements,Ta.req,evalActionM]
    generalize value s true 16 (receiver "n" n) (some .bool) c = v at g ⊢
    generalize evalM elabCfg .empty (targetEnv n) t.e = w at g ⊢
    cases g with
    | error => exact ⟨[],rfl,rfl,rfl⟩
    | ok b => cases b
              · exact ⟨[],rfl,rfl,rfl⟩
              · exact same n

def caller (st : Check.St) (f : SFn) (u : Nat) (key : String) : Cx :=
  { st, unit := u, key, fn := f.name.text, stack := [f.name.text], self := some "self" }

theorem selected {st : Check.St} {f : SFn} {u : Nat} {key : String} {p : Span}
    (recv : f.selfParam = some ⟨.move,p⟩) (params : f.params = [])
    (plain : st.effects = []) (body : f.body = .mk (requires ss) e outer)
    (h : BlockAgrees s defs (caller st f u key) d 1000 ss e) :
    ∃ t, stepActOf st .int (f,u,key) Γ true = .ok t ∧ ∀ n,
      Same "n" (statements s true (value s true 16) (fun _ => expand s defs n d e)
        (entry f (row "n" n)) (requires ss)) (evalActionM elabCfg (targetEnv n) t.a) := by
  have input : StateEntry.Input s true f "self" (fun cx => { cx with self := some "self" }) :=
    .moved recv params rfl
  obtain ⟨_,src,bound⟩ := input.enter
  obtain ⟨t,hit,same⟩ := h
  refine ⟨t,?_,fun n => ?_⟩
  · rw [ChoiceBridge.stepActOf_receiver_block .int Γ (bound _ plain) body]
    exact hit
  · rw [src]
    exact same n

end Pipeline.Surface.Tr.Fragment.Preservation.Composition
