import Pipeline.Surface.Tr.Whole.Model
import Pipeline.Surface.Tr.Domains.Choice

/-! Experimental #248. Arbitrarily nested alternatives within the entry
budget. A single next action can contain both finite choices and calls. -/

namespace Pipeline.Surface.Tr.Fragment.Whole
open _root_.Surface TypedTLA Preservation Std.Do
open Preservation.Cases.ChoiceList (anyAt)

def Scalar : Grammar := fun p b e =>
  (Builder.scalar p.id "n" (context p b) Γ [] .bool 16 998 e).isSome = true

theorem scalarSound : TestsSound Scalar := by
  intro g m p b e v h
  obtain ⟨t,guard⟩ := ((Builder.scalar p.id "n" (context p b) Γ [] .bool 16 998 e).get h).down
  exact ⟨t, Guard.translate guard (v.layout b)⟩

/-- The called action must be declared on this file's state, in addition
to the checker resolving the call to that exact declaration. -/
def Declared (p : Input) (name : Ident) (d : InlineResolution.Target) :=
  ∃ owner, (some owner,d.decl) ∈ p.file.ast.items.flatMap headers ∧
    owner.text = p.src.layout.state ∧ name.text = d.decl.name.text ∧
    d.key = headerKey (some owner,d.decl) ∧ d.unit = 0

inductive Action (p : Input) (b : Binding) : Nat → SExpr → Prop where
  | interval {k ss e} (dom : Domains.Interval) (inner outer : Span)
      (reads : Domains.Reads (context p b) dom)
      (body : (Builder.build p.id "n" ((context p b).bind dom.name.text)
        (Γ.extend ((context p b).name dom.name.text) .int) 16 (k+3) ss e).isSome = true) :
      Action p b (k+6) (.mk (.any [dom.binder] (.block (.mk ss e inner))) outer)
  | call {k fuel param ss tail outer} (d : InlineResolution.Target) (xs : List MixedActuals.Arg)
      (name : Ident) (recv sp : Span)
      (owner : p.src.layout.state = "S") (decl : Declared p name d)
      (site : Composition.Resolved (context p b) p.id (fun _ => some d.decl) name.span d xs)
      (sig : p.st.callables.get? d.key = some (.action (.def_ p.id :: xs.map fun _ => .int) (.def_ p.id)))
      (self : d.decl.selfParam = some param) (block : d.decl.body = .mk ss tail outer)
      (body : let z := Composition.scopeAfter (Composition.initialScope (context p b) d) xs
              (Builder.build p.id "n" z.callee z.env 16 (k+7) ss tail).isSome = true)
      (room : k+xs.length+7+3 ≤ fuel) :
      Action p b fuel (Composition.methodAt name recv sp xs)
  | arms {k es} (sp : Span) (children : ∀ e ∈ es, Action p b k e) :
      Action p b (k+2) (anyAt sp es)

private theorem branches {cx : Cx} {k : Nat} {es : List SExpr}
    (all : ∀ e ∈ es, ∃ t, stepTr Γ cx k e = .ok t) :
    ∃ ts, es.mapM (stepTr Γ cx k) = .ok ts := by
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    obtain ⟨t,hit⟩ := all e (.head _)
    obtain ⟨ts,rest⟩ := ih (fun x mem => all x (.tail _ mem))
    refine ⟨t :: ts,?_⟩
    rw [List.mapM_cons,hit,rest]
    rfl

set_option linter.deprecated.syntax false in
private theorem armsWP {cx : Cx} {k : Nat} {es : List SExpr} {ts : List Step} (sp : Span)
    (hit : es.mapM (stepTr Γ cx k) = .ok ts)
    (Q : PostCond Step (.except String .pure)) :
    Triple (stepTr Γ cx (k+2) (anyAt sp es)) (Q.1 (Ta.any ts)) Q := by
  have children (R : PostCond (List Step) (.except String .pure)) :
      Triple (es.mapM (stepTr Γ cx k)) (R.1 ts) R := by
    rw [hit]
    exact fun h => h
  unfold stepTr at children ⊢
  rw [trA.eq_def]
  simp only [anyAt,trAny.eq_def]
  mvcgen [children] <;> exact fun h => h

theorem Action.sound {g m p b k e} (v : Valid g m p) (h : Action p b k e) :
    ∃ t, stepTr Γ (context p b) k e = .ok t := by
  induction h with
  | interval dom inner outer reads body =>
    obtain ⟨t,hit,_⟩ := Domains.choice (Domains.derive (v.layout b) reads)
      (Builder.sound body) inner outer
    exact ⟨t,hit⟩
  | @call k fuel _ _ _ _ d xs name recv sp owner _ site sig self block body room =>
    have layout : ChoiceBridge.Layout (context p b) p.id :=
      ⟨⟨v.plain,by rw [← owner]; exact v.slot⟩,rfl⟩
    obtain ⟨t,hit,_⟩ := Composition.method name recv sp layout v.fields owner site sig self block
      body room 0 fuel (Nat.le_refl _)
    exact ⟨t,hit⟩
  | arms sp _ ih =>
    obtain ⟨ts,hit⟩ := branches ih
    exact ⟨_,IntLayout.okOfWp (armsWP sp hit)⟩

def Actions : Grammar := fun p b e => Action p b 999 e

theorem actionsSound : ActionsSound Actions := fun v h => Action.sound v h

theorem scalarModel {g m p} (v : Valid g m p) (h : Covered Actions Scalar p) :
    Translates g m p.src := complete actionsSound scalarSound v h

end Pipeline.Surface.Tr.Fragment.Whole
