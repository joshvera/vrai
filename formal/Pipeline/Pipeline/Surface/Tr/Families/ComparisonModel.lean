import Pipeline.Surface.Tr.Families.Comparisons
import Pipeline.Surface.Tr.Whole.Extension
import Pipeline.Surface.Tr.Whole.Census

/-! Experimental #248. Instantiate comparison rules with the existing
scalar builder at either whole-model predicate, including scoped operands. -/
namespace Pipeline.Surface.Tr.Fragment.Families.Comparisons
open _root_.Surface TypedTLA Preservation

inductive Operator : Ty → _root_.Surface.BinaryOp → Prop where
  | neInt : Operator .int .ne
  | neBool : Operator .bool .ne
  | le : Operator .int .le
  | gt : Operator .int .gt
  | ge : Operator .int .ge

/-- At a disequality the left child synthesizes its type. In the
ordered cases both children are checked against Int. -/
def lhsBudget (op : _root_.Surface.BinaryOp) (k : Nat) :=
  if op == .ne then k+1 else k

structure Inputs (id : Nat) (key : String) (cx : Cx) (Δ : TyEnv) (d k : Nat)
    (op : _root_.Surface.BinaryOp) (τ : Ty) (l r : SExpr) : Prop where
  kind : Operator τ op
  lhs : bvAt cx l.sp = none
  rhs : bvAt cx r.sp = none
  number : op = .le → cx.tyAtRec cx.unit l.sp = some .int
  left : (Builder.scalar id key cx Δ [] τ d (lhsBudget op k) l).isSome = true
  right : (Builder.scalar id key cx Δ [] τ d k r).isSome = true

/-- A successful check carries the source derivation, with no call to tr.
The overload check is needed only for <=. -/
def inputs (id : Nat) (key : String) (cx : Cx) (Δ : TyEnv) (d k : Nat)
    {op τ} (kind : Operator τ op) (l r : SExpr) :
    Builder.Checked (Inputs id key cx Δ d k op τ l r) :=
  if parts : (Builder.scalar id key cx Δ [] τ d (lhsBudget op k) l).isSome = true ∧
      (Builder.scalar id key cx Δ [] τ d k r).isSome = true ∧
      bvAt cx l.sp = none ∧ bvAt cx r.sp = none then
    let done : (op = .le → cx.tyAtRec cx.unit l.sp = some .int) →
        Builder.Checked (Inputs id key cx Δ d k op τ l r) :=
      fun n => some ⟨⟨kind,parts.2.2.1,parts.2.2.2,n,parts.1,parts.2.1⟩⟩
    if le : (op == .le) = true then
      match ty : cx.tyAtRec cx.unit l.sp with
      | some .int => done (fun _ => ty)
      | _ => none
    else done (fun eq => by rw [eq] at le; exact False.elim (le rfl))
  else none

variable {id key cx Δ d k op τ l r} {s : Schema}

theorem Inputs.sound (h : Inputs id key cx Δ d k op τ l r)
    (layout : Preservation.Layout s id cx key) (sp : Span) :
    ∃ t, tr (k+3) .empty Δ cx (.mk (.binary op l r) sp) = .ok ⟨.bool,t⟩ := by
  have site : Ordinary cx sp l r := ⟨layout.target.plain.want sp,h.lhs,h.rhs⟩
  obtain ⟨a,left⟩ := ((Builder.scalar id key cx Δ [] τ d (lhsBudget op k) l).get h.left).down
  obtain ⟨b,right⟩ := ((Builder.scalar id key cx Δ [] τ d k r).get h.right).down
  cases h.kind with
  | neInt => exact ⟨_,different site (Number.term left layout) (Capture.at_int k (Number.term right layout))⟩
  | neBool => exact ⟨_,different site (Guard.term left layout) (Guard.translate right layout)⟩
  | le =>
    have ty : cx.tyAt l.sp = .ok .int := by
      rw [Cx.tyAt,Cx.checkTy,h.number rfl]; rfl
    exact ⟨_,atMost site ty (Capture.at_int k (Number.term left layout))
      (Capture.at_int k (Number.term right layout))⟩
  | gt => exact ⟨_,greater site (Capture.at_int k (Number.term left layout))
      (Capture.at_int k (Number.term right layout))⟩
  | ge => exact ⟨_,atLeast site (Capture.at_int k (Number.term left layout))
      (Capture.at_int k (Number.term right layout))⟩

def Tests : Whole.Grammar := fun p b e =>
  Whole.Tests p b e ∨ ∃ op τ l r sp, e = .mk (.binary op l r) sp ∧
    Inputs p.id "n" (Whole.context p b) Γ 16 995 op τ l r

theorem sound : Whole.TestsSound Tests := by
  intro g m p b e v h
  rcases h with old | ⟨op,τ,l,r,sp,rfl,read⟩
  · exact Whole.testsSound v old
  obtain ⟨t,hit⟩ := read.sound (v.layout b) sp
  refine ⟨t,?_⟩
  rw [trAt.eq_def]
  change (do let u ← tr 998 .empty Γ (Whole.context p b) (.mk (.binary op l r) sp)
             u.at .bool "an expression") = _
  rw [hit]; rfl

theorem complete {g m p} (v : Whole.Valid g m p) (h : Whole.Covered Whole.Actions Tests p) :
    Whole.Translates g m p.src :=
  Whole.complete Whole.actionsSound sound v h

/-- Both grammars share this necessary condition. A refused graph
cannot be newly admitted by changing only the predicate grammar. -/
theorem excluded {g m} (refused : Whole.firstRefusal g m ≠ none) (tests : Whole.Grammar) :
    ¬ ∃ p, Whole.Valid g m p ∧ Whole.Covered Whole.Actions tests p := by
  rintro ⟨_,v,_⟩
  exact refused (Whole.necessary v)

end Pipeline.Surface.Tr.Fragment.Families.Comparisons
