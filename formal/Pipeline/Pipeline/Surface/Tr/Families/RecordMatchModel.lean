import Pipeline.Surface.Tr.Families.Records
import Pipeline.Surface.Tr.Families.Match
import Pipeline.Surface.Tr.Whole.Extension
import Pipeline.Surface.Tr.Whole.Census

/-! F0019, #248. The existing Whole frame has one Int field. Allow next
to return a record whose field is an ordered integer match. The scrutinee
and arm bodies use the scalar source builder in their respective scopes. -/
namespace Pipeline.Surface.Tr.Fragment.Families.RecordMatch
open _root_.Surface TypedTLA Preservation

abbrev env (cx : Cx) := Γ.extend (cx.temp "ms") .int
abbrev input (cx : Cx) : Open .empty .int := fun _ => varAt (cx.temp "ms") .int

def Body (id : Nat) (cx : Cx) (k : Nat) (e : SExpr) :=
  (Builder.scalar id "n" cx.deeper (env cx) [] .int 16 k e).isSome = true

inductive Arms (id : Nat) (cx : Cx) : Nat → List _root_.Surface.Arm → Prop where
  | last {k e} (pat sp : Span) : Body id cx k e →
      Arms id cx (k+2) [.mk (.mk .wild pat) e sp]
  | more {k e rest} (n : Int) (pat sp : Span) : Body id cx k e → Arms id cx (k+1) rest →
      Arms id cx (k+2) (.mk (.mk (.int n) pat) e sp :: rest)

variable {id k : Nat} {cx : Cx} {s : Schema} {e : SExpr} {arms : List _root_.Surface.Arm}

theorem Body.sound (h : Body id cx k e) (l : Preservation.Layout s id cx "n") :
    ∃ t, trAt (k+1) .empty (env cx) cx.deeper .int e = .ok t := by
  obtain ⟨t,num⟩ := ((Builder.scalar id "n" cx.deeper (env cx) [] .int 16 k e).get h).down
  have deeper : Preservation.Layout s id cx.deeper "n" :=
    ⟨l.fields,⟨l.target.plain,l.target.slot⟩,l.self⟩
  exact ⟨t,Capture.at_int k (Number.term num deeper)⟩

theorem Arms.sound (h : Arms id cx k arms) (l : Preservation.Layout s id cx "n") :
    ∃ t, Matching.Ordered cx.deeper .int (input cx) (env cx) .int k arms t := by
  induction h with
  | last pat sp body =>
    obtain ⟨t,hit⟩ := body.sound l
    exact ⟨t,Matching.wildcard hit pat sp⟩
  | more n pat sp body _ ih =>
    obtain ⟨t,hit⟩ := body.sound l
    obtain ⟨tail,later⟩ := ih
    have name : env cx (cx.temp "ms") = some .int := by simp [env,TyEnv.extend]
    have read : input cx (env cx) = .ok (varTerm name) := IntLayout.variable_at name
    exact ⟨_,Matching.integer read hit later n pat sp⟩

def nextExpr (p : _root_.Surface.Path) (x : Ident) (scrut : SExpr)
    (as' : List _root_.Surface.Arm) (inner outer : Span) : SExpr :=
  .mk (.struct p [] [(x,some (.mk (.match_ scrut as') inner))] none) outer

inductive Next (id : Nat) (cx : Cx) : Nat → SExpr → Prop where
  | record {fuel} {scrut : SExpr} {branches} (p : _root_.Surface.Path) (x : Ident) (inner outer : Span)
      (label : x.text = "n") (recorded : cx.tyAtRec cx.unit outer = some (.def_ id))
      (result : cx.tyAtRec cx.unit inner = some .int)
      (arg : cx.tyAtRec cx.unit scrut.sp = some .int)
      (value : (Builder.scalar id "n" cx Γ [] .int 16 fuel scrut).isSome = true)
      (cases : Arms id cx fuel branches) :
      Next id cx (fuel+6) (nextExpr p x scrut branches inner outer)

theorem Next.sound (h : Next id cx k e) (l : Preservation.Layout s id cx "n") :
    ∃ t, stepTr Γ cx k e = .ok t := by
  cases h with
  | @record fuel scrut branches p x inner outer label recorded result arg value cases =>
    obtain ⟨a,num⟩ := ((Builder.scalar id "n" cx Γ [] .int 16 fuel scrut).get value).down
    obtain ⟨t,ordered⟩ := cases.sound l
    have site : cx.tyAt inner = .ok .int := by rw [Cx.tyAt,Cx.checkTy,result]; rfl
    have check : cx.checkTy scrut.sp = .ok .int := by rw [Cx.checkTy,arg]; rfl
    have hit := Matching.sequential (l.target.plain.want (c := cx) inner) site check
      (Number.term num l) (msg := "translator: not a variant") rfl (by decide) ordered
    have layout : Records.Layout cx outer id s.state [⟨"n",.int⟩] [.int] := by
      refine ⟨l.target.plain.want _,by rw [Cx.checkTy,recorded]; rfl,?_,l.target.slot,rfl⟩
      unfold Cx.lay
      rw [show Front.lay cx.st Front.layDepth (.def_ id) = some .int from
        Witness.Action.lay_field l.target.plain.clear l.target.slot (Front.layDepth - 3)]
      rfl
    have term := Records.construct (gs := [(x,some (.mk (.match_ scrut branches) inner))]) layout
      (.cons (.explicit (x := x) (by simp [label]) (Capture.field_value (fuel+1) hit)) .nil)
      p []
    refine ⟨Ta.ret (Tm.letIn (cx.temp "ms") a t),?_⟩
    unfold stepTr nextExpr
    rw [trA.eq_def]
    simp only [term]
    rfl

def Actions : Whole.Grammar := fun p b e =>
  Whole.Actions p b e ∨ Next p.id (Whole.context p b) 999 e

theorem sound : Whole.ActionsSound Actions := by
  intro g m p b e v h
  exact h.elim (Whole.actionsSound v) fun a => a.sound (v.layout b)

theorem complete {g m p} (v : Whole.Valid g m p) (h : Whole.Covered Actions Whole.Tests p) :
    Whole.Translates g m p.src :=
  Whole.complete sound Whole.testsSound v h

theorem excluded {g m} (refused : Whole.firstRefusal g m ≠ none) :
    ¬ ∃ p, Whole.Valid g m p ∧
      (Whole.Covered Whole.Actions Whole.Tests p ∨ Whole.Covered Actions Whole.Tests p) := by
  rintro ⟨_,v,_⟩
  exact refused (Whole.necessary v)

end Pipeline.Surface.Tr.Fragment.Families.RecordMatch
