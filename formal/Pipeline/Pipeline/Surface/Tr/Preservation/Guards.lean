import Pipeline.Surface.Tr.Preservation.Source
import Pipeline.Surface.Tr.FragmentActionTerms

/-!
# Experimental #249, a singleton Int receiver

The inductive cases describe syntax and the required span lookups. Neither
translation success nor evaluation agreement is a premise. The two fuel
indices count #248 expression descent and actual translator descent.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation
open _root_.Surface TypedTLA
open Witness.Action (FieldLayout literal project_field)
open Capture (selfTerm at_int)

abbrev Γ := Pipeline.Model.selfTy .int
abbrev Term := Tm .empty Γ
abbrev Step := Ta .empty Γ .int

def row (key : String) (n : Int) : Record := [(key, .int n)]
def receiver (key : String) (n : Int) : Locals := [("self", .state (row key n))]
def targetEnv (n : Int) := Pipeline.Model.env (.int n)

structure Layout (s : Schema) (id : Nat) (cx : Cx) (key : String) : Prop where
  fields : s.fields = [(key, .int)]
  target : FieldLayout id cx s.state key
  self : cx.self = some "self"

inductive Number (id : Nat) (cx : Cx) (key : String) : Nat → Nat → SExpr → Term .int → Prop
  | lit {d k sp} (n : Int) (hit : cx.tyAtRec cx.unit sp = some .int) :
      Number id cx key (d+1) (k+1) (.mk (.int n) sp) (Tm.intLit n)
  | field {d k base sp} (x : Ident) (name : x.text = key)
      (hit : cx.tyAtRec cx.unit base = some (.def_ id)) :
      Number id cx key (d+2) (k+3) (.mk (.field (.mk .selfValue base) x) sp) selfTerm
  | op {d k l r a b} (sp : Span) (add : Bool)
      (left : Number id cx key d k l a) (right : Number id cx key d k r b)
      (lhs : cx.tyAtRec cx.unit l.sp = some .int) (rhs : cx.tyAtRec cx.unit r.sp = some .int) :
      Number id cx key (d+1) (k+3) (.mk (.binary (if add then .add else .sub) l r) sp)
        (if add then Tm.add a b else Tm.sub a b)

inductive Guard (id : Nat) (cx : Cx) (key : String) : Nat → Nat → SExpr → Term .bool → Prop
  | lit {d k} (sp : Span) (b : Bool) :
      Guard id cx key (d+1) (k+1) (.mk (.bool b) sp) (Tm.boolLit b)
  | lt {d k l r a b} (sp : Span)
      (left : Number id cx key d k l a) (right : Number id cx key d k r b)
      (lhs : cx.tyAtRec cx.unit l.sp = some .int) (rhs : cx.tyAtRec cx.unit r.sp = some .int) :
      Guard id cx key (d+1) (k+3) (.mk (.binary .lt l r) sp) (Tm.lt a b)

variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {e : SExpr}

theorem Number.translate {t} (h : Number id cx key d k e t) (layout : Layout s id cx key)
    (extra : Nat) :
    tr (extra+k) .empty Γ cx e = .ok ⟨.int,t⟩ := by
  have no := layout.target.plain
  induction h generalizing extra with
  | lit n hit => exact literal _ n no hit
  | @field d k base sp x name hit =>
    apply project_field (extra+k+1) sp (e := .mk .selfValue base) layout.target name hit
    rw [tr, no.want]
    simp only [layout.self]
    rfl
  | @op d k l r a b sp add _ _ lhs rhs il ir =>
    have vl : bvAt cx l.sp = none := by rw [bvAt, lhs]; rfl
    have vr : bvAt cx r.sp = none := by rw [bvAt, rhs]; rfl
    rw [Nat.add_assoc .. |>.symm, tr, no.want]
    change trBinary (extra+k+2) .empty Γ cx _ l r = _
    have more := il (extra+1)
    rw [Nat.add_right_comm] at more
    cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [trBinary] <;>
      simp only [vl, vr, more, at_int _ (il extra), at_int _ (ir extra)] <;> rfl

theorem Number.term {t} (h : Number id cx key d k e t) (layout : Layout s id cx key) :
    tr k .empty Γ cx e = .ok ⟨.int,t⟩ := by
  simpa only [Nat.zero_add] using h.translate layout 0

theorem Guard.translate {t} (h : Guard id cx key d k e t) (layout : Layout s id cx key) :
    trAt (k+1) .empty Γ cx .bool e = .ok t := by
  have no := layout.target.plain
  have term : tr k .empty Γ cx e = .ok ⟨.bool,t⟩ := by
    cases h with
    | lit => rw [tr, no.want]; rfl
    | @lt d k l r a b sp left right lhs rhs =>
      have vl : bvAt cx l.sp = none := by rw [bvAt, lhs]; rfl
      have vr : bvAt cx r.sp = none := by rw [bvAt, rhs]; rfl
      rw [tr, no.want]
      change trBinary (k+2) .empty Γ cx .lt l r = _
      rw [trBinary]
      simp only [vl, vr, at_int k (left.term layout), at_int k (right.term layout)]
      rfl
  rw [trAt.eq_def]
  change (do let v ← tr k .empty Γ cx e; v.at .bool "an expression") = _
  rw [term]
  rfl

inductive IntegerResult : Option Value → EvalRes → Prop
  | error : IntegerResult none .err
  | ok (n : Int) : IntegerResult (some (.scalar (.int n))) (.ok (.int n))

inductive BooleanResult : Option Value → EvalRes → Prop
  | error : BooleanResult none .err
  | ok (b : Bool) : BooleanResult (some (.scalar (.bool b))) (.ok (.bool b))

theorem checked_result (n : Int) : IntegerResult (checked n) (IntMode.checked64.chk n) := by
  unfold checked
  change IntegerResult _ (if i64 n then .ok (.int n) else .err)
  split <;> constructor

theorem IntegerResult.casesOf {v w} (h : IntegerResult v w) :
    (v = none ∧ w = .err) ∨ ∃ i, v = some (.scalar (.int i)) ∧ w = .ok (.int i) := by
  cases h with
  | error => exact .inl ⟨rfl,rfl⟩
  | ok i => exact .inr ⟨i,rfl,rfl⟩

theorem Number.evaluate {t} (h : Number id cx key d k e t) (s : Schema) (n : Int)
    (want : Option SortTy) :
    IntegerResult (value s true d (receiver key n) want e)
      (evalM elabCfg .empty (targetEnv n) t.e) := by
  induction h generalizing want with
  | lit v => exact checked_result v
  | field x name =>
    subst key
    simp [value, receiver, row, List.lookup]
    exact .ok n
  | @op d k l r a b sp add _ _ _ _ il ir =>
    cases add <;>
      simp only [value, Tm.add, Tm.sub, Bool.false_eq_true, ↓reduceIte, evalM] <;>
      rcases (il none).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (ir (some .int)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;> first | exact .error | exact checked_result _

theorem Guard.evaluate {t} (h : Guard id cx key d k e t) (s : Schema) (n : Int) :
    BooleanResult (value s true d (receiver key n) (some .bool) e)
      (evalM elabCfg .empty (targetEnv n) t.e) := by
  cases h with
  | lit => exact .ok _
  | lt _ left right =>
    simp only [value, Tm.lt, evalM]
    rcases (left.evaluate s n none).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (right.evaluate s n (some .int)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;>
      first | exact .error | exact .ok _

end Pipeline.Surface.Tr.Fragment.Preservation
