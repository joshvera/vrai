import Pipeline.Surface.Tr.Calls.Composition

/-! Experimental #248. Two bounded integer fields share the product layout
of IntLayout, but the checker keeps their distinct range destinations.
No result of the translator occurs in the input derivations. -/
namespace Pipeline.Surface.Tr.RecordChoice
open _root_.Surface TypedTLA Fragment.Calls

abbrev S := Ty.pair .int .int
abbrev T (Δ : TyEnv) (τ : Ty) := Tm .empty Δ τ
abbrev Path := _root_.Surface.Path

structure Column where
  name : String
  lo : String
  hi : String

def Column.field (c : Column) : Check.Field := ⟨c.name,.range c.lo c.hi⟩

structure Pair where
  id : Nat
  owner : String
  a : Column
  b : Column

def Pair.fields (p : Pair) := [p.a.field,p.b.field]

structure Layout (p : Pair) (st : Check.St) : Prop where
  unique : p.a.name ≠ p.b.name
  clear : st.opaqueTys = []
  slot : st.types[p.id]? = some ⟨p.owner,.struct p.fields⟩
  unit : st.typeUnits[p.id]? = some 0
  state : st.stateTy = some (.def_ p.id)

variable {p : Pair} {cx : Cx} {Δ : TyEnv} {k : Nat} {st : Check.St}

theorem Layout.lay (h : Layout p st) :
    Front.lay st Front.layDepth (.def_ p.id) = some S := by
  rw [Front.layDepth,Front.lay]
  simp only [h.clear,h.slot]
  rfl

theorem Layout.stateOf (h : Layout p st) : Tr.stateOf st = .ok (.def_ p.id,S) := by
  simp only [Tr.stateOf,h.state,h.lay]; rfl

abbrev Plain (cx : Cx) (s : Span) := cx.wantAtRec cx.unit s = none

structure SelfAt (cx : Cx) (Δ : TyEnv) (s : Span) : Prop where
  plain : Plain cx s
  name : cx.self = some "self"
  typed : Δ "self" = some S

def selfTm {s : Span} (h : SelfAt cx Δ s) : T Δ S := ⟨.var "self",.var h.typed⟩

theorem SelfAt.read {s : Span} (h : SelfAt cx Δ s) (n : Nat) :
    trAt (n+2) .empty Δ cx S (.mk .selfValue s) = .ok (selfTm h) := by
  rw [trAt.eq_def]
  simp only [S,tr,h.plain,h.name]
  unfold Tm.var
  split
  · rename_i _ hit
    rw [h.typed] at hit
    cases hit
    rfl
  · rename_i hit
    rw [h.typed] at hit
    contradiction

def proj (right : Bool) (v : T Δ S) : T Δ .int :=
  if right then Tm.snd v else Tm.fst v

inductive Num (p : Pair) (cx : Cx) (Δ : TyEnv) : Nat → SExpr → T Δ .int → Prop where
  | simple {k e t} (h : Form cx Δ k e ⟨.int,t⟩) : Num p cx Δ k e t
  | field {k s b} {x : Ident} {right : Bool} (plain : Plain cx s)
      (base : SelfAt cx Δ b) (ty : cx.tyAtRec cx.unit b = some (.def_ p.id))
      (hit : p.fields.findIdx? (·.name == x.text) = some right.toNat) :
      Num p cx Δ (k+3) (.mk (.field (.mk .selfValue b) x) s) (proj right (selfTm base))
  | arith {k s l r a b} (minus : Bool) (plain : Plain cx s)
      (left : Num p cx Δ (if minus then k+1 else k) l a) (right : Num p cx Δ k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      Num p cx Δ (k+3) (.mk (.binary (if minus then .sub else .add) l r) s)
        (if minus then Tm.sub a b else Tm.add a b)

theorem Num.sound {e t} (layout : Layout p cx.st) (h : Num p cx Δ k e t) :
    tr k .empty Δ cx e = .ok ⟨_,t⟩ := by
  induction h with
  | simple h => exact translate h
  | @field k s b x right plain base ty hit =>
    have read : readsHandler cx (.def_ p.id) = .ok () := by
      rw [readsHandler,layout.clear]; rfl
    have decl : cx.structFields (.def_ p.id) = .ok p.fields := by
      rw [Cx.structFields,layout.slot]; rfl
    have ts : p.fields.mapM (fun f => cx.lay f.ty) = .ok [.int,.int] := rfl
    have checked : cx.checkTy ((.mk .selfValue b : SExpr).sp) = .ok (.def_ p.id) := by
      change cx.checkTy b = _
      rw [Cx.checkTy,ty]; rfl
    rw [tr,plain]
    simp only [checked,Bind.bind,Except.bind,read,decl,ts,hit]
    erw [base.read k]
    cases right <;> rfl
  | arith minus plain _ _ lhs rhs left right =>
    cases minus <;> simp only [Bool.false_eq_true,↓reduceIte] at left ⊢ <;> rw [tr,plain] <;>
      simp only [Bool.false_eq_true,↓reduceIte,trBinary,lhs,rhs,left,integerAt left,integerAt right] <;> rfl

end Pipeline.Surface.Tr.RecordChoice
