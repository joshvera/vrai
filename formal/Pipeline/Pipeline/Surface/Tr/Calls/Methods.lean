import Std.Do
import Std.Tactic.Do
import Pipeline.Surface.Tr.Expr

/-! Experimental F0019 / #248. Built-in calls on typed collections.
The operation fixes both the argument positions and the exact output term.
Resolution, receiver type and the child translations are checked separately. -/

namespace Pipeline.Surface.Tr.Fragment.Calls
open _root_.Surface TypedTLA Std.Do
open Pipeline.Surface.Front (CTy)

abbrev Term (Δ : TyEnv) := STm .empty Δ
abbrev Input (Δ : TyEnv) := SExpr × Tm .empty Δ .int

def positional {Δ : TyEnv} (xs : List (Input Δ)) : List SArg :=
  xs.map fun x => .mk none x.1

/-- Range length has a separate translation before receiver dispatch. -/
def regular : SExpr → Prop
  | .mk (.range ..) _ => False
  | _ => True

/-- The shape required at a collection site. The checker has recorded a
collection type and the method name has no user-defined resolution. -/
structure Site (cx : Cx) (recv : SExpr) (m outer : Span) (c : CTy) : Prop where
  plain : cx.wantAtRec cx.unit outer = none
  builtin : cx.resAtRec cx.unit m = none
  checked : cx.tyAtRec cx.unit recv.sp = some c
  ordinary : regular recv

variable {cx : Cx} {Δ : TyEnv} {k : Nat} {e : SExpr} {r out : Term Δ}
  {name : String} {xs : List (Input Δ)} {c : CTy} {m sp : Span}

private theorem xy (cx : Cx) : cx.temp "minX" ≠ cx.temp "minY" := by
  simp [Cx.temp,generated,String.append_left_inj]; decide

/-- A choice from a named set. The second read sits under the generated
binder, so it must still refer to the same set. -/
def least (cx : Cx) {z : Var} (hit : Δ z = some (.set .int))
    (fresh : z ≠ cx.temp "minX") : Tm .empty Δ .int :=
  Tm.choose (cx.temp "minX") ⟨.var z,.var hit⟩
    (Tm.forallIn (τ := .int) (cx.temp "minY")
      ⟨.var z,.var (by simp [TyEnv.extend,fresh,hit])⟩
      (Tm.le ⟨.var (cx.temp "minX"),.var (by simp [TyEnv.extend,xy])⟩
        ⟨.var (cx.temp "minY"),.var (by simp [TyEnv.extend])⟩))

private theorem readVar {v : Var} {τ : Ty} (hit : Δ v = some τ) :
    varAt (Φ := .empty) (Γ := Δ) v τ = .ok ⟨.var v,.var hit⟩ := by
  unfold varAt Tm.var
  split
  · rename_i _ ht
    rw [hit] at ht
    cases ht
    simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
  · rename_i h
    rw [hit] at h
    contradiction

private theorem minimumVar {z : Var} (hit : Δ z = some (.set .int))
    (fresh : z ≠ cx.temp "minX") :
    minMax .empty Δ cx true ⟨.var z,.var hit⟩ = .ok (least cx hit fresh) := by
  have h₂ : (Δ.extend (cx.temp "minX") .int) z = some (.set .int) := by
    simp [TyEnv.extend,fresh,hit]
  let both := (Δ.extend (cx.temp "minX") .int).extend (cx.temp "minY") .int
  have hx : both (cx.temp "minX") = some .int := by simp [both,TyEnv.extend,xy]
  have hy : both (cx.temp "minY") = some .int := by simp [both,TyEnv.extend]
  simp only [minMax,readVar hit,readVar h₂,readVar hx,readVar hy]
  rfl

private theorem sx (cx : Cx) : cx.temp "minSet" ≠ cx.temp "minX" := by
  simp [Cx.temp,generated,String.append_left_inj]; decide

/-- Compound sets are evaluated once and bound before the choice. -/
def leastOf (cx : Cx) (v : Tm .empty Δ (.set .int)) : Tm .empty Δ .int :=
  Tm.letIn (cx.temp "minSet") v (least cx (by simp [TyEnv.extend]) (sx cx))

private theorem minimumOf {v : Tm .empty Δ (.set .int)}
    (compound : ∀ z, v.e ≠ .var z) :
    minMax .empty Δ cx true v = .ok (leastOf cx v) := by
  let outer := Δ.extend (cx.temp "minSet") (.set .int)
  let inner := outer.extend (cx.temp "minX") .int
  let both := inner.extend (cx.temp "minY") .int
  have h₁ : outer (cx.temp "minSet") = some (.set .int) := by simp [outer,TyEnv.extend]
  have h₂ : inner (cx.temp "minSet") = some (.set .int) := by simp [inner,TyEnv.extend,sx,h₁]
  have hx : both (cx.temp "minX") = some .int := by simp [both,inner,TyEnv.extend,xy]
  have hy : both (cx.temp "minY") = some .int := by simp [both,TyEnv.extend]
  simp only [minMax,ite_true,readVar h₁,readVar h₂,readVar hx,readVar hy]
  rfl

/-- Shape and output for each spelling. The two positions of update and
slice remain distinct even when both have the same type. -/
inductive Method (cx : Cx) {Δ : TyEnv} :
    CTy → Term Δ → String → List (Input Δ) → Term Δ → Prop where
  | update (v : Tm .empty Δ (.map .int .int)) (a b : Input Δ) :
      Method cx (.map .int .int) ⟨_,v⟩ "update" [a,b] ⟨_,Tm.mapUpdate v a.2 b.2⟩
  | keys (v : Tm .empty Δ (.map .int .int)) :
      Method cx (.map .int .int) ⟨_,v⟩ "keys" [] ⟨_,Tm.mapDom v⟩
  | mapLen (v : Tm .empty Δ (.map .int .int)) :
      Method cx (.map .int .int) ⟨_,v⟩ "len" [] ⟨_,Tm.setCard (Tm.mapDom v)⟩
  | mapEmpty (v : Tm .empty Δ (.map .int .int)) :
      Method cx (.map .int .int) ⟨_,v⟩ "is_empty" [] ⟨_,Tm.eq v (Tm.mapEmpty .int .int)⟩
  | setLen (v : Tm .empty Δ (.set .int)) :
      Method cx (.set .int) ⟨_,v⟩ "len" [] ⟨_,Tm.setCard v⟩
  | setEmpty (v : Tm .empty Δ (.set .int)) :
      Method cx (.set .int) ⟨_,v⟩ "is_empty" [] ⟨_,Tm.eq v (Tm.setEmpty .int)⟩
  | subsets (v : Tm .empty Δ (.set .int)) :
      Method cx (.set .int) ⟨_,v⟩ "subsets" [] ⟨_,Tm.powerset v⟩
  | seqLen (v : Tm .empty Δ (.seq .int)) :
      Method cx (.seq .int) ⟨_,v⟩ "len" [] ⟨_,Tm.seqLen v⟩
  | seqEmpty (v : Tm .empty Δ (.seq .int)) :
      Method cx (.seq .int) ⟨_,v⟩ "is_empty" [] ⟨_,Tm.eq (Tm.seqLen v) (Tm.intLit 0)⟩
  | push (v : Tm .empty Δ (.seq .int)) (a : Input Δ) :
      Method cx (.seq .int) ⟨_,v⟩ "push" [a] ⟨_,Tm.seqAppend v (Tm.seqSingle a.2)⟩
  | slice (v : Tm .empty Δ (.seq .int)) (a b : Input Δ) :
      Method cx (.seq .int) ⟨_,v⟩ "slice" [a,b] ⟨_,Tm.seqSlice v a.2 b.2⟩
  | tail (v : Tm .empty Δ (.seq .int)) :
      Method cx (.seq .int) ⟨_,v⟩ "tail" [] ⟨_,Tm.tail v⟩
  | min {z : Var} (hit : Δ z = some (.set .int)) (fresh : z ≠ cx.temp "minX") :
      Method cx (.set .int) ⟨_,⟨.var z,.var hit⟩⟩ "min" [] ⟨_,least cx hit fresh⟩
  | minOf (v : Tm .empty Δ (.set .int)) (compound : ∀ z, v.e ≠ .var z) :
      Method cx (.set .int) ⟨_,v⟩ "min" [] ⟨_,leastOf cx v⟩
  | head (v : Tm .empty Δ (.seq .int)) :
      Method cx (.seq .int) ⟨_,v⟩ "head" [] ⟨_,Tm.head v⟩

theorem integerAt {t : Tm .empty Δ .int} (h : tr k .empty Δ cx e = .ok ⟨_,t⟩) :
    trAt (k+1) .empty Δ cx .int e = .ok t := by
  rw [trAt.eq_def]
  simp only [h]
  rfl

theorem applyMethod (site : Site cx e m sp c) (op : Method cx c r name xs out)
    (recv : tr (k+1) .empty Δ cx e = .ok r)
    (args : ∀ a ∈ xs, tr k .empty Δ cx a.1 = .ok ⟨_,a.2⟩) :
    tr (k+3) .empty Δ cx (.mk (.method e ⟨name,m⟩ (positional xs)) sp) = .ok out := by
  rw [tr,site.plain]
  change trMethod (k+2) .empty Δ cx e ⟨name,m⟩ (positional xs) = _
  have read : readsHandler cx c = .ok () := by cases op <;> rfl
  rw [trMethod.eq_def]
  simp only [Cx.checkTy,site.checked,pure,Except.pure,Bind.bind,Except.bind,read]
  split
  · have bad := site.ordinary
    simp [regular] at bad
  · simp only [recv,site.builtin]
    cases op
    case min hit fresh =>
      change (do
        let v ← minMax .empty Δ cx true ⟨.var _,.var hit⟩
        pure (⟨_,v⟩ : Term Δ)) = _
      rw [minimumVar hit fresh]
      rfl
    case minOf v compound =>
      change (do
        let w ← minMax .empty Δ cx true v
        pure (⟨_,w⟩ : Term Δ)) = _
      rw [minimumOf compound]
      rfl
    all_goals first
      | rfl
      | (have l := integerAt (args _ (.head _))
         try have u := integerAt (args _ (.tail _ (.head _)))
         simp only [positional,List.map_cons,List.map_nil,List.getElem?_cons_zero,
           List.getElem?_cons_succ, *]
         rfl)

end Pipeline.Surface.Tr.Fragment.Calls
