import Pipeline.Surface.Tr.Fuel
import Pipeline.Surface.Tr.Whole.Records.BodyQuant
import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardTerms

/-! F0019, #440. Collection terms at a plain expression occurrence.
The caller owns expectedV and lookup coherence. The recursive arguments
here are the individual elements, endpoints and probes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {kt vt τ : Ty} {st before after : St} {rs : BodyLimits.RequestRoots st}

open BodyExpr (Ready readyOfValue)

/-- Preserve occurrences rather than set membership. Equal entries at
different indices have different allowances. -/
def Elements (k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty) (xs : List SExpr) : Prop :=
  ∀ i x, xs[i]? = some x → ∃ a, trAt (k-1-i) Φ Γ c τ x = .ok a

theorem elements {xs : List SExpr} (enough : xs.length < k)
    (children : Elements k Φ Γ cx τ xs) :
    ∃ ts, trListAt k Φ Γ cx τ xs = .ok ts ∧ ts.length = xs.length := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => exact ⟨[], emptySetElements τ, rfl⟩
  | cons x xs ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨a,head⟩ := children 0 x rfl
      obtain ⟨ts,tail,len⟩ := ih (Nat.lt_of_succ_lt_succ enough) (by
        intro i y pos
        rw [show k-1-i = k+1-1-(i+1) by omega]
        exact children (i+1) y pos)
      refine ⟨a :: ts,?_,by simp [len]⟩
      change trAt k Φ Γ cx τ x = .ok a at head
      rw [trListAt,head,tail]
      rfl

/-- Use the existing fuel theorem through the empty statement suffix. -/
theorem moreValue {n : Nat} {e : SExpr} {t : STm Φ Γ}
    (le : k ≤ n) (hit : tr k Φ Γ cx e = .ok t) : tr n Φ Γ cx e = .ok t := by
  have block : trBlock (k+1) Φ Γ cx [] e = .ok t := by rw [trBlock]; exact hit
  have done := trBlock_mono (Nat.succ_le_succ le) block
  rw [trBlock] at done
  exact done

/-- The BV override in trAt spends one less wrapper than tr. It needs
the same occurrences at the larger allowance, only for nonempty sets. -/
theorem setLiteral {xs : List SExpr} (plain : cx.wantAtRec cx.unit sp = none)
    (read : cx.tyAt sp = .ok (.set τ)) (enough : xs.length < k)
    (items : Elements k Φ Γ cx τ xs) :
    Ready (k+1) Φ Γ cx (.mk (.set xs) sp) (.set τ) := by
  obtain ⟨ts,h,len⟩ := elements enough items
  clear len
  have term : tr (k+1) Φ Γ cx (.mk (.set xs) sp) = .ok ⟨.set τ,setLit τ ts⟩ := by
    rw [tr,plain]
    simp only [read,Bind.bind,Except.bind,h] <;> rfl
  refine ⟨⟨_,term⟩,?_⟩
  cases τ
  case bv s w =>
    cases xs with
    | nil => simp [trAt.eq_def,term,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]
    | cons x xs =>
      have more := moreValue (Nat.le_succ _) term
      rw [tr,plain] at more
      cases extra : trListAt (k+1) Φ Γ cx (.bv s w) (x :: xs) with
      | error err =>
        simp only [read,Bind.bind,Except.bind,extra] at more
        contradiction
      | ok us =>
        simp [trAt.eq_def,extra,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]
  all_goals simp [trAt.eq_def,term,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

theorem emptyBracesMap (plain : cx.wantAtRec cx.unit sp = none)
    (read : cx.tyAt sp = .ok (.map kt vt)) :
    Ready (k+1) Φ Γ cx (.mk (.set []) sp) (.map kt vt) := by
  have term : tr (k+1) Φ Γ cx (.mk (.set []) sp) = .ok ⟨.map kt vt,Tm.mapEmpty kt vt⟩ := by
    rw [tr,plain]
    simp only [read,Bind.bind,Except.bind] <;> rfl
  exact ⟨⟨_,term⟩,by simp [trAt.eq_def,term,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]⟩

def Entries (k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (kt vt : Ty)
    (xs : List (SExpr × SExpr)) : Prop :=
  ∀ i x y, xs[i]? = some (x,y) →
    (∃ a, trAt (k-1-i) Φ Γ c kt x = .ok a) ∧
    (∃ b, trAt (k-1-i) Φ Γ c vt y = .ok b) ∧
    (∃ b, trAt (k-1-i) Φ (Γ.extend (c.temp "entry") (.pair (.map kt vt) kt))
      c.deeper vt y = .ok b)

/-- Visibly distinct keys use an update. A possible collision binds the
partial map and key while translating the value. Both branches resume in
the original environment, with one less unit for the remaining pairs. -/
theorem entries {xs : List (SExpr × SExpr)} (enough : xs.length < k)
    (children : Entries k Φ Γ cx kt vt xs) (acc : Tm Φ Γ (.map kt vt)) :
    ∃ t, trEntries k Φ Γ cx kt vt xs acc = .ok t := by
  induction xs generalizing k acc with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => exact ⟨_,emptyMapEntries acc⟩
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨⟨a,key⟩,⟨b,val⟩,⟨v,guarded⟩⟩ := children 0 x y rfl
      change trAt k Φ Γ cx kt x = .ok a at key
      change trAt k Φ Γ cx vt y = .ok b at val
      change trAt k Φ (Γ.extend (cx.temp "entry") (.pair (.map kt vt) kt))
        cx.deeper vt y = .ok v at guarded
      have rest := ih (Nat.lt_of_succ_lt_succ enough) (by
        intro i p q pos
        rw [show k-1-i = k+1-1-(i+1) by omega]
        exact children (i+1) p q pos)
      obtain ⟨_,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ)
        (Γ := Γ.extend (cx.temp "entry") (.pair (.map kt vt) kt))
        (x := cx.temp "entry") (ξ := .pair (.map kt vt) kt) (by simp [TyEnv.extend])
      rw [trEntries,key]
      simp only [Bind.bind,Except.bind,val,read,guarded,pure,Except.pure]
      split <;> first | exact rest _ | (rename_i bad; split at bad <;> contradiction)

theorem mapLiteral {xs : List (SExpr × SExpr)} (plain : cx.wantAtRec cx.unit sp = none)
    (read : cx.tyAt sp = .ok (.map kt vt)) (enough : xs.length < k)
    (children : Entries k Φ Γ cx kt vt xs) :
    Ready (k+1) Φ Γ cx (.mk (.map xs) sp) (.map kt vt) := by
  obtain ⟨t,term⟩ := entries enough children (Tm.mapEmpty kt vt)
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨t,?_⟩
  rw [tr,plain]
  simp only [read,Bind.bind,Except.bind,term] <;> rfl

theorem interval {lo hi : SExpr} {inc : Bool} {w : Option Check.Ty}
    {v raw : V} {z : St}
    (here : BodyExpr.ExprReached rs (d+1) before (.mk (.range lo hi inc) sp)
      w raw after v z (k+1) Φ Γ cx τ)
    (go : BodyExpr.Descent rs d Φ Γ cx) (plain : cx.wantAtRec cx.unit sp = none) :
    Ready (k+1) Φ Γ cx (.mk (.range lo hi inc) sp) τ := by
  have layout := here.toTrace.intrinsicLayout.trans here.layout
  obtain ⟨ty,term⟩ := go.intervalTerm plain here.toFrame here.path here.body
  rw [ty] at layout
  cases layout
  exact readyOfValue (by rintro ⟨_,h⟩; cases h) term

variable {l r : SExpr}

theorem bitMembership {s w} (plain : cx.wantAtRec cx.unit sp = none)
    (bits : (bvAt cx l.sp <|> bvAt cx r.sp) = some (s,w))
    (probe : ∃ a, trAt k Φ Γ cx (.bv s w) l = .ok a)
    (domain : ∃ b, trAt k Φ Γ cx (.set (.bv s w)) r = .ok b) :
    Ready (k+2) Φ Γ cx (.mk (.binary .in_ l r) sp) .bool := by
  obtain ⟨a,left⟩ := probe
  obtain ⟨b,right⟩ := domain
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨Tm.mem a b,?_⟩
  by_cases direct : ∃ lo hi inc pos, r = .mk (.range lo hi inc) pos
  · obtain ⟨lo,hi,inc,pos,rfl⟩ := direct
    rw [tr,plain,trBinary]
    simp only [bits,left,right] <;> rfl
  · rw [tr,plain,trBinary]
    · simp only [bits,left,right] <;> rfl
    · exact fun lo hi inc pos eq => direct ⟨lo,hi,inc,pos,eq⟩

theorem setMembership (plain : cx.wantAtRec cx.unit sp = none)
    (ordinary : (bvAt cx l.sp <|> bvAt cx r.sp) = none)
    (indirect : ¬ ∃ lo hi inc pos, r = .mk (.range lo hi inc) pos)
    (probe : ∃ a, trAt k Φ Γ cx τ l = .ok a)
    (domain : ∃ b, tr k Φ Γ cx r = .ok ⟨.set τ,b⟩) :
    Ready (k+2) Φ Γ cx (.mk (.binary .in_ l r) sp) .bool := by
  obtain ⟨a,left⟩ := probe
  obtain ⟨b,right⟩ := domain
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨Tm.mem a b,?_⟩
  rw [tr,plain,trBinary]
  · simp only [ordinary,right,left,Bind.bind,Except.bind,STm.at,Tm.at?,↓reduceDIte,
      Tm.cast,pure,Except.pure] <;> rfl
  · exact fun lo hi inc pos eq => indirect ⟨lo,hi,inc,pos,eq⟩

theorem rangeMembership {lo hi : SExpr} {pos : Span} {inc : Bool}
    (plain : cx.wantAtRec cx.unit sp = none)
    (ordinary : (bvAt cx l.sp <|> bvAt cx pos) = none)
    (probe : ∃ a, trAt k Φ Γ cx .int l = .ok a)
    (low : ∃ b, trAt k Φ Γ cx .int lo = .ok b)
    (high : ∃ c, trAt k Φ Γ cx .int hi = .ok c) :
    Ready (k+2) Φ Γ cx (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) sp) .bool := by
  obtain ⟨a,left⟩ := probe
  obtain ⟨b,lower⟩ := low
  obtain ⟨c,upper⟩ := high
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  have bits : (bvAt cx l.sp <|> bvAt cx (.mk (.range lo hi inc) pos : SExpr).sp) = none := ordinary
  rw [tr,plain,trBinary]
  simp only [bits,left,lower,upper,Bind.bind,Except.bind]
  let x := generated "range"
  let t := Ty.pair .int (.pair .int .int)
  obtain ⟨_,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Γ.extend x t)
    (x := x) (ξ := t) (by simp [TyEnv.extend])
  unfold rangeMem
  simp only [read,Bind.bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 1200000 in
/-- The checker has only an intrinsic contains_key rule. A declared
method, including a function named contains, dispatches first. -/
theorem containsKey {key : SExpr} {label : Option _root_.Surface.Ident}
    {m : Span} {a b : Check.Ty} (plain : cx.wantAtRec cx.unit sp = none)
    (receiver : cx.checkTy r.sp = .ok (.map a b))
    (ordinary : ¬ ∃ lo hi inc pos, r = .mk (.range lo hi inc) pos)
    (builtin : cx.resAtRec cx.unit m = none)
    (term : ∃ t, tr k Φ Γ cx r = .ok ⟨.map kt vt,t⟩)
    (probe : ∃ u, trAt k Φ Γ cx kt key = .ok u) :
    Ready (k+2) Φ Γ cx (.mk (.method r ⟨"contains_key",m⟩ [.mk label key]) sp) .bool := by
  obtain ⟨t,recv⟩ := term
  obtain ⟨u,arg⟩ := probe
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨Tm.mem u (Tm.mapDom t),?_⟩
  rw [tr,plain,trMethod]
  · simp only [receiver,readsHandler,Bind.bind,Except.bind,pure,Except.pure,
      recv,builtin,castMethod,List.getElem?_cons_zero,arg,STm.at,Tm.at?,↓reduceDIte,Tm.cast] <;> rfl
  · exact fun lo hi inc pos eq => ordinary ⟨lo,hi,inc,pos,eq⟩

theorem mapsValue {id path call : Span} {a b : Option _root_.Surface.Ident}
    (plain : cx.wantAtRec cx.unit sp = none) (builtin : cx.resAtRec cx.unit path = none)
    (keys : ∃ u, tr k Φ Γ cx l = .ok ⟨.set kt,u⟩)
    (values : ∃ v, tr k Φ Γ cx r = .ok ⟨.set vt,v⟩) :
    Ready (k+2) Φ Γ cx (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk a l,.mk b r]) sp) (.set (.map kt vt)) := by
  obtain ⟨u,left⟩ := keys
  obtain ⟨v,right⟩ := values
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨Tm.setMaps u v,?_⟩
  rw [tr,plain,trCall]
  simp only [builtin,Bind.bind,Except.bind,pure,Except.pure,List.map_cons,List.map_nil,
    left,right,STm.at,Tm.at?,↓reduceDIte,Tm.cast] <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
