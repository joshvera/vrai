import Pipeline.Surface.Tr.Whole.Records.BodyQuantCalls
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

section
variable {c : Cx} {n : Nat} {w : Option Check.Ty} {raw v : V} {z : St}

/-- The checker recognizes both an unsuffixed integer and its direct
negation. Translation consults the outer span in either case. -/
def PlainEndpoint (c : Cx) (e : SExpr) : Prop :=
  Check.untypedLiteral e = true ∧ c.wantAtRec c.unit e.sp = none ∧ bvAt c e.sp = none

theorem PlainEndpoint.value {e : SExpr} (literal : PlainEndpoint c e) :
    ∃ v, tr (k+1) Φ Γ c e = .ok ⟨.int,v⟩ := by
  obtain ⟨shape,plain,ordinary⟩ := literal
  rw [Check.untypedLiteral.eq_def] at shape
  split at shape
  · exact ⟨_,BodyExpr.intValue _ plain ordinary⟩
  · rename_i i p pos
    have value : tr (k+1) Φ Γ c (.mk (.unary .neg (.mk (.int i) p)) pos) =
        .ok ⟨.int,negIntLit i⟩ := by
      change c.wantAtRec c.unit pos = none at plain
      change bvAt c pos = none at ordinary
      rw [tr,plain]
      simp only [ordinary] <;> rfl
    exact ⟨_,value⟩
  · contradiction

theorem PlainEndpoint.term {e : SExpr} (literal : PlainEndpoint c e) :
    ∃ v, trAt (k+2) Φ Γ c .int e = .ok v := by
  obtain ⟨v,t⟩ := literal.value (k := k) (Φ := Φ) (Γ := Γ)
  exact ⟨v,BodyExpr.intAt t⟩

/-- A recorded type can differ from the effective result after a
coercion. TypeWrite supplies compatibility, which preserves layout. -/
theorem reachedLayout {e : SExpr}
    (here : BodyExpr.ExprReached rs d before e w raw after v z n Φ Γ cx τ)
    (keep : BodyStmt.TypeWrite.Survives cx z e.sp) : cx.tyAt e.sp = .ok τ := by
  obtain ⟨_,_,_,expr⟩ := here.toTrace.continuation
  obtain ⟨t,hit,compatible,_⟩ := BodyStmt.TypeWrite.agreement expr here.recording keep
  have same : Front.lay st Front.layDepth t = some τ :=
    (BodyExpr.compatibleLayout compatible).trans here.layout
  simp only [Cx.tyAt,Cx.checkTy,hit,pure,Except.pure,Bind.bind,Except.bind,Cx.lay,
    here.finalState,same]

end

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

/-- The two update forms of the translator. Freshness itself belongs to
the translator and is inferred from its defining equation below. -/
def entryUpdate (k : Nat) (c : Cx) (m : Tm Φ Γ (.map kt vt)) (key : Tm Φ Γ kt)
    (y : SExpr) (rest : List (SExpr × SExpr)) (direct : Bool) : E (Tm Φ Γ (.map kt vt)) := do
  let next ← if direct then do
    pure (Tm.mapUpdate m key (← trAt k Φ Γ c vt y))
  else do
    let x := c.temp "entry"
    let ty := Ty.pair (.map kt vt) kt
    let p ← varAt (Φ := Φ) (Γ := Γ.extend x ty) x ty
    let acc := Tm.fst p
    let idx := Tm.snd p
    let value ← trAt k Φ (Γ.extend x ty) c.deeper vt y
    pure (Tm.letIn x (Tm.pair m key)
      (Tm.ite (Tm.mem idx (Tm.mapDom acc)) (Tm.unreachable (.map kt vt))
        (Tm.mapUpdate acc idx value)))
  trEntries k Φ Γ c kt vt rest next

/-- Keep the translator's own private test as the witness. The defining
equation must hold by reduction for every value, suffix and budget. -/
def entryChoice (m : Tm Φ Γ (.map kt vt)) (key : Tm Φ Γ kt) :
    { direct : Bool // ∀ k c x y rest, trAt k Φ Γ c kt x = .ok key →
      trEntries (k+1) Φ Γ c kt vt ((x,y)::rest) m =
        entryUpdate k c m key y rest direct } :=
  ⟨_,by
    intro k c x y rest hit
    rw [trEntries,hit]
    rfl⟩

def EntryValue (k : Nat) (c : Cx) (m : Tm Φ Γ (.map kt vt)) (key : Tm Φ Γ kt)
    (y : SExpr) : Prop :=
  if (entryChoice m key).val then ∃ b, trAt k Φ Γ c vt y = .ok b
  else ∃ b, trAt k Φ (Γ.extend (c.temp "entry") (.pair (.map kt vt) kt))
    c.deeper vt y = .ok b

/-- A checked head computes the same accumulator before every suffix,
including the suffix of a shorter prefix. -/
theorem entryStep {m : Tm Φ Γ (.map kt vt)} {key : Tm Φ Γ kt} {x y : SExpr}
    (read : trAt k Φ Γ cx kt x = .ok key) (value : EntryValue k cx m key y) :
    ∃ next, ∀ rest, trEntries (k+1) Φ Γ cx kt vt ((x,y)::rest) m =
      trEntries k Φ Γ cx kt vt rest next := by
  unfold EntryValue at value
  split at value
  · rename_i direct
    obtain ⟨b,val⟩ := value
    refine ⟨Tm.mapUpdate m key b,fun rest => ?_⟩
    rw [(entryChoice m key).property _ _ _ _ _ read]
    simp only [entryUpdate,direct,↓reduceIte,val] <;> rfl
  · rename_i guarded
    obtain ⟨b,val⟩ := value
    obtain ⟨p,var⟩ := BodyStmt.Guard.variableRead (Φ := Φ)
      (Γ := Γ.extend (cx.temp "entry") (.pair (.map kt vt) kt))
      (x := cx.temp "entry") (ξ := .pair (.map kt vt) kt) (by simp [TyEnv.extend])
    refine ⟨Tm.letIn (cx.temp "entry") (Tm.pair m key)
      (Tm.ite (Tm.mem (Tm.snd p) (Tm.mapDom (Tm.fst p))) (Tm.unreachable (.map kt vt))
        (Tm.mapUpdate (Tm.fst p) (Tm.snd p) b)),fun rest => ?_⟩
    rw [(entryChoice m key).property _ _ _ _ _ read]
    simp only [entryUpdate,guarded,var,val] <;> rfl

def Entries (k : Nat) (c : Cx) (xs : List (SExpr × SExpr)) (acc : Tm Φ Γ (.map kt vt)) : Prop :=
  ∀ pre x y rest m, xs = pre ++ (x,y)::rest → trEntries k Φ Γ c kt vt pre acc = .ok m →
    ∃ key, trAt (k-1-pre.length) Φ Γ c kt x = .ok key ∧ EntryValue (k-1-pre.length) c m key y

/-- Each value sees only the context selected for this key and the
accumulator produced by exactly the preceding entries. -/
theorem entries {xs : List (SExpr × SExpr)} (enough : xs.length < k)
    {acc : Tm Φ Γ (.map kt vt)} (children : Entries k cx xs acc) :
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
      obtain ⟨key,read,value⟩ := children [] x y xs acc rfl (emptyMapEntries acc)
      obtain ⟨next,step⟩ := entryStep (k := k) read value
      rw [step]
      apply ih (Nat.lt_of_succ_lt_succ enough)
      intro pre p q rest m split prior
      have visit := children ((x,y)::pre) p q rest m (by rw [split]; rfl)
        ((step pre).trans prior)
      rwa [List.length_cons,show k+1-1-(pre.length+1) = k-1-pre.length by omega] at visit

theorem mapLiteral {xs : List (SExpr × SExpr)} (plain : cx.wantAtRec cx.unit sp = none)
    (read : cx.tyAt sp = .ok (.map kt vt)) (enough : xs.length < k)
    (children : Entries k cx xs (Tm.mapEmpty (Φ := Φ) (Γ := Γ) kt vt)) :
    Ready (k+1) Φ Γ cx (.mk (.map xs) sp) (.map kt vt) := by
  obtain ⟨t,term⟩ := entries enough children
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
  unfold rangeMem
  simp only [Bind.bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
