import Pipeline.Surface.Tr.Whole.Records.BodyQuant

/-! F0019, #440. A successful closed enumeration can be quoted again
after introducing the pick variables. Its count does not depend on the
target typing environment. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {kt vt τ : Ty} {st before after : St} {rs : BodyLimits.RequestRoots st}

variable {Δ : TyEnv}

/-- Preserve success only. The terms have different environment indices. -/
private def QuotesIn (Φ : FnTyEnv) (Γ Δ : TyEnv) (τ : Ty) : Prop :=
  ∀ {v} {t : Tm Φ Γ τ}, quoteAt τ v = some t →
    ∃ u : Tm Φ Δ τ, quoteAt τ v = some u

private theorem quoteList {xs : List Val} {ts : List (Tm Φ Γ τ)} (item : QuotesIn Φ Γ Δ τ)
    (hit : quoteAllAt τ xs = some ts) :
    ∃ us : List (Tm Φ Δ τ), quoteAllAt τ xs = some us ∧ us.length = ts.length := by
  induction xs generalizing ts with
  | nil =>
    rw [quoteAllAt] at hit
    cases hit
    exact ⟨[],by rw [quoteAllAt],rfl⟩
  | cons v xs ih =>
    rw [quoteAllAt] at hit
    obtain ⟨a,head,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨as,tail,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨b,left⟩ := item head
    obtain ⟨bs,right,len⟩ := ih tail
    refine ⟨b :: bs,?_,congrArg Nat.succ len⟩
    rw [quoteAllAt,left,right]
    rfl

private theorem quoteEntries {xs : List (Val × Val)} {t : Tm Φ Γ (.map kt vt)}
    (key : QuotesIn Φ Γ Δ kt) (value : QuotesIn Φ Γ Δ vt)
    (hit : quotePairsAt kt vt xs = some t) :
    ∃ u : Tm Φ Δ (.map kt vt), quotePairsAt kt vt xs = some u := by
  induction xs generalizing t with
  | nil => rw [quotePairsAt]; exact ⟨_,rfl⟩
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [quotePairsAt] at hit
    obtain ⟨_,tail,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,right,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,acc⟩ := ih tail
    obtain ⟨_,k⟩ := key left
    obtain ⟨_,v⟩ := value right
    rw [quotePairsAt,acc,k,v]
    exact ⟨_,rfl⟩

set_option maxHeartbeats 1200000 in
private theorem quoteValue (Φ : FnTyEnv) (Γ Δ : TyEnv) (τ : Ty) : QuotesIn Φ Γ Δ τ := by
  induction τ with
  | pair a b left right =>
    intro v t hit
    cases v <;> rw [quoteAt] at hit <;> try contradiction
    obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,second,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,x⟩ := left first
    obtain ⟨_,y⟩ := right second
    rw [quoteAt,x,y]
    exact ⟨_,rfl⟩
  | sum a b left right =>
    intro v t hit
    cases v <;> rw [quoteAt] at hit <;> try contradiction
    · obtain ⟨_,item,_⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,x⟩ := left item
      rw [quoteAt,x]
      exact ⟨_,rfl⟩
    · obtain ⟨_,item,_⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,x⟩ := right item
      rw [quoteAt,x]
      exact ⟨_,rfl⟩
  | set a ih | seq a ih =>
    intro v t hit
    cases v <;> rw [quoteAt] at hit <;> try contradiction
    obtain ⟨_,items,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,xs,_⟩ := quoteList ih items
    rw [quoteAt,xs]
    exact ⟨_,rfl⟩
  | map a b key value =>
    intro v t hit
    cases v <;> rw [quoteAt] at hit <;> try contradiction
    rw [quoteAt]
    exact quoteEntries key value hit
  | bool | int | atom | range | bv =>
    intro v t hit
    cases v <;> rw [quoteAt] at hit ⊢ <;> first | contradiction | exact ⟨_,rfl⟩

/-- The evaluator always starts in the empty environment. The second
visit changes the type of the quoted list, without changing its length. -/
theorem closedCount {keys : List (Tm Φ Γ kt)} {dom : TypedTLA.Expr} {what : String}
    (hit : closedElems what kt dom = .ok keys) (Δ : TyEnv) :
    ∃ ks : List (Tm Φ Δ kt), closedElems what kt dom = .ok ks ∧ ks.length = keys.length := by
  unfold closedElems at hit ⊢
  split at hit
  · rename_i vs eval
    cases read : (quoteAllAt kt vs : Option (List (Tm Φ Γ kt))) with
    | none => rw [read] at hit; contradiction
    | some ts =>
      rw [read] at hit
      cases hit
      obtain ⟨ks,quoted,len⟩ := quoteList (quoteValue Φ Γ Δ kt) read
      refine ⟨ks,?_,len⟩
      simp only [eval,quoted] <;> rfl
  · contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
