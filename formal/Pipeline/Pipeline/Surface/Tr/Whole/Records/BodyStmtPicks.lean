import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardTerms

/-! F0019, #440. A closed map choice quotes its keys twice. Binding
the intermediate picks changes the environment between these reads. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA

variable {Φ : FnTyEnv} {Γ Δ : TyEnv} {c : Cx} {k v : Ty}

namespace Picks

private def Quotes (Φ : FnTyEnv) (Γ Δ : TyEnv) (t : Ty) : Prop :=
  ∀ x a, quoteAt (Φ := Φ) (Γ := Γ) t x = some a →
    ∃ b, quoteAt (Φ := Φ) (Γ := Δ) t x = some b

private theorem quoteList (ih : Quotes Φ Γ Δ k) {xs as}
    (h : quoteAllAt (Φ := Φ) (Γ := Γ) k xs = some as) :
    ∃ bs, quoteAllAt (Φ := Φ) (Γ := Δ) k xs = some bs ∧ bs.length = as.length := by
  induction xs generalizing as with
  | nil => rw [quoteAllAt] at h; cases h; exact ⟨[],rfl,rfl⟩
  | cons x xs rest =>
    rw [quoteAllAt] at h ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨a,one,as,tail,rfl⟩ := h
    obtain ⟨b,read⟩ := ih _ _ one
    obtain ⟨bs,more,len⟩ := rest tail
    rw [read,more]
    exact ⟨_,rfl,congrArg Nat.succ len⟩

private theorem quoteEntries (keys : Quotes Φ Γ Δ k) (vals : Quotes Φ Γ Δ v) {es a}
    (h : quotePairsAt (Φ := Φ) (Γ := Γ) k v es = some a) :
    ∃ b, quotePairsAt (Φ := Φ) (Γ := Δ) k v es = some b := by
  induction es generalizing a with
  | nil => exact ⟨_,rfl⟩
  | cons pair es ih =>
    obtain ⟨x,y⟩ := pair
    rw [quotePairsAt] at h ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,tail,_,key,_,val,_⟩ := h
    obtain ⟨_,read⟩ := ih tail
    obtain ⟨_,kx⟩ := keys _ _ key
    obtain ⟨_,vy⟩ := vals _ _ val
    rw [read,kx,vy]
    exact ⟨_,rfl⟩

private theorem quoteTerm : Quotes Φ Γ Δ k := by
  induction k <;> intro x a h <;> cases x <;> rw [quoteAt] at h ⊢ <;>
    try first | contradiction | exact ⟨_,rfl⟩
  case map.map => exact quoteEntries (by assumption) (by assumption) h
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  case pair.pair _ _ left right x y =>
    obtain ⟨_,hx,_,hy,_⟩ := h
    obtain ⟨_,kx⟩ := left _ _ hx
    obtain ⟨_,vy⟩ := right _ _ hy
    rw [kx,vy]
    exact ⟨_,rfl⟩
  case sum.inl _ _ left right x =>
    obtain ⟨_,hx,_⟩ := h
    obtain ⟨_,eq⟩ := left _ _ hx
    rw [eq]
    exact ⟨_,rfl⟩
  case sum.inr _ _ left right x =>
    obtain ⟨_,hx,_⟩ := h
    obtain ⟨_,eq⟩ := right _ _ hx
    rw [eq]
    exact ⟨_,rfl⟩
  all_goals
    obtain ⟨_,hx,_⟩ := h
    obtain ⟨_,eq,_⟩ := quoteList (Δ := Δ) (by assumption) hx
    rw [eq]
    exact ⟨_,rfl⟩

theorem closedKeys {d ks} (h : closedElems (Φ := Φ) (Γ := Γ) "maps" k d = .ok ks)
    (Δ : TyEnv) : ∃ ts, closedElems (Φ := Φ) (Γ := Δ) "maps" k d = .ok ts ∧
      ts.length = ks.length := by
  unfold closedElems at h ⊢
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i xs quoted
  cases h
  obtain ⟨ts,read,len⟩ := quoteList (Δ := Δ) quoteTerm quoted
  simp only [read]
  exact ⟨_,rfl,len⟩

variable {F : TyEnv → Type} {alg : Alg Φ F} {x : String} {n : Nat}
  {d : TypedTLA.Expr} {r : SExpr} {is : List Nat}

def pick (c : Cx) (i : Nat) := c.temp s!"pick{i}"

def extend (c : Cx) (v : Ty) (Γ : TyEnv) (is : List Nat) :=
  is.foldl (fun Δ i => Δ.extend (pick c i) v) Γ

theorem preserved (fresh : ∀ i, pick c i ∉ c.live) :
    Preserves c Γ (extend c v Γ is) := by
  induction is generalizing Γ with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    intro y hy
    have ne : y ≠ pick c i := fun eq => fresh i (eq ▸ hy)
    exact (ih (Γ := Γ.extend (pick c i) v) y hy).trans (by simp [TyEnv.extend,ne])

theorem present {i} (h : Γ (pick c i) = some v ∨ i ∈ is) :
    extend c v Γ is (pick c i) = some v := by
  induction is generalizing Γ with
  | nil => exact h.resolve_right (by simp)
  | cons j is ih =>
    apply ih (Γ := Γ.extend (pick c j) v)
    by_cases eq : pick c i = pick c j
    · exact .inl (by simp [TyEnv.extend,eq])
    · have ne : i ≠ j := fun e => eq (e ▸ rfl)
      simpa [TyEnv.extend,eq,ne] using h

theorem updates (ks : List (Tm Φ Γ k)) (start : Nat) (m : Tm Φ Γ (.map k v))
    (read : ∀ i, start ≤ i → i < start + ks.length → Γ (pick c i) = some v) :
    ∃ t, (ks.zipIdx start).foldlM (fun m (a,i) => do
      return Tm.mapUpdate m a (← varAt (pick c i) v)) m = .ok t := by
  induction ks generalizing start m with
  | nil => exact ⟨_,rfl⟩
  | cons a ks ih =>
    simp only [List.length_cons] at read
    obtain ⟨w,ok⟩ := Guard.variableRead (Φ := Φ) (read start (by omega) (by omega))
    obtain ⟨t,done⟩ := ih (start+1) (Tm.mapUpdate m a w) (fun i l u => read i (by omega) (by omega))
    rw [List.zipIdx_cons,List.foldlM_cons]
    simp only [ok,Bind.bind,Except.bind,pure,Except.pure]
    exact ⟨t,done⟩

/-- Each subsequent value set is translated with the preceding picks
in scope. Empty key sets require no repeated value translation. -/
def Values (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (n : Nat) (v : Ty) (r : SExpr) :
    List Nat → Prop
  | [] => True
  | i :: is => (∃ t, trAt (n-1) Φ Γ c (.set v) r = .ok t) ∧
    Values Φ (Γ.extend (pick c i) v) c (n-1) v r is

theorem loop {body : (Δ : TyEnv) → Cx → E (F Δ)}
    (enough : is.length < n)
    (vals : Values Φ Γ c n v r is)
    (ready : ∃ ks, closedElems (Φ := Φ) (Γ := extend c v Γ is) "maps" k d = .ok ks ∧
      ∀ i, i < ks.length → extend c v Γ is (pick c i) = some v)
    (resume : ∃ a, body ((extend c v Γ is).extend (c.name x) (.map k v)) (c.bind x) = .ok a) :
    ∃ a, trPicks n Φ Γ c F alg x d k v r is body = .ok a := by
  induction is generalizing n Γ with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨ks,hk,bound⟩ := ready
      obtain ⟨a,ha⟩ := resume
      change closedElems (Φ := Φ) (Γ := Γ) "maps" k d = .ok ks at hk
      change body (Γ.extend (c.name x) (.map k v)) (c.bind x) = .ok a at ha
      obtain ⟨m,hm⟩ := updates (c := c) ks 0 (Tm.mapEmpty k v)
        (fun i _ hi => bound i (by omega))
      rw [trPicks.eq_def]
      simp only [hk,ha,Bind.bind,Except.bind]
      erw [hm]
      exact ⟨_,rfl⟩
  | cons i is ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨⟨t,ht⟩,more⟩ := vals
      obtain ⟨a,ha⟩ := ih (n := n) (Γ := Γ.extend (pick c i) v)
        (by simpa using enough) more ready resume
      rw [trPicks.eq_def]
      simp only [pick] at ha
      simp only [Nat.add_sub_cancel] at ht
      simp only [ht,ha,Bind.bind,Except.bind]
      exact ⟨_,rfl⟩

/-- Only successful closed enumeration needs the additional fuel
bound and repeated translations of the value set. -/
def Terms (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (n : Nat) (keys vals : SExpr) (σ : Ty) : Prop :=
  ∃ k v, ∃ (dom : Tm Φ Γ (.set k)) (ran : Tm Φ Γ (.set v)),
    σ = .map k v ∧ tr (n-1) Φ Γ c keys = .ok ⟨.set k,dom⟩ ∧
    tr (n-1) Φ Γ c vals = .ok ⟨.set v,ran⟩ ∧
    ∀ ks, closedElems (Φ := Φ) (Γ := Γ) "maps" k dom.e = .ok ks →
      ks.length < n-1 ∧ Values Φ Γ c (n-1) v vals (List.range ks.length)

theorem mapsChild {keys vals σ}
    (fresh : ∀ i, pick c i ∉ c.live)
    (terms : Terms Φ Γ c (n+1) keys vals σ) :
    MapsChild Φ Γ c (n+1) alg x keys vals σ := by
  obtain ⟨k,v,dom,ran,rfl,hk,hv,closed⟩ := terms
  simp only [Nat.add_sub_cancel] at hk hv closed
  intro body resume
  rw [trOneOfMaps.eq_def]
  simp only [hk,hv,Bind.bind,Except.bind,setElem,pure,Except.pure]
  cases read : closedElems (Φ := Φ) (Γ := Γ) "maps" k dom.e with
  | error msg =>
    obtain ⟨a,ha⟩ := resume Γ (fun _ _ => rfl)
    simp only [STm.at,Tm.at?,↓reduceDIte,Tm.cast,ha,pure,Except.pure]
    exact ⟨_,rfl⟩
  | ok ks =>
    obtain ⟨room,more⟩ := closed ks read
    refine loop (is := List.range ks.length) (by simpa using room) more ?_
      (resume _ (preserved fresh))
    obtain ⟨ts,hit,len⟩ := closedKeys read (extend c v Γ (List.range ks.length))
    exact ⟨ts,hit,fun i hi => present (.inr (List.mem_range.mpr (by omega)))⟩

end Picks
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
