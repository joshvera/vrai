import Pipeline.Surface.Tr.Whole.Records.BodyStmtNames
import Pipeline.Surface.Tr.Whole.Records.BodyExprProjection

/-! F0019, #440. A guard tests the original scrutinee. Its lets instead
run in order, with every earlier field already in scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)

namespace Guard

variable {Φ : FnTyEnv} {b u z : St} {c : Cx} {Γ : TyEnv}
  {x : Var} {ξ τ : Ty} {v : Open Φ τ} {r a : PRes Φ}

def Reads (x : Var) (ξ : Ty) (v : Open Φ τ) : Prop :=
  ∀ {Γ : TyEnv}, Γ x = some ξ → ∃ t, v Γ = .ok t

theorem variableRead : Reads x ξ (Φ := Φ) (τ := ξ) (fun _ => varAt x ξ) := by
  intro Γ get
  unfold varAt Tm.var
  dsimp only
  split <;> rename_i eq <;> rw [get] at eq <;> cases eq
  simp [Bind.bind,Except.bind,STm.at,Tm.at?,pure,Except.pure]

theorem Reads.field {ts : List Ty} {i : Nat} {w : Open Φ (Front.tupTy ts)}
    (h : Reads x ξ w) (item : ts[i]? = some τ) : Reads x ξ (fieldO ts i w τ) := by
  intro Γ get
  obtain ⟨val,read⟩ := h get
  obtain ⟨f,proj⟩ := BodyExpr.fieldAt item val
  simp [fieldO,read,proj,Bind.bind,Except.bind,STm.at,Tm.at?,pure,Except.pure]

/-- The input remains readable under names and payloads introduced later. -/
def Protected (c : Cx) (x : Var) : Prop :=
  (∀ y, x ≠ c.name y) ∧ ∀ i, c.tempDepth ≤ i → x ≠ slot c "p" i

theorem protectedTemp {role} (h : role = "l" ∨ role = "p") :
    Protected c.deeper (c.temp role) := by
  refine ⟨fun y => Cx.temp_ne_name _ _ _ y,?_⟩
  intro i le eq
  have same := slotRoles (c := c) (i := c.tempDepth) h (.inr (.inl rfl)) eq
  subst role
  have := slotDepth (c := c) (other := c) (i := c.tempDepth) (j := i) (role := "p") eq
  change c.tempDepth + 1 ≤ i at le
  omega

abbrev Ambient := Option (List (List (String × Check.Ty × Check.Opaque)))

/-- A sibling is checked over a private stack. The pattern itself
writes only to its innermost scope. Keep that scope and supply the
caller's outer scopes when interpreting the proof of its writes. -/
def under (outer : Ambient) (s : St) : St :=
  { s with body := { s.body with scopes := match outer with
    | none => s.body.scopes
    | some tail => s.body.scopes.head?.getD [] :: tail } }

theorem underPush (outer : Ambient) (s : St) (w : BodyBindings.Write) :
    under outer (BodyBindings.push s w) = BodyBindings.push (under outer s) w := by
  cases outer with
  | none => rfl
  | some tail =>
    simp only [under,BodyBindings.push]
    cases s.body.scopes <;> rfl

structure Effect (b z : St) (c : Cx) (r : PRes Φ) : Prop where
  state : r.cx.st = c.st
  unit : r.cx.unit = c.unit
  keep : ∀ y, Protected c y → Protected r.cx y ∧ ∀ Δ, letEnv r.lets Δ y = Δ y
  postAt : ∀ outer {Δ}, Frame (under outer b) Δ c → Separate c → Spare c →
    Frame (under outer z) (letEnv r.lets Δ) r.cx ∧ Separate r.cx ∧ Spare r.cx

theorem Effect.post (eff : Effect b z c r) {Δ} :
    Frame b Δ c → Separate c → Spare c →
    Frame z (letEnv r.lets Δ) r.cx ∧ Separate r.cx ∧ Spare r.cx :=
  eff.postAt none

structure Valid (x : Var) (ξ : Ty) (b z : St) (c : Cx) (r : PRes Φ) : Prop extends Effect b z c r where
  trivial : r.isTrue = true → r.cond = trueO
  test : Reads x ξ r.cond
  ready : ∀ {Δ : TyEnv}, Δ x = some ξ → Ready r.lets Δ

theorem unchanged {test : Open Φ .bool} {yes : Bool} (ok : Reads x ξ test)
    (triv : yes = true → test = trueO) :
    Valid x ξ b b c ⟨test,yes,[],c⟩ :=
  ⟨⟨rfl,rfl,fun _ h => ⟨h,fun _ => rfl⟩,fun _ {_} frame sep spare => ⟨frame,sep,spare⟩⟩,
    triv,ok,fun _ => True.intro⟩

theorem empty : Valid x ξ b b c (Φ := Φ) ⟨trueO,true,[],c⟩ :=
  unchanged (fun _ => ⟨_,rfl⟩) (fun _ => rfl)

theorem named {t y} (layout : Front.lay c.st Front.layDepth t = some τ) (read : Reads x ξ v) :
    Valid x ξ b (BodyBindings.push b ⟨.source y,t,.none⟩) c
      ⟨trueO,true,[⟨c.name y,τ,v⟩],c.bind y⟩ := by
  refine ⟨⟨rfl,rfl,?_,?_⟩,fun _ => rfl,fun _ => ⟨_,rfl⟩,fun get => ⟨read get,True.intro⟩⟩
  · intro w safe
    exact ⟨safe,fun Δ => by simp [letEnv,TyEnv.extend,safe.1 y]⟩
  · intro outer Δ frame sep spare
    rw [underPush]
    exact ⟨frame.installName sep (fun _ _ => rfl) rfl layout,sep.bind _,spare.bind _⟩

theorem letsAppend (ls rs : List (PLet Φ)) (Δ : TyEnv) :
    letEnv (ls ++ rs) Δ = letEnv rs (letEnv ls Δ) := by
  induction ls generalizing Δ <;> simp [letEnv, *]

theorem readyAppend {ls rs : List (PLet Φ)} (h : Ready ls Γ) (k : Ready rs (letEnv ls Γ)) :
    Ready (ls ++ rs) Γ := by
  induction ls generalizing Γ with
  | nil => exact k
  | cons l ls ih => exact ⟨h.1,ih h.2 k⟩

theorem together {f g : Open Φ .bool} {a b : Bool} (left : Reads x ξ f) (right : Reads x ξ g) :
    Reads x ξ (andAlso f a g b).1 := by
  intro Δ get
  obtain ⟨t,h⟩ := left get
  obtain ⟨v,k⟩ := right get
  cases a <;> cases b <;> simp [andAlso,h,k,Bind.bind,Except.bind,pure,Except.pure]

def join (a r : PRes Φ) : PRes Φ :=
  let (cond,isTrue) := andAlso a.cond a.isTrue r.cond r.isTrue
  ⟨cond,isTrue,a.lets ++ r.lets,r.cx⟩

theorem Valid.joined (first : Valid x ξ b u c a) (next : Valid x ξ u z a.cx r)
    (safe : Protected c x) : Valid x ξ b z c (join a r) := by
  refine ⟨⟨next.state.trans first.state,next.unit.trans first.unit,?_,?_⟩,?_,together first.test next.test,?_⟩
  · intro y h
    obtain ⟨h₁,keep₁⟩ := first.keep y h
    obtain ⟨h₂,keep₂⟩ := next.keep y h₁
    exact ⟨h₂,fun Δ => by simp [join,letsAppend,keep₁,keep₂]⟩
  · intro outer Δ frame sep spare
    obtain ⟨post,sep',spare'⟩ := first.postAt outer frame sep spare
    simpa only [join,letsAppend] using next.postAt outer post sep' spare'
  · simp only [join,andAlso]
    split
    · exact next.trivial
    · rename_i no
      split <;> simp [no]
  · intro Δ get
    exact readyAppend (first.ready get) (next.ready (((first.keep x safe).2 Δ).trans get))

variable {pts : List Ty} {i k : Nat}

def ArmOK (arm : (y : Var) × ((p : Ty) → (Δ : TyEnv) → E (Tm Φ (Δ.extend y p) τ)))
    (t : Ty) (Δ : TyEnv) := ∃ a, arm.2 t Δ = .ok a

theorem chainOk {tmp : Var}
    (branch : Nat → (y : Var) × ((p : Ty) → (Δ : TyEnv) → E (Tm Φ (Δ.extend y p) τ)))
    (nonempty : pts ≠ []) (term : Tm Φ Γ (Front.sumTy pts))
    (arms : ∀ j t, pts[j]? = some t → ∀ Δ, ArmOK (branch (k+j)) t Δ) :
    ∃ a, Tr.chain tmp branch pts k Γ term = .ok a := by
  induction pts generalizing k Γ with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨a,arm⟩ := arms 0 p rfl Γ
    change (branch k).2 p Γ = .ok a at arm
    cases ps with
    | nil =>
      rw [Tr.chain]
      simp only [arm,Bind.bind,Except.bind,pure,Except.pure]
      exact ⟨_,rfl⟩
    | cons q qs =>
      let t := Front.sumTy (q :: qs)
      obtain ⟨y,read⟩ := variableRead (Φ := Φ) (Γ := Γ.extend tmp t) (x := tmp) (ξ := t)
        (by simp [TyEnv.extend])
      obtain ⟨rest,tail⟩ := ih (k := k+1) (by simp) y (fun j u hit => by
        rw [show k+1+j = k+(j+1) by omega]; exact arms (j+1) u hit)
      rw [Tr.chain]
      dsimp only
      dsimp only [t] at read
      rw [read]
      simp only [arm,Bind.bind,Except.bind,pure,Except.pure] at tail ⊢
      rw [tail]
      exact ⟨_,rfl⟩

variable {tmp pv : Var} {w : Open Φ (Front.sumTy pts)}

theorem Reads.tag (read : Reads x ξ w) (ne : pts ≠ []) :
    Reads x ξ (isCtor tmp pts i w) := by
  intro Δ get
  obtain ⟨val,h⟩ := read get
  simp only [isCtor,h,Bind.bind,Except.bind]
  exact chainOk _ ne val (fun _ _ _ _ => ⟨_,rfl⟩)

theorem Reads.payload (read : Reads x ξ w) (hit : pts[i]? = some τ) :
    Reads x ξ (payloadAt tmp pv pts i w τ) := by
  intro Δ get
  obtain ⟨val,h⟩ := read get
  simp only [payloadAt,h,Bind.bind,Except.bind]
  apply chainOk _ (by rintro rfl; simp at hit) val
  intro j t atIndex Λ
  by_cases eq : j = i
  · subst j
    simp only [Nat.zero_add, ↓reduceIte]
    rw [hit] at atIndex
    cases atIndex
    exact variableRead (Φ := Φ) (Γ := Λ.extend pv τ) (x := pv) (ξ := τ)
      (by simp [TyEnv.extend])
  · simp only [Nat.zero_add,eq,↓reduceIte]
    exact ⟨_,rfl⟩

def wrap (c : Cx) (pts : List Ty) (i : Nat) (w : Open Φ (Front.sumTy pts))
    (P : Ty) (r : PRes Φ) : PRes Φ :=
  let pv := c.temp "p"
  let bindP : PLet Φ := ⟨pv,P,payloadAt (generated "m") pv pts i w P⟩
  let inner : Open Φ .bool := if r.isTrue then r.cond else fun Δ => do
    return Tm.letIn pv (← bindP.v Δ) (← r.cond (Δ.extend pv P))
  let (cond,isTrue) := if pts.length = 1 then (inner,r.isTrue)
    else andAlso (isCtor (generated "m") pts i w) false inner r.isTrue
  ⟨cond,isTrue,if r.lets.isEmpty then [] else bindP :: r.lets,r.cx⟩

theorem Valid.wrapped (sub : Valid (c.temp "p") τ b z c.deeper r)
    (read : Reads x ξ w) (hit : pts[i]? = some τ) :
    Valid x ξ b z c (wrap c pts i w τ r) := by
  have bind : Reads x ξ (payloadAt (generated "m") (c.temp "p") pts i w τ) := read.payload (tmp := generated "m") (pv := c.temp "p") hit
  have inner : Reads x ξ (if r.isTrue then r.cond else fun Δ => do
      return Tm.letIn (c.temp "p") (← payloadAt (generated "m") (c.temp "p") pts i w τ Δ)
        (← r.cond (Δ.extend (c.temp "p") τ))) := by
    intro Δ get
    split
    · rename_i yes
      rw [sub.trivial yes]
      exact ⟨_,rfl⟩
    obtain ⟨val,h⟩ := bind get
    obtain ⟨t,k⟩ := sub.test (Γ := Δ.extend (c.temp "p") τ) (by simp [TyEnv.extend])
    simp [h,k,Bind.bind,Except.bind,pure,Except.pure]
  refine ⟨⟨sub.state,sub.unit,?_,?_⟩,?_,?_,?_⟩
  · intro y hy
    obtain ⟨safe,keep⟩ := sub.keep y ⟨hy.1,fun j le => hy.2 j
      (Nat.le_trans (Nat.le_succ _) le)⟩
    have ne : y ≠ c.temp "p" := hy.2 _ (Nat.le_refl _)
    refine ⟨safe,?_⟩
    intro Δ
    simp only [wrap]
    split
    · rfl
    · rw [letEnv,keep]; simp [TyEnv.extend,ne]
  · intro outer Δ frame sep space
    simp only [wrap]
    split
    · rename_i nil
      have post := sub.postAt outer (Δ := Δ) ⟨frame.unit,frame.owner,frame.active,
        frame.recording,frame.scope.receiver,frame.scope.visible⟩ sep space.deeper
      rw [List.isEmpty_iff.mp nil] at post
      exact post
    · exact sub.postAt outer (frame.temp space (.inr rfl)) sep space.deeper
  · simp only [wrap,andAlso,Bool.false_eq_true,↓reduceIte]
    split
    · intro yes; change r.isTrue = true at yes; simp [yes,sub.trivial yes]
    · split <;> simp
  · simp only [wrap]
    split
    · exact inner
    · exact together (read.tag (by rintro rfl; simp at hit)) inner
  · intro Δ get
    simp only [wrap]
    split
    · exact True.intro
    · exact ⟨bind get,sub.ready (by simp [TyEnv.extend])⟩

end Guard

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
