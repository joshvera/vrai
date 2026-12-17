import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinders
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardTerms

/-! F0019, #440. Outer set binders can enumerate or use a symbolic
union. The last binder builds a comprehension, with the same pattern
lets around its filter and projection. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {kt vt τ : Ty} {st before after : St} {rs : BodyLimits.RequestRoots st}


variable {value : SExpr} {filter : Option SExpr} {want : Option Check.Ty}
  {bs : List SBinder} {raw : V} {pos : Span} {p : _root_.Surface.Pattern}
  {dom : _root_.Surface.Domain}

def elementWant (want : Option Check.Ty) : Option Check.Ty :=
  match want with | some (.set t) => some t | _ => none

def FilterRun (d : Nat) (b m : St) : Option SExpr → Prop
  | none => m = b
  | some f => ∃ a, (Check.exprAt d f (some .bool)).run b = .ok (a,m)

/-- Extract both calls from one scoped run, including the expected
element type and the post-filter state of the projection. -/
theorem setRun
    (run : (Check.exprBodyAt (d+1) (.mk (.setOf value bs filter) sp) want).run before =
      .ok (raw,after)) :
    ∃ s r m u v z, Check.enter.run before = .ok ((),s) ∧
      (Check.bindersAt d bs false).run s = .ok (r,m) ∧ FilterRun d m u filter ∧
      (Check.exprAt d value (elementWant want)).run u = .ok (v,z) ∧
      raw.ty = .set v.ty ∧ Check.leave.run z = .ok ((),after) := by
  let project : Check.M V := do
    let v ← Check.exprAt d value (elementWant want)
    return { ty := .set v.ty }
  have eq : Check.exprBodyAt (d+1) (.mk (.setOf value bs filter) sp) want =
      Check.scope (do
        let _ ← Check.bindersAt d bs false
        match filter with
        | none => project
        | some f => Check.exprAt d f (some .bool) >>= fun _ => project) := by
    rw [Check.exprBodyAt.eq_def]
    cases filter <;> simp only [project,elementWant] <;> rfl
  rw [eq] at run
  obtain ⟨s,z,enter,inside,leave⟩ := BodyHistory.scopeRun run
  obtain ⟨r,m,binders,tail⟩ := BodyHistory.bindRun inside
  cases filter with
  | none =>
    change project.run m = .ok (raw,z) at tail
    unfold project at tail
    obtain ⟨v,u,checked,ret⟩ := BodyHistory.bindRun tail
    cases ret
    exact ⟨s,r,m,m,v,_,enter,binders,rfl,checked,rfl,leave⟩
  | some f =>
    change (Check.exprAt d f (some .bool) >>= fun _ => project).run m = .ok (raw,z) at tail
    obtain ⟨a,b,guard,more⟩ := BodyHistory.bindRun tail
    unfold project at more
    obtain ⟨v,u,checked,ret⟩ := BodyHistory.bindRun more
    cases ret
    exact ⟨s,r,m,b,v,_,enter,binders,⟨a,guard⟩,checked,rfl,leave⟩

theorem setLayout {t : Check.Ty}
    (layout : Front.lay st Front.layDepth (.set t) = some τ) :
    ∃ σ, τ = .set σ ∧ Front.lay st Front.layDepth t = some σ := by
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay] at layout
  cases read : Front.lay st (Front.layDepth-1) t with
  | none => rw [read] at layout; contradiction
  | some σ =>
    rw [read] at layout
    cases layout
    exact ⟨σ,rfl,BodyExpr.layoutMore (Nat.sub_le ..) read⟩

def Projection (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (value : SExpr) (filter : Option SExpr) : Prop :=
  (∀ f, filter = some f → ∃ u, trAt n Φ Γ c .bool f = .ok u) ∧
  ∃ a, trAt n Φ Γ c τ value = .ok a

theorem finalBinder {t : Check.Ty} {σ : Ty}
    (domain : DomainChild k Φ Γ cx p.sp dom t σ)
    (binding : Binding (k+1) Φ Γ cx p t σ after)
    (child : ∀ Δ next, BodyStmt.Frame after Δ next →
      next.st = cx.st → next.key = cx.key → next.recs = cx.recs →
      Projection (k+1) Φ Δ next τ value filter) :
    ∃ u, trUnion (k+2) Φ Γ cx τ [.mk p dom pos] value filter = .ok u := by
  obtain ⟨_,_,read⟩ := domain.term
  obtain ⟨x,ls,next,bind,ready,frame,same,key,recs⟩ := binding
  obtain ⟨guard,project⟩ := child _ _ frame same key recs
  obtain ⟨_,body⟩ := BodyStmt.wrapValue (body := fun Δ => trAt (k+1) Φ Δ next τ value)
    ready project
  rw [trUnion.eq_def]
  simp only [read,Bind.bind,Except.bind,pure,Except.pure,setElem,bind]
  cases filter with
  | none =>
    obtain ⟨_,test⟩ := BodyStmt.wrapValue
      (body := fun _ => .ok (Tm.boolLit true)) ready ⟨_,rfl⟩
    simp only [test,body,STm.at,Tm.at?,↓reduceDIte,Tm.cast,pure,Except.pure]
    exact ⟨_,rfl⟩
  | some f =>
    obtain ⟨_,test⟩ := BodyStmt.wrapValue
      (body := fun Δ => trAt (k+1) Φ Δ next .bool f) ready (guard f rfl)
    simp only [test,body,STm.at,Tm.at?,↓reduceDIte,Tm.cast,pure,Except.pure]
    exact ⟨_,rfl⟩

/-- At a single binder the last child is reached by one checked write.
The selected occurrence fixes the projected type, including when it
comes from the expected set type. -/
theorem singleSet {v : V} {z : St}
    (here : BodyExpr.ExprReached rs (d+2) before
      (.mk (.setOf value [.mk p dom pos] filter) sp) want raw after v z (k+3) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.tyAt sp = .ok τ)
    (active : cx.active = [cx.key])
    (recursive : ∀ x a r, (x,a,r) ∈ cx.recs → Φ x = some (a,r))
    (binder : ∀ s r m, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) [.mk p dom pos] false).run s = .ok (r,m) →
      ∃ t σ, DomainChild k Φ Γ cx p.sp dom t σ ∧ Binding (k+1) Φ Γ cx p t σ m)
    (children : ∀ s r m u a b σ Δ next,
      Check.enter.run before = .ok ((),s) →
      LocalBinders rs d s [.mk p dom pos] (k+1) Δ cx m r [] k Φ Δ next →
      FilterRun (d+1) m u filter →
      (Check.exprAt (d+1) value (elementWant want)).run u = .ok (a,b) →
      Front.lay st Front.layDepth a.ty = some σ → Check.leave.run b = .ok ((),after) →
      Projection (k+1) Φ Δ next σ value filter) :
    BodyExpr.Ready (k+3) Φ Γ cx (.mk (.setOf value [.mk p dom pos] filter) sp) τ := by
  obtain ⟨s,r,m,u,a,b,enter,run,test,project,result,leave⟩ := setRun here.body
  have layout := here.toTrace.intrinsicLayout.trans here.layout
  rw [result] at layout
  obtain ⟨σ,rfl,element⟩ := setLayout layout
  have frame : BodyStmt.Frame before Γ cx := ⟨here.unit,here.owner,active,here.recording,here.scope⟩
  have initial := LocalBinders.enter (whole := [.mk p dom pos]) (budget := k+1) (d := d)
    here.selected here.scan frame here.finalState recursive (by simp) enter
  obtain ⟨t,ξ,domain,binding⟩ := binder s r m enter run
  rw [bindersRun] at run
  obtain ⟨v,term⟩ := finalBinder (τ := σ) (pos := pos) (value := value) (filter := filter)
    domain binding (fun Δ next ready same key recs =>
      children s r m u a b σ Δ next enter (initial.advance run ready same key recs)
        test project element leave)
  apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨v,?_⟩
  rw [tr,plain]
  simp only [read,Bind.bind,Except.bind,term] <;> rfl

/-- Cost of tyDom on a closed expression element type. Each powerset
visits typeDom before returning to tyDom on its element. -/
def closedCost : Check.Ty → Nat
  | .set t => closedCost t + 2
  | _ => 1

private theorem closedDispatch {t : Check.Ty} (closed : cx.closedValues t = true) :
    typeDom (k+1) Φ Γ cx t = tyDom k Φ Γ cx t := by
  cases t <;> rw [Cx.closedValues] at closed <;> try contradiction
  case def_ id =>
    cases hit : cx.st.types[id]? <;> rw [hit] at closed <;> try contradiction
    rename_i item
    obtain ⟨name,kind⟩ := item
    cases kind <;> try contradiction
    rw [typeDom.eq_def]
    simp only [hit] <;> rfl
  all_goals rw [typeDom.eq_def] <;> rfl

private theorem powersetDomain {t : Check.Ty} {σ : Ty} {v : Tm Φ Γ (.set σ)}
    (child : typeDom k Φ Γ cx t = .ok ⟨.set σ,v⟩) :
    ∃ τ u, tyDom (k+1) Φ Γ cx (.set t) = .ok ⟨.set τ,u⟩ := by
  rw [tyDom.eq_def]
  simp only [child,Bind.bind,Except.bind,setElem,STm.at,Tm.at?,↓reduceDIte,Tm.cast,pure,Except.pure]
  split
  · split <;> exact ⟨_,_,rfl⟩
  · exact ⟨_,_,rfl⟩

private theorem powersetExhausted {t : Check.Ty}
    (child : typeDom k Φ Γ cx t = .error exhausted) :
    tyDom (k+1) Φ Γ cx (.set t) = .error exhausted := by
  rw [tyDom.eq_def]
  simp only [child,Bind.bind,Except.bind] <;> rfl

/-- Exact threshold for the second visit on a closed expression
domain. The symbolic powerset fallback still pays for its element. -/
theorem closedDomain {t : Check.Ty} (closed : cx.closedValues t = true) :
    if closedCost t ≤ k then ∃ σ u, tyDom k Φ Γ cx t = .ok ⟨.set σ,u⟩
    else tyDom k Φ Γ cx t = .error exhausted := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    cases k with
    | zero =>
      have cost : 0 < closedCost t := by cases t <;> simp [closedCost]
      rw [ite_eq_right (show ¬ closedCost t ≤ 0 by omega),tyDom.eq_def] <;> rfl
    | succ k =>
      cases t <;> rw [Cx.closedValues] at closed <;> try contradiction
      case bool =>
        rw [ite_eq_left (show closedCost .bool ≤ k+1 by simp [closedCost]),tyDom.eq_def]
        exact ⟨_,_,rfl⟩
      case def_ id =>
        cases hit : cx.st.types[id]? <;> rw [hit] at closed <;> try contradiction
        rename_i item
        obtain ⟨name,kind⟩ := item
        cases kind <;> try contradiction
        rw [ite_eq_left (show closedCost (.def_ id) ≤ k+1 by simp [closedCost]),tyDom.eq_def]
        simp only [hit]
        exact ⟨_,_,rfl⟩
      case set t =>
        rw [closedCost]
        cases k with
        | zero =>
          rw [ite_eq_right (show ¬ closedCost t + 2 ≤ 1 by omega)]
          apply powersetExhausted
          rw [typeDom.eq_def] <;> rfl
        | succ k =>
          have prev := ih k (by omega) (t := t) closed
          by_cases enough : closedCost t ≤ k
          · rw [ite_eq_left enough] at prev
            rw [ite_eq_left (show closedCost t + 2 ≤ k+2 by omega)]
            obtain ⟨σ,v,term⟩ := prev
            exact powersetDomain ((closedDispatch closed).trans term)
          · rw [ite_eq_right enough] at prev
            rw [ite_eq_right (show ¬ closedCost t + 2 ≤ k+2 by omega)]
            exact powersetExhausted ((closedDispatch closed).trans prev)

theorem closedBudget {t : Check.Ty} (closed : cx.closedValues t = true) :
    tyDom k Φ Γ cx t ≠ .error exhausted ↔ closedCost t ≤ k := by
  have spec := closedDomain (k := k) (Φ := Φ) (Γ := Γ) closed
  split at spec
  · rename_i enough
    obtain ⟨σ,v,hit⟩ := spec
    rw [hit]
    exact ⟨fun _ => enough,fun _ => nofun⟩
  · rename_i low
    exact ⟨fun ne => False.elim (ne spec),fun enough => False.elim (low enough)⟩

/-- The outer type probe runs in the original environment. Only
quotation changes its target environment for an expression domain. -/
def outerElems (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (t : Check.Ty)
    (σ : Ty) (Δ : TyEnv) : E (List (Tm Φ Δ σ)) := do
  closedElems "a comprehension's outer binder" σ (← tyDom n Φ Γ c t).tm.e

/-- Failure to quote a value permits a symbolic union. Fuel exhaustion
can only have come from the preceding tyDom visit. -/
theorem outerProbe {t : Check.Ty} (σ : Ty) (Δ : TyEnv)
    (paid : tyDom k Φ Γ cx t ≠ .error exhausted) :
    outerElems k Φ Γ cx t σ Δ ≠ .error exhausted := by
  have refuse {msg : String} (h : (Except.error msg : E (List (Tm Φ Δ σ))) = .error exhausted)
      (ne : msg ≠ exhausted) : False := ne (Except.error.inj h)
  intro bad
  unfold outerElems at bad
  cases result : tyDom k Φ Γ cx t with
  | error msg =>
    rw [result] at bad
    cases bad
    exact paid result
  | ok u =>
    simp only [result,Bind.bind,Except.bind] at bad
    unfold closedElems at bad
    split at bad
    · split at bad
      · contradiction
      · exact refuse bad (by decide)
    · exact refuse bad (by decide)

/-- Only successful enumeration of an expression domain allocates
mapDomain. All other successful paths start the inner union in Γ. -/
def unionEnv (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (t : Check.Ty)
    (σ : Ty) (typed : Bool) : TyEnv :=
  if typed then Γ
  else if c.closedValues t then
    let Δ := Γ.extend (c.temp "mapDomain") (.set σ)
    match outerElems n Φ Γ c t σ Δ with
    | .ok _ => Δ
    | .error _ => Γ
  else Γ

/-- The final binder skips the enumeration probe entirely. -/
def unionBase (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (t : Check.Ty) (σ : Ty)
    (typed : Bool) : List SBinder → TyEnv
  | [] => Γ
  | _ :: _ => unionEnv n Φ Γ c t σ typed

/-- Reusing a dead temporary is harmless. Only the branch that actually
installs mapDomain needs a freshness proof. -/
theorem unionPreserves {t : Check.Ty} {σ : Ty} {typed : Bool}
    (fresh : bs ≠ [] → typed = false → cx.closedValues t = true →
      (∃ xs, outerElems k Φ Γ cx t σ (Γ.extend (cx.temp "mapDomain") (.set σ)) = .ok xs) →
      cx.temp "mapDomain" ∉ cx.live) :
    BodyStmt.Preserves cx Γ (unionBase k Φ Γ cx t σ typed bs) := by
  intro x live
  cases bs with
  | nil => rfl
  | cons b rest =>
    cases typed with
    | true => rfl
    | false =>
      cases closed : cx.closedValues t with
      | false => simp [unionBase,unionEnv,closed]
      | true =>
        cases hit : outerElems k Φ Γ cx t σ (Γ.extend (cx.temp "mapDomain") (.set σ)) with
        | error msg => simp [unionBase,unionEnv,closed,hit]
        | ok xs =>
          have avoid := fresh (by simp) rfl closed ⟨xs,hit⟩
          have ne : x ≠ cx.temp "mapDomain" := fun eq => avoid (eq ▸ live)
          simp only [unionBase,unionEnv,closed,hit,Bool.false_eq_true,↓reduceIte]
          simp [TyEnv.extend,ne]

/-- Move the frame to the chosen environment before writing the new
name. The binder may shadow a local while the receiver remains live. -/
theorem unionNameBinding {x : _root_.Surface.Ident} {path : Span}
    {t : Check.Ty} {σ : Ty} {typed : Bool}
    (frame : BodyStmt.Frame before Γ cx) (sep : BodyStmt.Separate cx)
    (keep : BodyStmt.Preserves cx Γ (unionBase k Φ Γ cx t σ typed bs))
    (write : (Check.bind x.text t).run before = .ok ((),after))
    (layout : Front.lay cx.st Front.layDepth t = some σ) :
    SeparatedBinding k Φ (unionBase k Φ Γ cx t σ typed bs) cx
      (.mk (.path ⟨[x],path⟩) sp) t σ after :=
  separatedNameBinding sep (nameBinding (frame.preserve keep) sep write layout)

/-- One checked nonfinal binder. Use the suffix once in the environment
chosen by the probe, including the binder's own writes and lets. -/
theorem outerBinder {b : SBinder} {t : Check.Ty} {σ : Ty} {typed : Bool}
    {u : Tm Φ Γ (.set σ)} {x : Var} {ls : List (PLet Φ)} {next : Cx}
    (read : binderDom (k+1) Φ Γ cx p.sp dom = .ok (⟨.set σ,u⟩,t,typed))
    (bind : bindPat (Φ := Φ) (k+1) cx p t σ = .ok (x,ls,next))
    (paid : if typed then tyDom (k+1) Φ Γ cx t ≠ .error exhausted
            else cx.closedValues t = true → closedCost t ≤ k+1)
    (child : let Δ := (unionEnv (k+1) Φ Γ cx t σ typed).extend x σ
             BodyStmt.Ready ls Δ ∧
               ∃ v, trUnion (k+1) Φ (BodyStmt.letEnv ls Δ) next τ (b :: bs) value filter = .ok v) :
    ∃ v, trUnion (k+2) Φ Γ cx τ (.mk p dom pos :: b :: bs) value filter = .ok v := by
  have suffix (Ω : TyEnv) (chosen : unionEnv (k+1) Φ Γ cx t σ typed = Ω) :
      ∃ a, wrapLets ls (Ω.extend x σ)
        (fun Δ => trUnion (k+1) Φ Δ next τ (b :: bs) value filter) = .ok a := by
    subst Ω
    exact BodyStmt.wrapValue
      (body := fun Δ => trUnion (k+1) Φ Δ next τ (b :: bs) value filter) child.1 child.2
  rw [trUnion.eq_def]
  simp only [read,Bind.bind,Except.bind,pure,Except.pure,setElem,STm.at,Tm.at?,↓reduceDIte,
    Tm.cast,bind]
  cases typed with
  | true =>
    obtain ⟨_,inner⟩ := suffix Γ rfl
    have safe := outerProbe σ Γ (show tyDom (k+1) Φ Γ cx t ≠ .error exhausted from paid)
    cases result : outerElems (k+1) Φ Γ cx t σ Γ with
    | ok elems =>
      simp only [outerElems,Bind.bind,Except.bind] at result
      simp [tryTranslation,result,inner]
    | error msg =>
      have ne : msg ≠ exhausted := fun eq => safe (result.trans (congrArg Except.error eq))
      simp only [outerElems,Bind.bind,Except.bind] at result
      simp [tryTranslation,result,ne,inner]
  | false =>
    cases closed : cx.closedValues t with
    | false =>
      obtain ⟨_,inner⟩ := suffix Γ (by simp [unionEnv,closed])
      simp [inner]
    | true =>
      let Δ := Γ.extend (cx.temp "mapDomain") (.set σ)
      have enough : closedCost t ≤ k+1 := paid closed
      have safe := outerProbe σ Δ ((closedBudget (Φ := Φ) (Γ := Γ) closed).2 enough)
      cases result : outerElems (k+1) Φ Γ cx t σ Δ with
      | ok elems =>
        obtain ⟨_,slot⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Δ)
          (x := cx.temp "mapDomain") (ξ := .set σ) (by simp [Δ,TyEnv.extend])
        dsimp [Δ] at result
        obtain ⟨_,inner⟩ := suffix (Γ.extend (cx.temp "mapDomain") (.set σ))
          (by simp [unionEnv,closed,result])
        simp only [outerElems,Bind.bind,Except.bind] at result
        dsimp [Δ] at slot
        simp [tryTranslation,result,inner,slot]
      | error msg =>
        have ne : msg ≠ exhausted := fun eq => safe (result.trans (congrArg Except.error eq))
        dsimp [Δ] at result
        obtain ⟨_,inner⟩ := suffix Γ (by simp [unionEnv,closed,result])
        simp only [outerElems,Bind.bind,Except.bind] at result
        simp [tryTranslation,result,ne,inner]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
