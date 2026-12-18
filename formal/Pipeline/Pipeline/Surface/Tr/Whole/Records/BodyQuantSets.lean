import Pipeline.Surface.Tr.Fuel
import Pipeline.Surface.Tr.Whole.Records.BodyQuantCalls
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

def Projection (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (value : SExpr) (filter : Option SExpr) : Prop :=
  (∀ f, filter = some f → ∃ u, trAt n Φ Γ c .bool f = .ok u) ∧
  ∃ a, trAt n Φ Γ c τ value = .ok a

theorem finalBinder {t : Check.Ty} {σ : Ty} {typed : Bool}
    {u : Tm Φ Γ (.set σ)} {x : Var} {ls : List (PLet Φ)} {next : Cx}
    (read : binderDom (k+1) Φ Γ cx p.sp dom = .ok (⟨.set σ,u⟩,t,typed))
    (bind : bindPat (Φ := Φ) (k+1) cx p t σ = .ok (x,ls,next))
    (ready : BodyStmt.Ready ls (Γ.extend x σ))
    (child : Projection (k+1) Φ (BodyStmt.letEnv ls (Γ.extend x σ)) next τ value filter) :
    ∃ v, trUnion (k+2) Φ Γ cx τ [.mk p dom pos] value filter = .ok v := by
  obtain ⟨guard,project⟩ := child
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

theorem powersetDomain {t : Check.Ty} {σ : Ty} {v : Tm Φ Γ (.set σ)}
    (child : typeDom k Φ Γ cx t = .ok ⟨.set σ,v⟩) :
    ∃ u, tyDom (k+1) Φ Γ cx (.set t) = .ok ⟨.set (.set σ),u⟩ := by
  rw [tyDom.eq_def]
  simp only [child,Bind.bind,Except.bind,setElem,STm.at,Tm.at?,↓reduceDIte,Tm.cast,pure,Except.pure]
  split
  · split <;> exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- A map domain uses the value type twice. Only the second
translation sees the generated key set in the environment. -/
theorem mapTypeDomain {t u : Check.Ty}
    (keys : ∃ a, typeDom k Φ Γ cx t = .ok ⟨.set kt,a⟩)
    (values : ∃ b, typeDom k Φ Γ cx u = .ok ⟨.set vt,b⟩)
    (body : ∃ b, typeDom k Φ (Γ.extend (cx.temp "keys") (.set kt)) cx.deeper u =
      .ok ⟨.set vt,b⟩) :
    ∃ a, tyDom (k+1) Φ Γ cx (.map t u) = .ok ⟨.set (.map kt vt),a⟩ := by
  obtain ⟨ks,left⟩ := keys
  obtain ⟨vs,right⟩ := values
  obtain ⟨bs,inner⟩ := body
  obtain ⟨p,var⟩ := BodyStmt.Guard.variableRead (Φ := Φ)
    (Γ := Γ.extend (cx.temp "keys") (.set kt))
    (x := cx.temp "keys") (ξ := .set kt) (by simp [TyEnv.extend])
  rw [tyDom.eq_def]
  simp only [left,right,Bind.bind,Except.bind,setElem,STm.at,Tm.at?,↓reduceDIte,Tm.cast,
    pure,Except.pure,var,inner]
  exact ⟨_,rfl⟩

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
            exact ⟨_,powersetDomain ((closedDispatch closed).trans term)⟩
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

def ProbeBudget (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (t : Check.Ty)
    (typed : Bool) : Prop :=
  if typed then tyDom n Φ Γ c t ≠ .error exhausted
  else c.closedValues t = true → closedCost t ≤ n

/-- The typed binder first calls typeDom, then probes tyDom with two
more steps than the unlisted branch spent on tyDom. Listed types can
refuse the probe immediately, allowing the symbolic union. -/
theorem typedProbeBudget {t : Check.Ty} {term : STm Φ Γ}
    (hit : typeDom k Φ Γ cx t = .ok term) :
    ProbeBudget (k+1) Φ Γ cx t true := by
  change tyDom (k+1) Φ Γ cx t ≠ fuelErr
  cases k with
  | zero => rw [typeDom.eq_def] at hit; contradiction
  | succ k =>
    have lift {u : Check.Ty} (ok : tyDom k Φ Γ cx u = .ok term) :
        tyDom (k+2) Φ Γ cx u ≠ fuelErr := by
      have done : tyDom k Φ Γ cx u ≠ fuelErr := by rw [ok]; exact nofun
      rw [Fuel.domain (show k ≤ k+2 by omega) done]
      exact done
    have refusal {α : Type} :
        (Except.error "translator: a binder over this type" : E α) ≠ fuelErr :=
      fun eq => (by decide : "translator: a binder over this type" ≠ exhausted)
        (Except.error.inj eq)
    rw [typeDom.eq_def] at hit
    cases t
    case def_ i =>
      rw [tyDom.eq_def]
      dsimp only
      split
      · intro err; contradiction
      · exact refusal
    case option | tuple => rw [tyDom.eq_def]; exact refusal
    all_goals apply lift; exact hit

/-- A successful type binder paid for typeDom in this exact scope.
The probe cannot exhaust its larger allowance, and even a successful
enumeration leaves the incoming environment unchanged. -/
theorem typedBinderProbe {t : Check.Ty} {te : _root_.Surface.TypeExpr}
    {σ : Ty} {term : Tm Φ Γ (.set σ)} {typed : Bool}
    (read : binderDom (k+1) Φ Γ cx sp (.type te) = .ok (⟨.set σ,term⟩,t,typed)) :
    ProbeBudget (k+1) Φ Γ cx t typed ∧
      ∀ rest, unionBase (k+1) Φ Γ cx t σ typed rest = Γ := by
  rw [binderDom] at read
  cases hit : cx.patTyRec cx.unit sp with
  | none => rw [hit] at read; contradiction
  | some actual =>
    rw [hit] at read
    cases run : typeDom k Φ Γ cx actual <;>
      simp only [run,Bind.bind,Except.bind,pure,Except.pure] at read
    · contradiction
    cases read
    exact ⟨typedProbeBudget run,fun rest => by cases rest <;> rfl⟩

/-- The union scan starts directly at tyDom. At each powerset the
scanner and the translator both spend a step on the type dispatcher
before the next tyDom. This lower bound uses no cardinality estimate. -/
theorem scannedClosedCost {visit : BodyLimits.ValueVisit} {a : BodyLimits.ScanCx}
    {t : Check.Ty} {count : Nat}
    (size : BodyLimits.sizeOfDomain visit a sp k .tyDom t = .ok count) :
    closedCost t ≤ k := by
  induction k using Nat.strongRecOn generalizing t count with
  | ind k ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      cases t <;> try exact Nat.succ_le_succ (Nat.zero_le _)
      case set t =>
        rw [BodyLimits.sizeOfDomain] at size
        obtain ⟨count,inner,_⟩ := BodyLimits.splitRun size
        rw [closedCost]
        match k with
        | 0 | 1 => contradiction
        | j+2 =>
          cases t <;> try exact Nat.le_add_left 3 j
          case set t =>
            have sub := ih (j+1) (by omega) (t := .set t) (count := count) inner
            omega

/-- One checked nonfinal binder. Use the suffix once in the environment
chosen by the probe, including the binder's own writes and lets. -/
theorem outerBinder {b : SBinder} {t : Check.Ty} {σ : Ty} {typed : Bool}
    {u : Tm Φ Γ (.set σ)} {x : Var} {ls : List (PLet Φ)} {next : Cx}
    (read : binderDom (k+1) Φ Γ cx p.sp dom = .ok (⟨.set σ,u⟩,t,typed))
    (bind : bindPat (Φ := Φ) (k+1) cx p t σ = .ok (x,ls,next))
    (paid : ProbeBudget (k+1) Φ Γ cx t typed)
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

variable {whole : List SBinder} {budget : Nat} {start : St} {result : History}

/-- The checker prefix in LocalBinders and the translator prefix here
end at the same suffix. Each step chooses its environment before the
binder writes. Only a nonfinal expression binder can add mapDomain. -/
inductive UnionPrefix (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (whole : List SBinder)
    (budget : Nat) : Nat → TyEnv → Cx → List SBinder → Prop where
  | start (sep : BodyStmt.Separate cx) : UnionPrefix Φ Γ cx whole budget budget Γ cx whole
  | step {n Δ c p dom pos rest t σ typed x ls next} {u : Tm Φ Δ (.set σ)}
      (prior : UnionPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest))
      (read : binderDom (n+1) Φ Δ c p.sp dom = .ok (⟨.set σ,u⟩,t,typed))
      (paid : rest ≠ [] → ProbeBudget (n+1) Φ Δ c t typed)
      (bind : bindPat (Φ := Φ) (n+1) c p t σ = .ok (x,ls,next))
      (ready : BodyStmt.Ready ls ((unionBase (n+1) Φ Δ c t σ typed rest).extend x σ))
      (sep : BodyStmt.Separate next) :
      UnionPrefix Φ Γ cx whole budget n
        (BodyStmt.letEnv ls ((unionBase (n+1) Φ Δ c t σ typed rest).extend x σ)) next rest

theorem UnionPrefix.separate {n Δ c rest}
    (path : UnionPrefix Φ Γ cx whole budget n Δ c rest) : BodyStmt.Separate c := by
  cases path with
  | start sep => exact sep
  | step _ _ _ _ _ sep => exact sep

/-- A checked domain, the cost of the extra probe if present, and
the actual binder transition. Lookup and domain induction are local
to the reached prefix. -/
def UnionChildren (rs : BodyLimits.RequestRoots st) (d : Nat) (start : St)
    (whole : List SBinder) (budget : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) : Prop :=
  ∀ s m a r p dom pos rest n Δ c,
    LocalBinders rs d start whole budget Δ cx s a (.mk p dom pos :: rest) (n+1) Φ Δ c →
    UnionPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest) →
    (bindersFrom d false a [.mk p dom pos]).run s = .ok (r,m) →
    ∃ (t : Check.Ty) (σ : Ty) (u : Tm Φ Δ (.set σ)) (typed : Bool),
      binderDom (n+1) Φ Δ c p.sp dom = .ok (⟨.set σ,u⟩,t,typed) ∧
      (rest ≠ [] → ProbeBudget (n+1) Φ Δ c t typed) ∧
      SeparatedBinding (n+1) Φ (unionBase (n+1) Φ Δ c t σ typed rest) c p t σ m

/-- With no binders left the translator is still inside the last
comprehension. Its filter and value each get the last binder's fuel. -/
def UnionTail (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (value : SExpr) (filter : Option SExpr) : List SBinder → Prop
  | [] => Projection (n+1) Φ Γ c τ value filter
  | b :: rest => ∃ u, trUnion (n+1) Φ Γ c τ (b :: rest) value filter = .ok u

theorem unionBinders
    (run : (Check.bindersAt (d+1) whole false).run start = .ok (result,after))
    (initial : LocalBinders rs d start whole budget Γ cx start ([],[]) whole budget Φ Γ cx)
    (sep : BodyStmt.Separate cx)
    (children : UnionChildren rs d start whole budget Φ Γ cx)
    (body : ∀ n Δ c, LocalBinders rs d start whole budget Δ cx after result [] n Φ Δ c →
      UnionPrefix Φ Γ cx whole budget n Δ c [] → Projection (n+1) Φ Δ c τ value filter) :
    UnionTail budget Φ Γ cx τ value filter whole := by
  refine walkBinders run initial (fun n Δ c xs =>
    UnionPrefix Φ Γ cx whole budget n Δ c xs → UnionTail n Φ Δ c τ value filter xs)
    body ?_ (.start sep)
  intro s m a r p dom pos rest n Δ c here head _ ih path
  obtain ⟨t,σ,u,typed,read,paid,⟨x,ls,next,bind,ready,frame,same,key,recs⟩,keep⟩ :=
    children _ _ _ _ _ _ _ _ _ _ _ here path head
  have suffix := ih _ _ frame same key recs (.step path read paid bind ready (keep _ _ _ bind))
  cases rest with
  | nil =>
    exact finalBinder (k := n) (p := p) (pos := pos) (τ := τ) (value := value)
      (filter := filter) read bind ready suffix
  | cons b rest =>
    exact outerBinder (k := n) (p := p) (pos := pos) (τ := τ) (b := b) (bs := rest)
      (value := value) (filter := filter) read bind (paid (by simp)) ⟨ready,suffix⟩

/-- A successful scoped set check supplies the precise filter and
projection visits. The scan rejects the zero-binder form as emptySetOf. -/
theorem setComprehension {v : V} {z : St} {b : SBinder}
    (here : BodyExpr.BodyUse rs (d+2) before
      (.mk (.setOf value (b :: bs) filter) sp) want raw after v z (budget+2) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.tyAt sp = .ok τ)
    (active : cx.active = [cx.key]) (sep : BodyStmt.Separate cx)
    (enough : (b :: bs).length ≤ budget)
    (recursive : ∀ x a r, (x,a,r) ∈ cx.recs → Φ x = some (a,r))
    (children : ∀ s, Check.enter.run before = .ok ((),s) →
      UnionChildren rs d s (b :: bs) budget Φ Γ cx)
    (body : ∀ s r m u a w σ, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) (b :: bs) false).run s = .ok (r,m) →
      FilterRun (d+1) m u filter →
      (Check.exprAt (d+1) value (elementWant want)).run u = .ok (a,w) →
      Front.lay st Front.layDepth a.ty = some σ → Check.leave.run w = .ok ((),after) →
      ∀ n Δ c, LocalBinders rs d s (b :: bs) budget Δ cx m r [] n Φ Δ c →
      UnionPrefix Φ Γ cx (b :: bs) budget n Δ c [] → Projection (n+1) Φ Δ c σ value filter) :
    BodyExpr.Ready (budget+2) Φ Γ cx (.mk (.setOf value (b :: bs) filter) sp) τ := by
  obtain ⟨s,r,m,u,a,w,enter,run,test,project,result,leave⟩ := setRun here.finish.body
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  rw [result] at layout
  obtain ⟨σ,rfl,element⟩ := setLayout layout
  have frame : BodyStmt.Frame before Γ cx := ⟨here.unit,here.owner,active,here.recording,here.scope⟩
  have initial := LocalBinders.enter (d := d) here.selected here.scan frame here.finalState
    recursive enough enter
  have built := unionBinders (τ := σ) (value := value) (filter := filter) run initial sep
    (children s enter) (body s r m u a w σ enter run test project element leave)
  rw [UnionTail] at built
  obtain ⟨v,term⟩ := built
  apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨v,?_⟩
  rw [tr,plain]
  simp only [read,Bind.bind,Except.bind,term] <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
