import Pipeline.Surface.Tr.Whole.Records.BodyQuant
import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodyStmtChildren

/-! F0019, #440. A binder step advances the checker history exactly once.
The suffix may be used several times, in different target environments. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {kt vt τ : Ty} {st before after : St} {rs : BodyLimits.RequestRoots st}

variable {start : St} {whole bs : List SBinder} {budget : Nat}
  {bound : TyEnv} {parent : Cx} {acc result : History}
  {ss : List SStmt} {tail : SExpr} {pos : Span}
  {pat : _root_.Surface.Pattern} {dom : _root_.Surface.Domain}

open BodyExpr (Ready readyOfValue)

/-- Lookup of the recorded binder type is separate from the domain IH.
Type domains use the type from the pattern site, including substitution. -/
def DomainChild (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (site : Span) (dom : _root_.Surface.Domain) (t : Check.Ty) (τ : Ty) : Prop :=
  c.patTyRec c.unit site = some t ∧
    match dom with
    | .in_ e => ∃ a, tr n Φ Γ c e = .ok ⟨.set τ,a⟩
    | .type _ => ∃ a, typeDom n Φ Γ c t = .ok ⟨.set τ,a⟩

theorem DomainChild.term {t : Check.Ty} (h : DomainChild k Φ Γ cx sp dom t τ) :
    ∃ a typed, binderDom (k+1) Φ Γ cx sp dom = .ok (⟨.set τ,a⟩,t,typed) := by
  obtain ⟨read,child⟩ := h
  cases dom <;> obtain ⟨a,term⟩ := child
  · refine ⟨a,false,?_⟩
    rw [binderDom,read]
    simp only [term] <;> rfl
  · refine ⟨a,true,?_⟩
    rw [binderDom,read]
    simp only [term] <;> rfl

theorem recordedBound {key : String} {e : SExpr} {unit : Nat} {adjust : Bool}
    (owner : cx.st.boundExprs.get? key = some (e,unit,adjust))
    (child : ∃ a, trAt k Φ Γ { cx with
      unit := unit, key := cx.st.boundOwner key, locals := [], self := none } .int e = .ok a) :
    ∃ a, trBound (k+1) Φ Γ cx key = .ok (a,adjust) := by
  obtain ⟨a,hit⟩ := child
  refine ⟨a,?_⟩
  rw [trBound,owner]
  simp only [hit] <;> rfl

/-- tyDom reads both records and only inspects the upper adjustment. -/
theorem rangeDomain {l h : String} {lower adjust : Bool}
    (lo : ∃ a, trBound k Φ Γ cx l = .ok (a,lower))
    (hi : ∃ b, trBound k Φ Γ cx h = .ok (b,adjust)) :
    ∃ a, typeDom (k+2) Φ Γ cx (.range l h) = .ok ⟨.set .int,a⟩ := by
  obtain ⟨a,left⟩ := lo
  obtain ⟨b,right⟩ := hi
  rw [typeDom.eq_def]
  change ∃ u, tyDom (k+1) Φ Γ cx (.range l h) = .ok ⟨.set .int,u⟩
  rw [tyDom.eq_def]
  cases adjust <;> simp only [left,right,Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩

/-- Opening a checker scope changes no visible lookup. The environment
starts at the caller and changes at the first actual binder write. -/
theorem LocalBinders.enter
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (frame : BodyStmt.Frame before Γ cx) (same : cx.st = st)
    (recursive : ∀ x a r, (x,a,r) ∈ cx.recs → Φ x = some (a,r))
    (enough : whole.length ≤ budget) (entry : Check.enter.run before = .ok ((),start)) :
    LocalBinders rs d start whole budget Γ cx start ([],[]) whole budget Φ Γ cx := by
  cases entry
  exact ⟨selected,scan,⟨frame.unit,frame.owner,frame.active,frame.recording,
    frame.scope.receiver,frame.scope.visible⟩,same,recursive,⟨[],rfl,rfl,rfl⟩,
    rfl,rfl,fun _ _ eq => eq,enough⟩

/-- Each case receives the singleton checker run at the actual prefix.
The recursion principle supplies the remaining fuel and transports
selection, the updated frame, the owner and the checked prefix. -/
theorem walkBinders
    (run : (Check.bindersAt (d+1) whole false).run start = .ok (result,after))
    (initial : LocalBinders rs d start whole budget bound parent start ([],[]) whole budget Φ Γ cx)
    (P : Nat → TyEnv → Cx → List SBinder → Prop)
    (nil : ∀ n Δ c,
      LocalBinders rs d start whole budget Δ parent after result [] n Φ Δ c → P n Δ c [])
    (step : ∀ s m a r p dom pos rest n Δ c,
      LocalBinders rs d start whole budget Δ parent s a (.mk p dom pos :: rest) (n+1) Φ Δ c →
      (bindersFrom d false a [.mk p dom pos]).run s = .ok (r,m) →
      (bindersFrom d false r rest).run m = .ok (result,after) →
      (∀ Ω next, BodyStmt.Frame m Ω next → next.st = c.st → next.key = c.key → next.recs = c.recs →
        P n Ω next rest) → P (n+1) Δ c (.mk p dom pos :: rest)) :
    P budget Γ cx whole := by
  have first : LocalBinders rs d start whole budget Γ parent start ([],[]) whole budget Φ Γ cx :=
    { initial with boundFrame := initial.frame, environment := fun _ _ eq => eq }
  refine bindersInduction initial.selected run (fun s a xs => ∀ n Δ c,
    LocalBinders rs d start whole budget Δ parent s a xs n Φ Δ c → P n Δ c xs)
    nil ?_ ?_ budget Γ cx first
  · intro s m a r p e pos rest head more _ ih n Δ c here
    cases n with
    | zero => have h := here.remaining; simp at h
    | succ n =>
      exact step _ _ _ _ _ _ _ _ _ _ _ here head more fun Ω next frame same key recs =>
        ih n Ω next (here.advance head frame same key recs)
  · intro s m a r p t pos rest head more _ _ ih n Δ c here
    cases n with
    | zero => have h := here.remaining; simp at h
    | succ n =>
      exact step _ _ _ _ _ _ _ _ _ _ _ here head more fun Ω next frame same key recs =>
        ih n Ω next (here.advance head frame same key recs)

/-- The pattern result is a separate obligation for destructor binders.
For a single name it follows directly from the checked write. -/
def Binding (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (p : _root_.Surface.Pattern)
    (t : Check.Ty) (τ : Ty) (z : St) : Prop :=
  ∃ x ls next,
    bindPat (Φ := Φ) n c p t τ = .ok (x,ls,next) ∧ BodyStmt.Ready ls (Γ.extend x τ) ∧
    BodyStmt.Frame z (BodyStmt.letEnv ls (Γ.extend x τ)) next ∧
    next.st = c.st ∧ next.key = c.key ∧ next.recs = c.recs

theorem nameBinding {x : _root_.Surface.Ident} {t : Check.Ty}
    (frame : BodyStmt.Frame before Γ cx) (sep : BodyStmt.Separate cx)
    (write : (Check.bind x.text t).run before = .ok ((),after))
    (layout : Front.lay cx.st Front.layDepth t = some τ) :
    Binding k Φ Γ cx (.mk (.path ⟨[x],pos⟩) sp) t τ after :=
  ⟨cx.name x.text,[],cx.bind x.text,rfl,True.intro,
    frame.afterChoice (Δ := Γ) sep (fun _ _ => rfl) write layout,rfl,rfl,rfl⟩

/-- An ordinary action or comprehension binder preserves receiver and
source-name separation. A tuple must establish this for its own lets. -/
def SeparatedBinding (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (p : _root_.Surface.Pattern)
    (t : Check.Ty) (τ : Ty) (z : St) : Prop :=
  Binding n Φ Γ c p t τ z ∧
    ∀ x ls next, bindPat (Φ := Φ) n c p t τ = .ok (x,ls,next) → BodyStmt.Separate next

/-- Use the ordinary checkedName result at the actual prefix. This
also allows the new binding to shadow an older local of another type. -/
theorem separatedNameBinding {x : _root_.Surface.Ident} {pos : Span} {t : Check.Ty}
    (sep : BodyStmt.Separate cx)
    (binding : Binding k Φ Γ cx (.mk (.path ⟨[x],pos⟩) sp) t τ after) :
    SeparatedBinding k Φ Γ cx (.mk (.path ⟨[x],pos⟩) sp) t τ after := by
  refine ⟨binding,?_⟩
  intro y ls next hit
  cases hit
  exact sep.bind x.text

/-- Renaming the quantifier cannot capture a receiver or any visible
local, even if the source name already occurs in the outer scope. -/
theorem quantNameBinding {x : _root_.Surface.Ident} {t : Check.Ty}
    (frame : BodyStmt.Frame before Γ cx)
    (write : (Check.bind x.text t).run before = .ok ((),after))
    (layout : Front.lay cx.st Front.layDepth t = some τ) :
    Binding k Φ Γ (cx.quantVar x.text) (.mk (.path ⟨[x],pos⟩) sp) t τ after := by
  let c := cx.quantVar x.text
  have fresh := cx.quantVar_avoids x.text
  have scope : BodyStmt.Frame before Γ c :=
    ⟨frame.unit,frame.owner,frame.active,frame.recording,frame.scope.receiver,frame.scope.visible⟩
  cases write
  refine ⟨c.name x.text,[],c.bind x.text,rfl,True.intro,
    ⟨scope.unit,scope.owner,scope.active,scope.recording,?_⟩,rfl,rfl,rfl⟩
  refine BodyStmt.nameScope (info := .none) (Δ := Γ) (name := x.text) scope.scope rfl layout ?_ ?_
  · intro y recv
    have ne : y ≠ c.name x.text := by
      intro eq
      apply fresh
      change cx.self = some y at recv
      simp [Cx.live,recv,eq,c]
    simp [TyEnv.extend,ne]
  · intro n y _ read
    have ne : y ≠ c.name x.text := by
      intro eq
      apply fresh
      obtain ⟨a,b,h,_⟩ := List.lookup_eq_some_iff.mp read
      have mem : (n,y) ∈ cx.locals := by change (n,y) ∈ c.locals; simp [h]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,eq⟩))
    simp [TyEnv.extend,ne]

def checkDomain (d : Nat) : _root_.Surface.Domain → Check.M Check.Ty
  | .in_ e => Check.valueDomainAt d e none false
  | .type t => Check.domainWantAt d (.type t) none

/-- A name binder writes the domain's actual type twice, first to the
pattern recording and then to the lexical scope. No constructor lookup
is used for a name in this loop. -/
theorem nameRun {x : _root_.Surface.Ident} {path : Span}
    (head : (bindersFrom d false acc [.mk (.mk (.path ⟨[x],path⟩) sp) dom pos]).run before =
      .ok (result,after)) :
    ∃ t b m, (checkDomain d dom).run before = .ok (t,b) ∧
      (Check.notePat sp t).run b = .ok ((),m) ∧
      (Check.bind x.text t).run m = .ok ((),after) ∧
      result = (acc.1 ++ [t],acc.2) := by
  have one : Check.pathText ⟨[x],path⟩ = x.text := by simp [Check.pathText]
  cases dom with
  | in_ e =>
    cases blocked : (Check.namesIn e).any acc.2.contains with
    | true =>
      simp only [bindersFrom,List.forIn_cons,List.forIn_nil,bind_assoc,
        blocked,↓reduceIte] at head
      obtain ⟨_,_,_,rest⟩ := BodyHistory.bindRun head
      obtain ⟨_,_,_,rest⟩ := BodyHistory.bindRun rest
      obtain ⟨_,_,bad,_⟩ := BodyHistory.bindRun rest
      contradiction
    | false =>
      simp only [bindersFrom,List.forIn_cons,List.forIn_nil,bind_assoc,pure_bind,
        blocked,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,
        beq_self_eq_true,one] at head
      obtain ⟨t,b,domain,rest⟩ := BodyHistory.bindRun head
      obtain ⟨_,m,note,rest⟩ := BodyHistory.bindRun rest
      obtain ⟨_,z,write,done⟩ := BodyHistory.bindRun rest
      cases done
      exact ⟨t,b,m,domain,note,write,rfl⟩
  | type ty =>
    simp only [bindersFrom,List.forIn_cons,List.forIn_nil,bind_assoc,pure_bind,
      ↓reduceIte,List.length_cons,List.length_nil,beq_self_eq_true,one] at head
    obtain ⟨t,b,domain,rest⟩ := BodyHistory.bindRun head
    obtain ⟨_,m,note,rest⟩ := BodyHistory.bindRun rest
    obtain ⟨_,z,write,done⟩ := BodyHistory.bindRun rest
    cases done
    exact ⟨t,b,m,domain,note,write,rfl⟩

/-- The remaining observation at a name binder. The domain check and
notePat refer to the same visit. The read is in the final context. -/
def PatternRead (d : Nat) (s : St) (c : Cx) (sp : Span)
    (dom : _root_.Surface.Domain) : Prop :=
  ∀ t b m, (checkDomain d dom).run s = .ok (t,b) →
    (Check.notePat sp t).run b = .ok ((),m) → c.patTyRec c.unit sp = some t

/-- For a checked name the child obligation is just the domain, its
layout and the frame before the lexical write. PatternRead is kept
explicit until the final recording law is available. -/
theorem checkedName {x : _root_.Surface.Ident} {path : Span} (rename : Bool)
    (head : (bindersFrom d false acc [.mk (.mk (.path ⟨[x],path⟩) sp) dom pos]).run before =
      .ok (result,after))
    (read : PatternRead d before cx sp dom)
    (sep : rename = false → BodyStmt.Separate cx)
    (child : ∀ t b m, (checkDomain d dom).run before = .ok (t,b) →
      (Check.notePat sp t).run b = .ok ((),m) →
      ∃ σ, BodyStmt.Frame m Γ cx ∧ Front.lay cx.st Front.layDepth t = some σ ∧
        match dom with
        | .in_ e => ∃ a, tr k Φ Γ cx e = .ok ⟨.set σ,a⟩
        | .type _ => ∃ a, typeDom k Φ Γ cx t = .ok ⟨.set σ,a⟩) :
    ∃ t σ, DomainChild k Φ Γ cx sp dom t σ ∧
      Binding (k+1) Φ Γ (if rename then cx.quantVar x.text else cx)
        (.mk (.path ⟨[x],path⟩) sp) t σ after := by
  obtain ⟨t,b,m,run,note,write,_⟩ := nameRun head
  obtain ⟨σ,frame,layout,term⟩ := child t b m run note
  refine ⟨t,σ,⟨read t b m run note,?_⟩,?_⟩
  · cases dom <;> exact term
  cases rename with
  | false => exact nameBinding frame (sep rfl) write layout
  | true => exact quantNameBinding frame write layout

/-- Match a checked prefix with the exact environment and context
created by trQuant. A frame for an unrelated context cannot start or
resume this path. -/
inductive QuantPrefix (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (whole : List SBinder)
    (budget : Nat) : Nat → TyEnv → Cx → List SBinder → Prop where
  | start : QuantPrefix Φ Γ cx whole budget budget Γ cx whole
  | step {n Δ c p dom pos rest t σ x ls next}
      (prior : QuantPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest))
      (domain : DomainChild n Φ Δ c p.sp dom t σ)
      (bind : bindPat (Φ := Φ) (n+1) (c.quantScope p) p t σ = .ok (x,ls,next))
      (ready : BodyStmt.Ready ls (Δ.extend x σ)) :
      QuantPrefix Φ Γ cx whole budget n (BodyStmt.letEnv ls (Δ.extend x σ)) next rest

def BinderChildren (rs : BodyLimits.RequestRoots st) (d : Nat) (start : St)
    (whole : List SBinder) (budget : Nat) (Γ : TyEnv) (cx : Cx) (Φ : FnTyEnv) : Prop :=
  ∀ s m a r p dom pos rest n Δ c,
    LocalBinders rs d start whole budget Δ cx s a (.mk p dom pos :: rest) (n+1) Φ Δ c →
    QuantPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest) →
    (bindersFrom d false a [.mk p dom pos]).run s = .ok (r,m) →
    ∃ t σ, DomainChild n Φ Δ c p.sp dom t σ ∧ Binding (n+1) Φ Δ (c.quantScope p) p t σ m

theorem quantify (all : Bool)
    (run : (Check.bindersAt (d+1) whole false).run start = .ok (result,after))
    (initial : LocalBinders rs d start whole budget Γ cx start ([],[]) whole budget Φ Γ cx)
    (children : BinderChildren rs d start whole budget Γ cx Φ)
    (body : ∀ n Δ c, LocalBinders rs d start whole budget Δ cx after result [] n Φ Δ c →
      QuantPrefix Φ Γ cx whole budget n Δ c [] →
      ∃ t, trBlockAt n Φ Δ c .bool ss tail = .ok t) :
    ∃ t, trQuant (budget+1) Φ Γ cx all whole ss tail = .ok t := by
  refine walkBinders run initial (fun n Δ c xs =>
    QuantPrefix Φ Γ cx whole budget n Δ c xs →
    ∃ t, trQuant (n+1) Φ Δ c all xs ss tail = .ok t) ?_ ?_ .start
  · intro n Δ c here path
    obtain ⟨t,term⟩ := body n Δ c here path
    exact ⟨t,quantNil all term⟩
  · intro s m a r p dom pos rest n Δ c here head _ ih path
    obtain ⟨t,σ,child,x,ls,next,bind,ready,frame,stEq,key,recs⟩ :=
      children _ _ _ _ _ _ _ _ _ _ _ here path head
    obtain ⟨u,typed,domain⟩ := child.term
    have keep : (c.quantScope p).st = c.st ∧ (c.quantScope p).key = c.key ∧
        (c.quantScope p).recs = c.recs := by
      unfold Cx.quantScope
      split <;> exact ⟨rfl,rfl,rfl⟩
    have suffix := ih _ next frame (stEq.trans keep.1) (key.trans keep.2.1) (recs.trans keep.2.2)
      (.step path child bind ready)
    obtain ⟨v,term⟩ := BodyStmt.wrapValue
      (body := fun Ω => trQuant (n+1) Φ Ω next all rest ss tail) ready suffix
    rw [trQuant.eq_def]
    simp only [domain,Bind.bind,Except.bind,pure,Except.pure,setElem,STm.at,Tm.at?,
      ↓reduceDIte,Tm.cast,bind,term]
    exact ⟨_,rfl⟩

/-- The checked Boolean block starts in the post-state of bindersAt.
Neither the result type nor the scope entry is a separate premise. -/
theorem boolean {w : Option Check.Ty} {raw v : V} {z : St} (all : Bool)
    (here : BodyExpr.ExprReached rs (d+2) before
      (.mk (.quant (if all then .all else .exists_) whole (.mk ss tail pos)) sp)
      w raw after v z (budget+2) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (active : cx.active = [cx.key]) (enough : whole.length ≤ budget)
    (recursive : ∀ x a r, (x,a,r) ∈ cx.recs → Φ x = some (a,r))
    (children : ∀ s, Check.enter.run before = .ok ((),s) →
      BinderChildren rs d s whole budget Γ cx Φ)
    (body : ∀ s result m a u, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) whole false).run s = .ok (result,m) →
      (Check.blockAt (d+1) (.mk ss tail pos) (some .bool)).run m = .ok (a,u) →
      ∀ n Δ c, LocalBinders rs d s whole budget Δ cx m result [] n Φ Δ c →
      QuantPrefix Φ Γ cx whole budget n Δ c [] →
      ∃ t, trBlockAt n Φ Δ c .bool ss tail = .ok t) :
    Ready (budget+2) Φ Γ cx
      (.mk (.quant (if all then .all else .exists_) whole (.mk ss tail pos)) sp) τ := by
  have check := here.body
  rw [booleanRun] at check
  obtain ⟨s,u,entry,inside,_⟩ := BodyHistory.scopeRun check
  obtain ⟨⟨ts,parts⟩,m,binders,more⟩ := BodyHistory.bindRun inside
  obtain ⟨a,y,block,ret⟩ := BodyHistory.bindRun more
  have eq : ({ty := .bool} : V) = raw := (Prod.mk.inj (Except.ok.inj ret)).1
  have layout := here.toTrace.intrinsicLayout.trans here.layout
  rw [← eq] at layout
  change some Ty.bool = some τ at layout
  cases layout
  have frame : BodyStmt.Frame before Γ cx := ⟨here.unit,here.owner,active,here.recording,here.scope⟩
  have initial := LocalBinders.enter (d := d) here.selected here.scan frame here.finalState
    recursive enough entry
  obtain ⟨t,term⟩ := quantify all binders initial (children s entry)
    (body s _ m a y entry binders block)
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨t,?_⟩
  cases all <;> simp only [Bool.false_eq_true,↓reduceIte] <;> rw [tr,plain] <;>
    simp only [term] <;> rfl

theorem choose {x : _root_.Surface.Ident} {path block startSpan : Span} {t : Check.Ty}
    (plain : cx.wantAtRec cx.unit sp = none) (domain : DomainChild k Φ Γ cx pos dom t τ)
    (body : ∃ p, trBlockAt (k+1) Φ (Γ.extend ((cx.quantVar x.text).name x.text) τ)
      ((cx.quantVar x.text).bind x.text) .bool ss tail = .ok p) :
    Ready (k+2) Φ Γ cx (.mk (.quant .choose
      [.mk (.mk (.path ⟨[x],path⟩) pos) dom block] (.mk ss tail startSpan)) sp) τ := by
  obtain ⟨_,_,read⟩ := domain.term
  obtain ⟨_,term⟩ := body
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  rw [tr,plain]
  simp only [read,Bind.bind,Except.bind,pure,Except.pure,setElem,STm.at,Tm.at?,
    ↓reduceDIte,Tm.cast,term]
  exact ⟨_,rfl⟩

theorem mapOfName {x y : _root_.Surface.Ident} {path key keyPath binder : Span}
    {value : SExpr} {t : Check.Ty}
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.tyAt sp = .ok (.map kt vt))
    (matchKey : y.text = x.text) (domain : DomainChild k Φ Γ cx pos dom t kt)
    (child : ∃ a, trAt (k+1) Φ (Γ.extend (cx.name x.text) kt) (cx.bind x.text) vt value = .ok a) :
    Ready (k+2) Φ Γ cx (.mk (.mapOf (.mk (.path ⟨[y],keyPath⟩) key) value
      [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder]) sp) (.map kt vt) := by
  obtain ⟨_,_,hit⟩ := domain.term
  obtain ⟨_,term⟩ := child
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  rw [tr,plain]
  simp [read,hit,matchKey,Bind.bind,Except.bind,pure,Except.pure,STm.at,Tm.at?,Tm.cast,term]

/-- The recursive branch re-enters the domain with a deeper context
and a larger function environment. Neither visit can be inferred from
the other. -/
def SumBody (k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (x : String)
    (site : Span) (dom : _root_.Surface.Domain) (t : Check.Ty) (σ : Ty)
    (ss : List SStmt) (tail : SExpr) : Prop :=
  let scope := c.quantVar x
  let v := scope.name x
  let arg := Ty.pair .int (.set σ)
  let recFns := Φ.extend (c.temp "sum") arg .int
  (∃ u, trBlockAt (k+1) Φ (Γ.extend v σ) (scope.bind x) .int ss tail = .ok u) ∧
  (∃ u, trBlockAt (k+1) recFns ((Γ.extend (c.temp "sa") arg).extend v σ)
    (scope.deeper.bind x) .int ss tail = .ok u) ∧
  DomainChild k recFns Γ c.deeper site dom t σ

private theorem recursiveCall {f : Var} {σ : Ty} (a : Tm (Φ.extend f σ .int) Γ σ) :
    ∃ u, Tm.call f a .int = .ok u := by
  have read : Φ.extend f σ .int f = some (σ,.int) := by simp [FnTyEnv.extend]
  unfold Tm.call
  split <;> rename_i eq <;> rw [read] at eq <;> cases eq
  simp [pure,Except.pure]

set_option maxHeartbeats 1600000 in
theorem sum {x : _root_.Surface.Ident} {path block body : Span} {t : Check.Ty}
    (plain : cx.wantAtRec cx.unit sp = none) (domain : DomainChild k Φ Γ cx pos dom t τ)
    (children : SumBody k Φ Γ cx x.text pos dom t τ ss tail) :
    Ready (k+2) Φ Γ cx (.mk (.quant .sum [.mk (.mk (.path ⟨[x],path⟩) pos) dom block]
      (.mk ss tail body)) sp) .int := by
  obtain ⟨u,_,read⟩ := domain.term
  obtain ⟨⟨_,simple⟩,⟨term,step⟩,again⟩ := children
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  rw [tr,plain]
  simp only [read,Bind.bind,Except.bind,pure,Except.pure,setElem]
  split
  · simp only [simple]
    exact ⟨_,rfl⟩
  · let v := (cx.quantVar x.text).name x.text
    let a := cx.temp "sa"
    let σ := Ty.pair .int (.set τ)
    let Ψ := Φ.extend (cx.temp "sum") σ .int
    have ne : a ≠ v := Cx.temp_ne_name _ _ _ _
    obtain ⟨av,ra⟩ := BodyStmt.Guard.variableRead (Φ := Ψ) (Γ := Γ.extend a σ)
      (x := a) (ξ := σ) (by simp [TyEnv.extend])
    obtain ⟨av',ra'⟩ := BodyStmt.Guard.variableRead (Φ := Ψ) (Γ := (Γ.extend a σ).extend v τ)
      (x := a) (ξ := σ) (by simp [TyEnv.extend,ne])
    obtain ⟨xv,rx⟩ := BodyStmt.Guard.variableRead (Φ := Ψ) (Γ := (Γ.extend a σ).extend v τ)
      (x := v) (ξ := τ) (by simp [TyEnv.extend])
    obtain ⟨dom',_,second⟩ := DomainChild.term again
    obtain ⟨_,call⟩ := recursiveCall (Φ := Φ) (f := cx.temp "sum") (σ := σ)
      (Tm.pair (Tm.add (Tm.fst av') term)
        (Tm.setDiff (Tm.snd av') (Tm.setInsert xv (Tm.setEmpty τ))))
    obtain ⟨_,init⟩ := recursiveCall (Φ := Φ) (f := cx.temp "sum") (σ := σ)
      (Tm.pair (Tm.intLit 0) dom')
    dsimp only [Ψ,σ,a,v] at ra ra' rx call
    simp only [ra,ra',rx,step,call,second,pure,Except.pure,
      STm.at,Tm.at?,↓reduceDIte,Tm.cast,init]
    exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
