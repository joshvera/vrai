import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinders
import Pipeline.Surface.Tr.Whole.Records.BodyQuantQuote
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardTerms

/-! F0019, #440. Both one_of and any may pick a map. The symbolic
case introduces no temporary. Closed keys make one choice per index. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {kt vt τ : Ty} {st before after : St} {rs : BodyLimits.RequestRoots st}

variable {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {state : Check.Ty} {ss : List SStmt} {tail : SExpr}
  {x : String} {keys values : SExpr} {dom : TypedTLA.Expr}
  {count : Nat} {rest : (Δ : TyEnv) → Cx → E (F Δ)}
open BodyStmt (Preserves MapsChild ActionReached)

/-- With no binder and no child, the new final-dispatch check is the
only reason one unit of action fuel is impossible. -/
theorem emptyLeaf {l n : Nat} :
    BodyStmt.LeafChildren Γ cx alg out state τ d l n before after
      (.mk (.any [] (.arms [])) sp) := by
  intro _ scan
  cases l with
  | zero => contradiction
  | succ l =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases n with
      | zero => contradiction
      | succ n => exact ⟨_,anyEmpty⟩

theorem random {x : _root_.Surface.Ident} {set : SExpr} {pos : Span}
    (run : (Check.stepAt (d+1) (.mk (.random x set (.mk ss tail pos)) sp) state).run before =
      .ok ((),after))
    (accept : BodyStmt.Handles Φ τ F alg out)
    (domain : ∀ t m, (Check.valueDomainAt d set none false).run before = .ok (t,m) →
      ∃ σ u, Front.lay cx.st Front.layDepth t = some σ ∧ tr k Φ Γ cx set = .ok ⟨.set σ,u⟩)
    (body : ∀ t σ m b s v z, (Check.valueDomainAt d set none false).run before = .ok (t,m) →
      Front.lay cx.st Front.layDepth t = some σ → Check.enter.run m = .ok ((),b) →
      (Check.bind x.text t).run b = .ok ((),s) →
      (Check.blockAt d (.mk ss tail pos) (some state)).run s = .ok (v,z) →
      ∃ u, trBlock k Φ (Γ.extend (cx.name x.text) σ) (cx.bind x.text) ss tail = .ok ⟨τ,u⟩) :
    ∃ a, trA (k+1) Φ Γ cx F alg out (.mk (.random x set (.mk ss tail pos)) sp) = .ok a := by
  rw [Check.stepAt] at run
  obtain ⟨t,m,source,scope⟩ := BodyHistory.bindRun run
  obtain ⟨b,_,enter,inside,_⟩ := BodyHistory.scopeRun scope
  obtain ⟨_,s,write,block⟩ := BodyHistory.bindRun inside
  obtain ⟨v,z,checked,_⟩ := BodyHistory.bindRun block
  obtain ⟨σ,u,layout,dom⟩ := domain _ _ source
  obtain ⟨p,term⟩ := body _ _ _ _ _ _ _ source layout enter write checked
  exact BodyStmt.stepReturn accept ⟨σ,u,p,dom,term⟩

private theorem updates {xs : List (Tm Φ Γ kt × Nat)} (acc : Tm Φ Γ (.map kt vt))
    (reads : ∀ a i, (a,i) ∈ xs → Γ (cx.temp s!"pick{i}") = some vt) :
    ∃ m, xs.foldlM (fun m (a,i) => do
      return Tm.mapUpdate m a (← varAt (cx.temp s!"pick{i}") vt)) acc = .ok m := by
  induction xs generalizing acc with
  | nil => exact ⟨_,rfl⟩
  | cons pair xs ih =>
    obtain ⟨a,i⟩ := pair
    obtain ⟨u,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (reads a i (.head _))
    rw [List.foldlM_cons]
    simp only [read,Bind.bind,Except.bind,pure,Except.pure]
    exact ih (Tm.mapUpdate acc a u) (fun b j h => reads b j (.tail _ h))

/-- Facts used only when closedElems returned a concrete list. Reads
of the value set are separate visits at decreasing allowances. -/
structure ClosedPicks (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (n count : Nat)
    (vt : Ty) (values : SExpr) : Prop where
  enough : count < n
  fresh : ∀ i, i < count → c.temp s!"pick{i}" ∉ c.live
  value : ∀ Δ, Preserves c Γ Δ → ∀ j, n-count ≤ j → j < n →
    ∃ u, trAt j Φ Δ c (.set vt) values = .ok u

/-- Exactly the temporary writes made by trPicks, in index order. -/
def pickEnv (c : Cx) (vt : Ty) (Γ : TyEnv) (indices : List Nat) : TyEnv :=
  indices.foldl (fun Δ i => Δ.extend (c.temp s!"pick{i}") vt) Γ

def mapEnv (c : Cx) {kt : Ty} (vt : Ty) (u : Tm Φ Γ (.set kt)) : TyEnv :=
  match (closedElems "maps" kt u.e : E (List (Tm Φ Γ kt))) with
  | .error _ => Γ
  | .ok ks => pickEnv c vt Γ (List.range ks.length)

theorem picks (initial : ∃ ks : List (Tm Φ Γ kt),
    closedElems "maps" kt dom = .ok ks ∧ ks.length = count)
    (input : ClosedPicks Φ Γ cx k count vt values)
    (resume : ∀ Δ, Preserves cx Γ Δ → Δ = pickEnv cx vt Γ (List.range count) →
      ∃ a, rest (Δ.extend (cx.name x) (.map kt vt)) (cx.bind x) = .ok a) :
    ∃ a, trPicks k Φ Γ cx F alg x dom kt vt values (List.range count) rest = .ok a := by
  have go (is : List Nat) (n : Nat) (Δ : TyEnv)
      (spent : n = k - count + is.length) (subset : ∀ i ∈ is, i < count)
      (limit : is.length ≤ count) (preserve : Preserves cx Γ Δ)
      (target : pickEnv cx vt Δ is = pickEnv cx vt Γ (List.range count))
      (seen : ∀ i, i < count → i ∉ is → Δ (cx.temp s!"pick{i}") = some vt) :
      ∃ a, trPicks n Φ Δ cx F alg x dom kt vt values is rest = .ok a := by
    have enough := input.enough
    induction is generalizing n Δ with
    | nil =>
      cases n with
      | zero => simp at spent; omega
      | succ n =>
        obtain ⟨keys,hit,num⟩ := initial
        obtain ⟨ks,enumerate,len⟩ := closedCount hit Δ
        obtain ⟨m,write⟩ := updates (cx := cx) (xs := ks.zipIdx) (Tm.mapEmpty kt vt) (by
          intro a i pos
          have h := (List.mem_zipIdx pos).2.1
          exact seen i (by omega) (by simp))
        obtain ⟨a,done⟩ := resume Δ preserve target
        simp only [Bind.bind,Except.bind,pure,Except.pure] at write
        rw [trPicks.eq_def]
        simp only [enumerate,write,done,Bind.bind,Except.bind,pure,Except.pure]
        exact ⟨_,rfl⟩
    | cons i is ih =>
      simp only [List.length_cons] at limit spent
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨u,read⟩ := input.value Δ preserve n (by omega) (by omega)
        obtain ⟨a,suffix⟩ := ih n (Δ.extend (cx.temp s!"pick{i}") vt)
          (by omega) (fun j hj => subset _ (.tail _ hj)) (by omega) (by
            intro y live
            have ne : y ≠ cx.temp s!"pick{i}" := by
              intro eq
              subst y
              exact input.fresh i (subset i (.head _)) live
            rw [TyEnv.extend,ite_eq_right ne,preserve y live]) target (by
            intro j lt absent
            rw [TyEnv.extend]
            split
            · rfl
            · rename_i ne
              apply seen j lt
              intro mem
              rcases List.mem_cons.mp mem with rfl | mem
              · exact ne rfl
              · exact absent mem)
        rw [trPicks.eq_def]
        simp only [read,suffix,Bind.bind,Except.bind,pure,Except.pure]
        exact ⟨_,rfl⟩
  have enough := input.enough
  exact go _ _ Γ (by rw [List.length_range]; omega) (fun _ h => List.mem_range.mp h)
    (by simp) (fun _ _ => rfl) rfl (fun i lt no => False.elim (no (List.mem_range.mpr lt)))

private theorem mapsAt {u : Tm Φ Γ (.set kt)} {v : Tm Φ Γ (.set vt)}
    (left : tr k Φ Γ cx keys = .ok ⟨.set kt,u⟩)
    (right : tr k Φ Γ cx values = .ok ⟨.set vt,v⟩)
    (closed : ∀ ks : List (Tm Φ Γ kt), closedElems "maps" kt u.e = .ok ks →
      ClosedPicks Φ Γ cx k ks.length vt values)
    (resume : ∀ Δ, Preserves cx Γ Δ → Δ = mapEnv cx vt u →
      ∃ a, rest (Δ.extend (cx.name x) (.map kt vt)) (cx.bind x) = .ok a) :
    ∃ a, trOneOfMaps (k+1) Φ Γ cx F alg x keys values rest = .ok a := by
  rw [trOneOfMaps.eq_def]
  simp only [left,right,Bind.bind,Except.bind,setElem,pure,Except.pure]
  cases h : (closedElems "maps" kt u.e : E (List (Tm Φ Γ kt))) with
  | error msg =>
    obtain ⟨a,done⟩ := resume Γ (fun _ _ => rfl) (by rw [mapEnv,h])
    simp only [done,STm.at,Tm.at?,↓reduceDIte,pure,Except.pure]
    exact ⟨_,rfl⟩
  | ok ks =>
    rw [mapEnv,h] at resume
    exact picks ⟨ks,h,rfl⟩ (closed ks h) resume

theorem mapsChild {u : Tm Φ Γ (.set kt)} {v : Tm Φ Γ (.set vt)}
    (left : tr k Φ Γ cx keys = .ok ⟨.set kt,u⟩)
    (right : tr k Φ Γ cx values = .ok ⟨.set vt,v⟩)
    (closed : ∀ ks : List (Tm Φ Γ kt), closedElems "maps" kt u.e = .ok ks →
      ClosedPicks Φ Γ cx k ks.length vt values) :
    MapsChild Φ Γ cx (k+1) alg x keys values (.map kt vt) := by
  intro body resume
  exact mapsAt left right closed (fun Δ ext _ => resume Δ ext)

/-- Annotation and argument checks precede the choice. The statement
suffix starts after the checked write, once for each possible extension
of the caller by pick temporaries. -/
theorem oneOf {name one : _root_.Surface.Ident} {path pat pos fn s : Span}
    {ann : Option _root_.Surface.TypeExpr} {arg : SExpr}
    (selected : BodyLimits.roots st = .ok rs) (id : one.text = "one_of")
    (reached : ActionReached rs (d+1) state before
      (.let_ (.mk (.path ⟨[name],path⟩) pat) ann
        (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none arg]) sp) s :: ss)
      tail after (k+1) Γ cx alg out)
    (children : BodyStmt.ActionLetChildren rs alg)
    (suffix : ∀ m Δ c, ActionReached rs (d+1) state m ss tail after k Δ c alg out →
      ∃ a, trBlockA (k+1) Φ Δ c F alg out ss tail = .ok a) :
    ∃ a, trBlockA (k+2) Φ Γ cx F alg out
      (.let_ (.mk (.path ⟨[name],path⟩) pat) ann
        (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none arg]) sp) s :: ss)
      tail = .ok a := by
  obtain ⟨m,head,_⟩ := BodyStmt.stepsCons reached.run
  obtain ⟨_,w,z,v,u,t,read,expr,set,write⟩ := BodyStmt.choiceRun id head
  have here := reached.site
  have draw : BodyStmt.Draw (.mk (.path ⟨[name],path⟩) pat)
      (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none arg]) sp) :=
    ⟨⟨_,_,_,rfl⟩,_,_,_,_,_,_,rfl,id⟩
  obtain ⟨σ,lay,owner,scope,term,maps⟩ := children.draw here id read expr set
  have frame := here.frame.afterCheck ((BodyStmt.annotationEffect read).trans
    (((BodyHistory.Pass.step d).exprAt _ _).run expr)) owner scope
  have key : Check.pathText ⟨[one],pos⟩ = "one_of" := by simp [Check.pathText,id]
  have seen := (here.path.scanned selected here.scan).draw key
  refine BodyStmt.stepDraw (σ := σ) id (here.choiceRead selected draw) ?_ ?_ ?_
  · intro other
    rcases seen with ⟨_,scan⟩ | ⟨l,r,eq,_⟩
    · exact term other scan
    · exact False.elim (other ⟨l,r,eq⟩)
  · intro l r pair
    rcases seen with ⟨other,_⟩ | ⟨_,_,eq,scan⟩
    · exact False.elim (other ⟨l,r,pair⟩)
    · refine maps l r pair ?_
      obtain ⟨_,_,_,_,_,_,rfl⟩ := pair
      obtain ⟨_,_,_,_,_,_,h⟩ := eq
      cases h
      exact scan
  · intro Δ ext
    have post := frame.afterChoice here.path.separate ext write (by rw [here.finalState]; exact lay)
    exact suffix m _ _ (choiceSuffix reached draw ext head ⟨here.finalState,post⟩)

variable {whole : List SBinder} {budget : Nat} {start : St} {result : History}
  {b : _root_.Surface.AnyBody}

/-- Translator half of a checked any prefix. The empty prefix starts at
the caller. A nonempty prefix records the same dispatch, domain and
writes as trAny, including the pick temporaries for a closed map. -/
inductive AnyPrefix (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (whole : List SBinder)
    (budget : Nat) : Nat → TyEnv → Cx → List SBinder → Prop where
  | start (sep : BodyStmt.Separate cx) : AnyPrefix Φ Γ cx whole budget budget Γ cx whole
  | ordinary {n Δ c p dom pos rest t σ x ls next}
      (prior : AnyPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest))
      (dispatch : mapsBinder (.mk p dom pos) = none)
      (domain : DomainChild n Φ Δ c p.sp dom t σ)
      (bind : bindPat (Φ := Φ) (n+1) c p t σ = .ok (x,ls,next))
      (ready : BodyStmt.Ready ls (Δ.extend x σ))
      (sep : BodyStmt.Separate next) :
      AnyPrefix Φ Γ cx whole budget n (BodyStmt.letEnv ls (Δ.extend x σ)) next rest
  | maps {n Δ c head rest x l r kt vt} {u : Tm Φ Δ (.set kt)} {v : Tm Φ Δ (.set vt)}
      (prior : AnyPrefix Φ Γ cx whole budget (n+1) Δ c (head :: rest))
      (dispatch : mapsBinder head = some (x,l,r))
      (left : tr n Φ Δ c l = .ok ⟨.set kt,u⟩)
      (right : tr n Φ Δ c r = .ok ⟨.set vt,v⟩)
      (closed : ∀ ks : List (Tm Φ Δ kt), closedElems "maps" kt u.e = .ok ks →
        ClosedPicks Φ Δ c n ks.length vt r)
      (preserve : Preserves c Δ (mapEnv c vt u)) :
      AnyPrefix Φ Γ cx whole budget n
        ((mapEnv c vt u).extend (c.name x) (.map kt vt)) (c.bind x) rest

theorem AnyPrefix.separate {n Δ c bs}
    (path : AnyPrefix Φ Γ cx whole budget n Δ c bs) : BodyStmt.Separate c := by
  induction path with
  | start sep => exact sep
  | ordinary _ _ _ _ _ sep _ => exact sep
  | maps _ _ _ _ _ _ ih => exact ih.bind _

/-- The pattern proof for an action also preserves the receiver and
source-name separation. A tuple must establish this for its own lets. -/
def AnyBinding (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (p : _root_.Surface.Pattern)
    (t : Check.Ty) (τ : Ty) (z : St) : Prop :=
  Binding n Φ Γ c p t τ z ∧
    ∀ x ls next, bindPat (Φ := Φ) n c p t τ = .ok (x,ls,next) → BodyStmt.Separate next

/-- Use the ordinary checkedName result at the actual prefix. This
also allows the new binding to shadow an older local of another type. -/
theorem anyNameBinding {x : _root_.Surface.Ident} {pos : Span} {t : Check.Ty}
    (sep : BodyStmt.Separate cx)
    (binding : Binding k Φ Γ cx (.mk (.path ⟨[x],pos⟩) sp) t τ after) :
    AnyBinding k Φ Γ cx (.mk (.path ⟨[x],pos⟩) sp) t τ after := by
  refine ⟨binding,?_⟩
  intro y ls next hit
  cases hit
  exact sep.bind x.text

/-- Maps binders dispatch before binderDom. Each child is requested
only at the frame and translator prefix reached from this caller. -/
def AnyChildren (rs : BodyLimits.RequestRoots st) (d : Nat) (start : St)
    (whole : List SBinder) (budget : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) : Prop :=
  ∀ s m a r p dom pos rest n Δ c,
    LocalBinders rs d start whole budget Δ cx s a (.mk p dom pos :: rest) (n+1) Φ Δ c →
    AnyPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest) →
    (bindersFrom d false a [.mk p dom pos]).run s = .ok (r,m) →
    match mapsBinder (.mk p dom pos) with
    | none => ∃ t σ, DomainChild n Φ Δ c p.sp dom t σ ∧ AnyBinding (n+1) Φ Δ c p t σ m
    | some (x,l,r) => ∃ (kt vt : Ty) (u : Tm Φ Δ (.set kt)) (v : Tm Φ Δ (.set vt)),
        tr n Φ Δ c l = .ok ⟨.set kt,u⟩ ∧ tr n Φ Δ c r = .ok ⟨.set vt,v⟩ ∧
        (∀ ks : List (Tm Φ Δ kt), closedElems "maps" kt u.e = .ok ks →
          ClosedPicks Φ Δ c n ks.length vt r) ∧
        (Preserves c Δ (mapEnv c vt u) →
          BodyStmt.Frame m ((mapEnv c vt u).extend (c.name x) (.map kt vt)) (c.bind x))

theorem anyBinders
    (run : (Check.bindersAt (d+1) whole false).run start = .ok (result,after))
    (initial : LocalBinders rs d start whole budget Γ cx start ([],[]) whole budget Φ Γ cx)
    (sep : BodyStmt.Separate cx)
    (children : AnyChildren rs d start whole budget Φ Γ cx)
    {z : St} {state : Check.Ty}
    (checked : match b with
      | .block v => (Check.stepBlockAt (d+1) v state).run after = .ok ((),z)
      | .arms es => (branches (d+1) state es).run after = .ok ((),z))
    (body : ∀ n Δ c, LocalBinders rs d start whole budget Δ cx after result [] n Φ Δ c →
      AnyPrefix Φ Γ cx whole budget n Δ c [] →
      match (generalizing := false) b with
      | .block (.mk xs e pos) =>
        (Check.stepBlockAt (d+1) (.mk xs e pos) state).run after = .ok ((),z) →
        ∃ a, trBlockA n Φ Δ c F alg out xs e = .ok a
      | .arms es => ∀ s m e, e ∈ es →
        (Check.stepBranchAt (d+1) e state).run s = .ok ((),m) →
        BodyLimits.SpanInjective st → BodyLimits.Declaration.Distinct st →
        ∃ a, trA n Φ Δ c F alg out e = .ok a) :
    ∃ a, trAny (budget+1) Φ Γ cx F alg out whole b = .ok a := by
  refine walkBinders run initial (fun n Δ c xs =>
    AnyPrefix Φ Γ cx whole budget n Δ c xs →
    ∃ a, trAny (n+1) Φ Δ c F alg out xs b = .ok a) ?_ ?_ (.start sep)
  · intro n Δ c here path
    have done := body n Δ c here path
    cases b with
    | block block =>
      obtain ⟨xs,e,pos⟩ := block
      obtain ⟨a,hit⟩ := done checked
      exact ⟨_,anyBlock pos hit⟩
    | arms es =>
      have eq := here.sameState
      subst st
      obtain ⟨as,_,hit⟩ := anyArms (cx := c) (alg := alg) (out := out)
        (Γ := Δ) (k := n) here.selected checked done
      exact ⟨alg.any as,hit⟩
  · intro s m a r p dom pos rest n Δ c here head _ ih path
    have child := children _ _ _ _ _ _ _ _ _ _ _ here path head
    rw [trAny.eq_def]
    cases hit : mapsBinder (.mk p dom pos) with
    | some args =>
      obtain ⟨x,l,y⟩ := args
      rw [hit] at child
      obtain ⟨kt,vt,u,w,left,right,closed,post⟩ := child
      obtain ⟨v,term⟩ := mapsAt (alg := alg) (x := x)
        (rest := fun Ω c' => trAny (n+1) Φ Ω c' F alg out rest b)
        left right closed (by
          intro Ω ext eq
          subst Ω
          exact ih _ _ (post ext) rfl rfl rfl (.maps path hit left right closed ext))
      simp only [hit,term]
      exact ⟨v,rfl⟩
    | none =>
      rw [hit] at child
      obtain ⟨_,σ,domain,⟨x,ls,next,bind,ready,frame,same,key,recs⟩,keep⟩ := child
      obtain ⟨_,_,read⟩ := domain.term
      obtain ⟨_,term⟩ := BodyStmt.wrapAction (alg := alg)
        (body := fun Ω => trAny (n+1) Φ Ω next F alg out rest b)
        ready (ih _ _ frame same key recs
          (.ordinary path hit domain bind ready (keep _ _ _ bind)))
      simp only [hit,read,Bind.bind,Except.bind,setElem,pure,Except.pure,STm.at,Tm.at?,
        ↓reduceDIte,Tm.cast,bind,term]
      exact ⟨_,rfl⟩

/-- Both alternatives use the action continuation at the reached tail.
The successful step fixes the body entry and the exact scope exit. -/
theorem anyStep
    (selected : BodyLimits.roots st = .ok rs)
    (here : ActionReached rs (d+2) state before [] (.mk (.any whole b) sp) after
      (budget+2) Γ cx alg out)
    (enough : whole.length ≤ budget)
    (recursive : ∀ x a r, (x,a,r) ∈ cx.recs → Φ x = some (a,r))
    (children : ∀ s, Check.enter.run before = .ok ((),s) →
      AnyChildren rs d s whole budget Φ Γ cx)
    (body : ∀ s a m z, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) whole false).run s = .ok (a,m) →
      Check.leave.run z = .ok ((),after) →
      ∀ σ, Front.lay st Front.layDepth state = some σ → BodyStmt.Handles Φ σ F alg out →
      ∀ n Δ c, LocalBinders rs d s whole budget Δ cx m a [] n Φ Δ c →
      AnyPrefix Φ Γ cx whole budget n Δ c [] →
      match (generalizing := false) b with
      | .block (.mk xs e pos) =>
        (Check.stepBlockAt (d+1) (.mk xs e pos) state).run m = .ok ((),z) →
        ∃ a, trBlockA n Φ Δ c F alg out xs e = .ok a
      | .arms es => ∀ u v e, e ∈ es →
        (Check.stepBranchAt (d+1) e state).run u = .ok ((),v) →
        BodyLimits.SpanInjective st → BodyLimits.Declaration.Distinct st →
        ∃ a, trA n Φ Δ c F alg out e = .ok a) :
    ∃ a, trBlockA (budget+3) Φ Γ cx F alg out [] (.mk (.any whole b) sp) = .ok a := by
  obtain ⟨s,a,m,z,enter,run,checked,leave⟩ := anyVisit here
  obtain ⟨σ,layout,handles⟩ := here.continuation
  have initial := LocalBinders.enter (d := d) selected here.site.scan here.site.frame
    here.site.finalState recursive enough enter
  rw [trBlockA.eq_def]
  change ∃ a, trA (budget+2) Φ Γ cx F alg out (.mk (.any whole b) sp) = .ok a
  rw [trA.eq_def]
  exact anyBinders (b := b) (state := state) (z := z) run initial here.site.path.separate
    (children s enter) checked (body s a m z enter run leave σ layout handles)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
