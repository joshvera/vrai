import Pipeline.Surface.Tr.Whole.Records.BodyQuantSets
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardLookups

/-! F0019, #440. Single-name and tuple map keys. The tuple projections
in the second mapOf scope never dispatch a tuple pattern or enumerate
a domain. The single-name case uses one scope and domainWantAt. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k : Nat}
  {kt vt : Ty} {before after : St}

variable {value : SExpr} {names : List String} {cs : List Check.Ty}
  {ts : List Ty} {base : Cx}

/-- The loop inside mapOfAt, before its continuation reads the value. -/
def keyWrites (pairs : List (String × Check.Ty)) : Check.M Unit :=
  forIn pairs () fun pair _ => do
    Check.bind pair.1 pair.2
    pure (.yield ())

private theorem keyCons {x : String} {t : Check.Ty}
    (run : (keyWrites ((x :: names).zip (t :: cs))).run before = .ok ((),after)) :
    ∃ s, (Check.bind x t).run before = .ok ((),s) ∧
      (keyWrites (names.zip cs)).run s = .ok ((),after) := by
  have eq : keyWrites ((x :: names).zip (t :: cs)) =
      (Check.bind x t >>= fun _ => keyWrites (names.zip cs)) := by
    simp only [keyWrites,List.zip_cons_cons,List.forIn_cons,bind_assoc,pure_bind] <;> rfl
  rw [eq] at run
  obtain ⟨_,s,head,tail⟩ := BodyHistory.bindRun run
  exact ⟨s,head,tail⟩

/-- Exact trBinds prefix. The alias is installed in the caller's
deeper scope, then each projection extends that same context and
environment with the field at its actual index. -/
inductive KeyPrefix (Γ : TyEnv) (base : Cx) (ts : List Ty) (whole : List String) :
    Nat → List String → TyEnv → Cx → Prop where
  | start : KeyPrefix Γ base ts whole 0 whole
      (Γ.extend (base.temp "mapKey") (Front.tupTy ts))
      (base.deeper.bindVar BindingOrigin.key.name (base.temp "mapKey"))
  | field {i x rest Δ c σ}
      (prior : KeyPrefix Γ base ts whole i (x :: rest) Δ c)
      (item : ts[i]? = some σ) :
      KeyPrefix Γ base ts whole (i+1) rest (Δ.extend (c.name x) σ) (c.bind x)

theorem KeyPrefix.consts {i whole Δ c} (path : KeyPrefix Γ base ts whole i names Δ c) :
    c.consts = base.consts := by
  induction path with
  | start => rfl
  | field _ _ ih => exact ih

theorem KeyPrefix.spare {i whole Δ c} (path : KeyPrefix Γ base ts whole i names Δ c)
    (space : BodyStmt.Spare base) : BodyStmt.Spare c := by
  induction path with
  | start =>
    intro role hr j le
    obtain ⟨receiver,locals⟩ := space.deeper role hr j le
    refine ⟨receiver,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with eq | old
    · have same : BodyStmt.slot base "mapKey" base.tempDepth = BodyStmt.slot base role j :=
        congrArg Prod.snd eq.symm
      have first := congrArg (fun v : String => v.toList[1]?) same
      rcases hr with rfl | rfl <;>
        simp only [BodyStmt.slot,generated,String.toList_append] at first <;> cases first
    · exact locals x old
  | field _ _ ih => exact ih.bind _

/-- The layout list must be the one read for this key. Only the end
of its ordered projection path can request the value child. -/
def KeyValue (k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (base : Cx)
    (cs : List Check.Ty) (names : List String) (after : St) (kt vt : Ty) (value : SExpr) : Prop :=
  ∀ ts, kt = Front.tupTy ts → cs.mapM base.lay = .ok ts →
    ∀ Δ c, KeyPrefix Γ base ts names names.length [] Δ c →
      BodyStmt.Frame after Δ c → BodyStmt.Separate c →
      Δ (base.temp "mapKey") = some kt → ∃ u, trAt k Φ Δ c vt value = .ok u

/-- Consume one actual checker write for each projected field. A source
name can overwrite a prior source name but cannot overwrite mapKey.
The empty list still spends one dispatch before the value. -/
theorem keyFields {i : Nat} {outer : TyEnv} {whole : List String}
    (path : KeyPrefix outer base ts whole i names Γ cx)
    (frame : BodyStmt.Frame before Γ cx) (sep : BodyStmt.Separate cx)
    (read : Γ (base.temp "mapKey") = some (Front.tupTy ts))
    (arity : names.length = cs.length)
    (layout : ∀ j t, cs[j]? = some t →
      ∃ σ, ts[i+j]? = some σ ∧ Front.lay cx.st Front.layDepth t = some σ)
    (run : (keyWrites (names.zip cs)).run before = .ok ((),after))
    (child : ∀ Δ c, KeyPrefix outer base ts whole (i+names.length) [] Δ c →
      BodyStmt.Frame after Δ c → BodyStmt.Separate c →
      Δ (base.temp "mapKey") = some (Front.tupTy ts) →
      ∃ u, trAt k Φ Δ c vt value = .ok u) :
    ∃ u, trBinds (k+names.length+1) Φ Γ cx vt ts (base.temp "mapKey")
      ((names.zipIdx i).map fun (x,j) => (j,x)) value = .ok u := by
  induction names generalizing i cs before Γ cx with
  | nil =>
    cases cs with
    | cons => contradiction
    | nil =>
      cases run
      rw [List.length_nil,List.zipIdx_nil,List.map_nil,trBinds.eq_def]
      exact child Γ cx path frame sep read
  | cons x names ih =>
    cases cs with
    | nil => contradiction
    | cons t cs =>
      obtain ⟨s,write,rest⟩ := keyCons run
      obtain ⟨σ,item,lay⟩ := layout 0 t rfl
      obtain ⟨pv,hit⟩ := BodyStmt.Guard.variableRead (Φ := Φ) read
      obtain ⟨field,project⟩ := BodyExpr.fieldAt (i := i) item pv
      have post := frame.afterChoice (Δ := Γ) sep (fun _ _ => rfl) write lay
      have kept : Γ.extend (cx.name x) σ (base.temp "mapKey") = some (Front.tupTy ts) := by
        rw [TyEnv.extend,ite_eq_right (Cx.temp_ne_name base cx "mapKey" x),read]
      obtain ⟨u,tail⟩ := ih (i := i+1) (.field path item) post (sep.bind x) kept (Nat.succ.inj arity)
        (by
          intro j a pos
          rw [show i+1+j = i+(j+1) by omega]
          exact layout (j+1) a pos) rest (by
          rw [show i+1+names.length = i+(x :: names).length by rw [List.length_cons]; omega]
          exact child)
      rw [List.length_cons,List.zipIdx_cons,List.map_cons,trBinds.eq_def]
      simp only [Nat.add_succ,hit,project,tail,Bind.bind,Except.bind,pure,Except.pure]
      exact ⟨_,rfl⟩

/-- The checker slot is an alias of the key temporary. It is installed
even if a later source component is itself spelled "(key)". -/
theorem keyFrame {t : Check.Ty}
    (frame : BodyStmt.Frame before Γ cx) (sep : BodyStmt.Separate cx)
    (free : cx.temp "mapKey" ∉ cx.live)
    (write : (Check.bind "(key)" t).run before = .ok ((),after))
    (layout : Front.lay cx.st Front.layDepth t = some kt) :
    BodyStmt.Frame after (Γ.extend (cx.temp "mapKey") kt)
        (cx.deeper.bindVar BindingOrigin.key.name (cx.temp "mapKey")) ∧
      BodyStmt.Separate (cx.deeper.bindVar BindingOrigin.key.name (cx.temp "mapKey")) := by
  cases write
  refine ⟨⟨frame.unit,frame.owner,frame.active,frame.recording,?_⟩,sep.1,?_⟩
  · refine BodyStmt.writeScope (Γ := Γ) (c := cx.deeper) (w := ⟨.key,t,.none⟩)
      ⟨frame.scope.receiver,frame.scope.visible⟩ rfl layout (by simp [TyEnv.extend]) ?_ ?_
    · intro y receiver
      have ne : y ≠ cx.temp "mapKey" := by
        intro eq
        apply free
        change cx.self = some y at receiver
        simp [Cx.live,receiver,eq]
      simp [TyEnv.extend,ne]
    · intro name y _ hit
      have ne : y ≠ cx.temp "mapKey" := by
        intro eq
        apply free
        obtain ⟨_,_,h,_⟩ := List.lookup_eq_some_iff.mp hit
        have mem : (name,y) ∈ cx.locals := by
          change (name,y) ∈ cx.deeper.locals
          simp [h]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,eq⟩))
      simp [TyEnv.extend,ne]
  · intro y x hit
    rcases List.mem_cons.mp hit with eq | old
    · exact False.elim (Cx.temp_ne_name cx cx "mapKey" x (Prod.mk.inj eq).2.symm)
    · exact sep.2 _ _ old

theorem keyBody
    (frame : BodyStmt.Frame before Γ cx) (sep : BodyStmt.Separate cx)
    (free : cx.temp "mapKey" ∉ cx.live)
    (arity : names.length = cs.length)
    (layout : Front.lay cx.st Front.layDepth (.tuple cs) = some kt)
    {m : St} (write : (Check.bind "(key)" (.tuple cs)).run before = .ok ((),m))
    (run : (keyWrites (names.zip cs)).run m = .ok ((),after))
    (child : KeyValue k Φ Γ cx cs names after kt vt value) :
    ∃ ts u, kt = Front.tupTy ts ∧ cs.mapM cx.lay = .ok ts ∧
      trBinds (k+names.length+1) Φ (Γ.extend (cx.temp "mapKey") kt)
        (cx.deeper.bindVar BindingOrigin.key.name (cx.temp "mapKey")) vt ts (cx.temp "mapKey")
        (names.zipIdx.map fun (x,j) => (j,x)) value = .ok u := by
  obtain ⟨ts,rfl,mapped,fields⟩ := BodyStmt.Guard.tupleLayout (a := cx) layout
  obtain ⟨post,sep'⟩ := keyFrame frame sep free write layout
  obtain ⟨u,hit⟩ := keyFields (outer := Γ) (base := cx) (whole := names) (i := 0)
    (ts := ts) .start post sep'
    (by simp [TyEnv.extend]) arity (by
      intro j t item
      rw [Nat.zero_add]
      exact fields j t item) run (by
      rw [Nat.zero_add]
      exact child ts rfl mapped)
  exact ⟨ts,u,rfl,mapped,hit⟩

variable {x y : _root_.Surface.Ident} {path key keyPath pos binder sp : Span}
  {dom : _root_.Surface.Domain} {want : Option Check.Ty} {raw : Check.V} {d : Nat}

def mapWants (want : Option Check.Ty) : Option Check.Ty × Option Check.Ty :=
  match want with | some (.map a b) => (some a,some b) | _ => (none,none)

/-- The singleton path bypasses bindersAt. In particular the domain
receives the expected key type before recording the binder. -/
theorem mapNameRun (matchKey : y.text = x.text)
    (run : (Check.exprBodyAt (d+2) (.mk (.mapOf (.mk (.path ⟨[y],keyPath⟩) key) value
      [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder]) sp) want).run before = .ok (raw,after)) :
    ∃ s t b m u a z, Check.enter.run before = .ok ((),s) ∧
      (Check.domainWantAt d dom (mapWants want).1).run s = .ok (t,b) ∧
      (Check.notePat pos t).run b = .ok ((),m) ∧
      (Check.bind x.text t).run m = .ok ((),u) ∧
      (Check.exprAt d value (mapWants want).2).run u = .ok (a,z) ∧
      raw.ty = .map t a.ty ∧ Check.leave.run z = .ok ((),after) := by
  have expand : Check.exprBodyAt (d+2) (.mk (.mapOf (.mk (.path ⟨[y],keyPath⟩) key) value
      [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder]) sp) want = (do
        let (kw,vw) := mapWants want
        Check.scope do
          let t ← Check.domainWantAt d dom kw
          Check.notePat pos t
          Check.bind x.text t
          let v ← Check.exprAt d value vw
          return { ty := .map t v.ty }) := by
    rw [Check.exprBodyAt.eq_def]
    change Check.mapOfAt (d+1) (.mk (.path ⟨[y],keyPath⟩) key) value
      [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] want sp = _
    rw [Check.mapOfAt.eq_def]
    have lhs : Check.pathText ⟨[y],keyPath⟩ = x.text := by simp [Check.pathText,matchKey]
    have rhs : Check.pathText ⟨[x],path⟩ = x.text := by simp [Check.pathText]
    simp [mapWants,_root_.Surface.Expr.k,lhs,rhs] <;> rfl
  rw [expand] at run
  cases pair : mapWants want with
  | mk kw vw =>
    rw [pair] at run
    try dsimp only at run
    obtain ⟨s,z,enter,inside,leave⟩ := BodyHistory.scopeRun run
    obtain ⟨t,b,check,tail⟩ := BodyHistory.bindRun inside
    obtain ⟨_,m,note,tail⟩ := BodyHistory.bindRun tail
    obtain ⟨_,u,write,tail⟩ := BodyHistory.bindRun tail
    obtain ⟨a,w,body,done⟩ := BodyHistory.bindRun tail
    cases done
    exact ⟨s,t,b,m,u,a,_,enter,check,note,write,body,rfl,leave⟩

/-- The post-frame follows from the checked key write. The only
pattern lookup is the observation in DomainChild. Its stored type
is used by type domains. Value domains use the checked key layout. -/
theorem checkedMapName {st z : St} {rs : BodyLimits.RequestRoots st} {v : Check.V} {τ : Ty}
    (here : BodyExpr.BodyUse rs (d+2) before
      (.mk (.mapOf (.mk (.path ⟨[y],keyPath⟩) key) value
        [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder]) sp) want raw after v z (k+2) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.tyAt sp = .ok τ)
    (matchKey : y.text = x.text) (sep : BodyStmt.Separate cx)
    (domain : ∀ s t b m σ, Check.enter.run before = .ok ((),s) →
      (Check.domainWantAt d dom (mapWants want).1).run s = .ok (t,b) →
      (Check.notePat pos t).run b = .ok ((),m) →
      Front.lay st Front.layDepth t = some σ →
      BodyStmt.Frame m Γ cx ∧ ∃ stored, DomainChild k Φ Γ cx pos dom stored σ)
    (child : ∀ s t b m u a w σ ξ, Check.enter.run before = .ok ((),s) →
      (Check.domainWantAt d dom (mapWants want).1).run s = .ok (t,b) →
      (Check.notePat pos t).run b = .ok ((),m) → (Check.bind x.text t).run m = .ok ((),u) →
      (Check.exprAt d value (mapWants want).2).run u = .ok (a,w) →
      Check.leave.run w = .ok ((),after) →
      Front.lay st Front.layDepth t = some σ → Front.lay st Front.layDepth a.ty = some ξ →
      BodyStmt.Frame u (Γ.extend (cx.name x.text) σ) (cx.bind x.text) →
      BodyStmt.Separate (cx.bind x.text) →
      ∃ r, trAt (k+1) Φ (Γ.extend (cx.name x.text) σ) (cx.bind x.text) ξ value = .ok r) :
    BodyExpr.Ready (k+2) Φ Γ cx (.mk (.mapOf (.mk (.path ⟨[y],keyPath⟩) key) value
      [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder]) sp) τ := by
  obtain ⟨s,t,b,m,u,a,w,enter,check,note,write,body,result,leave⟩ := mapNameRun matchKey here.finish.body
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  rw [result] at layout
  obtain ⟨σ,ξ,rfl,keyTy,valTy⟩ := mapLayout layout
  obtain ⟨frame,_,term⟩ := domain s t b m σ enter check note keyTy
  have post := frame.afterChoice (Δ := Γ) sep (fun _ _ => rfl) write
    (show Front.lay cx.st Front.layDepth t = some σ by rw [here.finalState]; exact keyTy)
  exact mapOfName plain read matchKey term
    (child s t b m u a w σ ξ enter check note write body leave keyTy valTy post (sep.bind x.text))

/-- A successful source scan loses no entries when the translator
extracts names with filterMap. Order and repeated names are preserved. -/
private theorem allNames {α : Type} {xs : List α} {f : α → Option String}
    (ok : xs.mapM f = some names) :
    xs.filterMap f = names ∧ names.length = xs.length := by
  induction xs generalizing names with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,rest,done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    obtain ⟨same,len⟩ := ih rest
    simp [head,same,len]

def mapBinderName : SBinder → Option String := fun
  | .mk (.mk (.path ⟨[x],_⟩) _) _ _ => some x.text
  | _ => none

def mapKeyName : SExpr → Option String := fun
  | .mk (.path ⟨[x],_⟩) _ => some x.text
  | _ => none

/-- The mapKey check establishes the full ordered lists, with equal
arity on the two sides and at least two entries for a tuple. -/
theorem tupleNames {keys : List SExpr} {bs : List SBinder}
    (check : BodyLimits.keyMatches (.mk (.tuple keys) key) bs = true) :
    keys.filterMap mapKeyName = bs.filterMap mapBinderName ∧
    (bs.filterMap mapBinderName).length = bs.length ∧ keys.length = bs.length ∧
    2 ≤ (bs.filterMap mapBinderName).length := by
  let getBinder : SBinder → Option String := fun (.mk p _ _) => BodyLimits.simple p
  let getKey : SExpr → Option String := fun e => match e.k with
    | .path ⟨[x],_⟩ => some x.text
    | _ => none
  have binderEq : getBinder = mapBinderName := by
    funext b
    obtain ⟨⟨kind,pos⟩,dom,span⟩ := b
    cases kind with
    | path p =>
      obtain ⟨xs,s⟩ := p
      cases xs with
      | nil => rfl
      | cons _ ys => cases ys <;> rfl
    | _ => rfl
  have keyEq : getKey = mapKeyName := by
    funext e
    obtain ⟨kind,pos⟩ := e
    cases kind with
    | path p =>
      obtain ⟨xs,s⟩ := p
      cases xs with
      | nil => rfl
      | cons _ ys => cases ys <;> rfl
    | _ => rfl
  unfold BodyLimits.keyMatches at check
  cases hit : bs.mapM getBinder with
  | none => erw [hit] at check; contradiction
  | some ns =>
    erw [hit] at check
    change (decide (ns.length ≥ 2) && (keys.mapM getKey == some ns)) = true at check
    rw [binderEq] at hit
    simp only [keyEq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at check
    obtain ⟨many,keyRead⟩ := check
    obtain ⟨left,len⟩ := allNames hit
    obtain ⟨right,arity⟩ := allNames keyRead
    rw [left,right]
    exact ⟨rfl,len,arity.symm.trans len,many⟩

private theorem itemCount {s z : St} {es : List SExpr} {ws : List (Option Check.Ty)}
    {vs : List Check.V} (items : BodyExpr.Items d s es ws z vs) : es.length = vs.length := by
  induction items with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- The unannotated key visit fixes the arity. Thus zipping the names
and projected types in the second scope cannot truncate either side. -/
theorem keyArity {s z : St} {keys : List SExpr} {v : Check.V}
    (run : (Check.exprAt d (.mk (.tuple keys) key) none).run s = .ok (v,z))
    (shape : v.ty = .tuple cs) : keys.length = cs.length := by
  obtain ⟨i,a,m,_,trace⟩ := BodyExpr.traceExpr run
  have result : v = a := trace.resultEq
  rw [result] at shape
  cases i with
  | zero =>
    have bad := trace.body
    rw [Check.exprBodyAt.eq_def] at bad
    contradiction
  | succ i =>
    obtain ⟨vs,items,ty⟩ := BodyExpr.tupleRun trace.body
    rw [ty] at shape
    cases shape
    rw [List.length_map]
    exact itemCount items

private def checkedKeyName : SExpr → Option String := fun e =>
  match e.k with
  | .path p => if p.segments.length == 1 then some (Check.pathText p) else none
  | _ => none

private theorem checkedKeyEq : checkedKeyName = mapKeyName := by
  funext e
  obtain ⟨kind,pos⟩ := e
  cases kind with
  | path p =>
    obtain ⟨xs,span⟩ := p
    cases xs with
    | nil => rfl
    | cons x tail =>
      cases tail with
      | nil => simp [checkedKeyName,_root_.Surface.Expr.k,Check.pathText,mapKeyName]
      | cons => rfl
  | _ => rfl

/-- The first scope forms the set of keys. Its exit is the pre-state
of the second scope's alias write. The ordered names come from the
successful checker read and the scan fixes their target positions. -/
theorem tupleMapRun {keys : List SExpr} {bs : List SBinder}
    (check : BodyLimits.keyMatches (.mk (.tuple keys) key) bs = true)
    (run : (Check.exprBodyAt (d+2) (.mk (.mapOf (.mk (.tuple keys) key) value bs) sp)
      want).run before = .ok (raw,after)) :
    ∃ s u r m a z w cs j l v y,
      Check.enter.run before = .ok ((),s) ∧ Check.enter.run s = .ok ((),u) ∧
      (Check.bindersAt d bs false).run u = .ok (r,m) ∧
      (Check.exprAt d (.mk (.tuple keys) key) none).run m = .ok (a,z) ∧
      a.ty = .tuple cs ∧ cs.length = bs.length ∧ Check.leave.run z = .ok ((),w) ∧
      (Check.bind "(key)" (.tuple cs)).run w = .ok ((),j) ∧
      (keyWrites ((bs.filterMap mapBinderName).zip cs)).run j = .ok ((),l) ∧
      (Check.exprAt d value (mapWants want).2).run l = .ok (v,y) ∧
      raw.ty = .map (.tuple cs) v.ty ∧ Check.leave.run y = .ok ((),after) := by
  obtain ⟨names,len,align,many⟩ := tupleNames check
  obtain ⟨b,c,rest,rfl⟩ : ∃ b c rest, bs = b :: c :: rest := by
    have le : 2 ≤ bs.length := by omega
    cases bs with
    | nil => simp at le
    | cons b rest =>
      cases rest with
      | nil => simp at le
      | cons c tail => exact ⟨b,c,tail,rfl⟩
  rw [Check.exprBodyAt.eq_def] at run
  change (Check.mapOfAt (d+1) (.mk (.tuple keys) key) value (b :: c :: rest)
    want sp).run before = .ok (raw,after) at run
  rw [Check.mapOfAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  let bound := (b :: c :: rest).flatMap fun (.mk p _ _) => Check.patternNames p
  cases found : (keys.mapM checkedKeyName).filter (· == bound) with
  | none =>
    erw [found] at run
    try dsimp only at run
    contradiction
  | some ns =>
    have order := (allNames (Option.filter_eq_some_iff.mp found).1).1
    rw [checkedKeyEq,names] at order
    subst ns
    erw [found] at run
    try dsimp only at run
    obtain ⟨s,y,enter,outer,leave⟩ := BodyHistory.scopeRun run
    obtain ⟨t,w,scope,tail⟩ := BodyHistory.bindRun outer
    obtain ⟨u,z,inner,both,exit⟩ := BodyHistory.scopeRun scope
    obtain ⟨r,m,binders,more⟩ := BodyHistory.bindRun both
    obtain ⟨a,z',read,done⟩ := BodyHistory.bindRun more
    cases done
    cases shape : a.ty <;> simp only [shape,Check.tupleTys?] at tail <;> try contradiction
    rename_i cs
    have count := (keyArity read shape).symm.trans align
    obtain ⟨_,j,write,tail⟩ := BodyHistory.bindRun tail
    obtain ⟨⟨⟩,l,fields,tail⟩ := BodyHistory.bindRun tail
    obtain ⟨v,o,project,ret⟩ := BodyHistory.bindRun tail
    cases ret
    exact ⟨s,u,r,m,a,_,w,cs,j,l,v,_,enter,inner,binders,read,shape,count,exit,write,fields,
      project,rfl,leave⟩

/-- Tuple map keys reuse the union of checked keys and the second
scope's ordered projections. The scanner fixes the dispatch, the
binder order and the number of value-scope writes. -/
theorem tupleMap {bs : List SBinder} {keys : List SExpr} {m : St}
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.tyAt sp = .ok (.map kt vt))
    (check : BodyLimits.keyMatches (.mk (.tuple keys) key) bs = true)
    (keyRead : cx.checkTy key = .ok (.tuple cs))
    (frame : BodyStmt.Frame before Γ cx) (sep : BodyStmt.Separate cx)
    (free : cx.temp "mapKey" ∉ cx.live)
    (arity : bs.length = cs.length)
    (layout : Front.lay cx.st Front.layDepth (.tuple cs) = some kt)
    (write : (Check.bind "(key)" (.tuple cs)).run before = .ok ((),m))
    (run : (keyWrites ((bs.filterMap mapBinderName).zip cs)).run m = .ok ((),after))
    (domain : ∃ t, trUnion (k+bs.length+1) Φ Γ cx kt bs (.mk (.tuple keys) key) none = .ok t)
    (child : KeyValue k Φ Γ cx cs (bs.filterMap mapBinderName) after kt vt value) :
    BodyExpr.Ready (k+bs.length+2) Φ Γ cx
      (.mk (.mapOf (.mk (.tuple keys) key) value bs) sp) (.map kt vt) := by
  obtain ⟨same,len,_,many⟩ := tupleNames check
  obtain ⟨ts,u,rfl,fields,body⟩ := keyBody frame sep free (len.trans arity) layout write run child
  rw [len] at body
  obtain ⟨t,term⟩ := domain
  apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
  rw [tr,plain]
  have large : ¬ bs.length < 2 := by omega
  simp only [read,_root_.Surface.Expr.sp,keyRead,fields,term,Bind.bind,Except.bind,
    pure,Except.pure,Tm.at?,↓reduceDIte,Tm.cast]
  erw [same,len,body]
  simp [large]
  split
  · exact ⟨_,rfl⟩
  · rename_i mismatch
    exact False.elim (mismatch rfl)

/-- The final value scan excludes truncated subtraction. Here n is
the allowance after entering the map, shared by trUnion and trBinds. -/
theorem tupleBudget {n : Nat} (bs : List SBinder)
    (scan : BodyLimits.AtTypeScan d cx (n-bs.length-1) value) :
    ∃ k, 0 < k ∧ n+1 = k+bs.length+2 ∧ n-bs.length = k+1 ∧ n-bs.length-1 = k := by
  have paid : n-bs.length-1 ≠ 0 := by
    intro low
    rw [low] at scan
    unfold BodyLimits.AtTypeScan at scan
    cases scan
  exact ⟨n-bs.length-1,by omega,by omega,by omega,rfl⟩

/-- The tuple projection sees the binder locals. Leaving that scope
restores exactly the lexical frame that receives the key alias.
The projection's recording tables may have changed. -/
theorem keyScope {s u m z out : St} {r : History} {a : Check.V} {bs : List SBinder}
    {e : SExpr} {w : Option Check.Ty}
    (entry : Check.enter.run s = .ok ((),u))
    (binders : (Check.bindersAt d bs false).run u = .ok (r,m))
    (value : (Check.exprAt d e w).run m = .ok (a,z))
    (leave : Check.leave.run z = .ok ((),out)) :
    BodyStmt.Guard.Lexical s out := by
  cases entry
  cases leave
  have lex := (BodyExpr.Lexical.step d).bindersAt bs false _ ⟨rfl,rfl⟩ binders
  have eff := ((BodyHistory.Pass.step d).bindersAt bs false).run (b := true) binders
  obtain ⟨body,unit,owner,record,_⟩ := BodyExpr.exprPreserves value
  have outer : { z.body with scopes := z.body.scopes.tail } = s.body := by
    rw [body]
    exact lex.1
  exact ⟨owner.trans lex.owner,unit.trans eff.cur,record.trans eff.record,
    congrArg Check.Body.hasSelf outer,congrArg Check.Body.selfTy outer,
    congrArg Check.Body.scopes outer⟩

/-- Both scopes come from one reached map. The last union binder
passes its remaining fuel directly to the key. The value spends one
more unit on the empty trBinds suffix after all the field writes. -/
theorem checkedTupleMap {st z : St} {rs : BodyLimits.RequestRoots st} {v : Check.V} {τ : Ty}
    {keys : List SExpr} {bs : List SBinder}
    (here : BodyExpr.BodyUse rs (d+3) before
      (.mk (.mapOf (.mk (.tuple keys) key) value bs) sp)
      want raw after v z (k+bs.length+2) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.tyAt sp = .ok τ)
    (check : BodyLimits.keyMatches (.mk (.tuple keys) key) bs = true)
    (active : cx.active = [cx.key]) (sep : BodyStmt.Separate cx)
    (free : cx.temp "mapKey" ∉ cx.live)
    (recursive : ∀ x a r, (x,a,r) ∈ cx.recs → Φ x = some (a,r))
    (children : ∀ s u r m a z' w cs j l b y σ ξ,
      Check.enter.run before = .ok ((),s) → Check.enter.run s = .ok ((),u) →
      (Check.bindersAt (d+1) bs false).run u = .ok (r,m) →
      (Check.exprAt (d+1) (.mk (.tuple keys) key) none).run m = .ok (a,z') →
      a.ty = .tuple cs → Check.leave.run z' = .ok ((),w) →
      (Check.bind "(key)" (.tuple cs)).run w = .ok ((),j) →
      (keyWrites ((bs.filterMap mapBinderName).zip cs)).run j = .ok ((),l) →
      (Check.exprAt (d+1) value (mapWants want).2).run l = .ok (b,y) →
      Check.leave.run y = .ok ((),after) →
      Front.lay st Front.layDepth (.tuple cs) = some σ →
      Front.lay st Front.layDepth b.ty = some ξ →
      cx.checkTy key = .ok (.tuple cs) ∧
      UnionChildren rs d u bs (k+bs.length) Φ Γ cx ∧
      (∀ Δ c, LocalBinders rs d u bs (k+bs.length) Δ cx m r [] k Φ Δ c →
        UnionPrefix Φ Γ cx bs (k+bs.length) k Δ c [] →
        ∃ t, trAt (k+1) Φ Δ c σ (.mk (.tuple keys) key) = .ok t) ∧
      KeyValue k Φ Γ cx cs (bs.filterMap mapBinderName) l σ ξ value) :
    BodyExpr.Ready (k+bs.length+2) Φ Γ cx
      (.mk (.mapOf (.mk (.tuple keys) key) value bs) sp) τ := by
  obtain ⟨s,u,r,m,a,z',w,cs,j,l,b,y,enter,inner,run,visit,shape,count,exit,slot,fields,
    body,result,leave⟩ := tupleMapRun (d := d+1) check here.finish.body
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  rw [result] at layout
  obtain ⟨σ,ξ,rfl,keyTy,valTy⟩ := mapLayout layout
  have restore := keyScope inner run visit exit
  obtain ⟨keyRead,domains,project,child⟩ := children s u r m a z' w cs j l b y σ ξ
    enter inner run visit shape exit slot fields body leave keyTy valTy
  have outer : BodyStmt.Frame s Γ cx := by
    cases enter
    exact ⟨here.unit,here.owner,active,here.recording,here.scope.receiver,here.scope.visible⟩
  have initial := LocalBinders.enter (d := d) (whole := bs) here.selected here.scan outer
    here.finalState recursive (Nat.le_add_left bs.length k) inner
  have built := unionBinders (τ := σ) (value := .mk (.tuple keys) key) (filter := none)
    run initial sep domains (by
      intro n Δ c reached path
      obtain ⟨prior,eq,_,fuel⟩ := reached.prefixRun
      rw [List.append_nil] at eq
      rw [← eq] at fuel
      have same : n = k := Nat.add_right_cancel fuel
      subst n
      refine ⟨?_,project Δ c reached path⟩
      intro f absent
      cases absent)
  refine tupleMap plain read check keyRead (restore.frame outer) sep free count.symm
    (by rw [here.finalState]; exact keyTy) slot fields ?_ child
  cases bs with
  | nil =>
    have many := (tupleNames check).2.2.2
    simp at many
  | cons => exact built

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
