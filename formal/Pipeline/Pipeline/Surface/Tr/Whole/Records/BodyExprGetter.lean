import Pipeline.Surface.Tr.Whole.Records.BodyStmtSignatures
import Pipeline.Surface.Tr.Whole.Records.BodyExprGetterOwner
import Pipeline.Surface.Tr.Whole.Records.BodyExprReplay
import Pipeline.Surface.Tr.Whole.Records.BodyExprInline
import Pipeline.Surface.Tr.Whole.Records.BodyInvoke
import Pipeline.Surface.Tr.Whole.Records.BodyExprConstantReplay
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFields
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScanCases

/-! F0012, #440. Reconcile the field-name recording used by the
scanner with the qualified getter key computed by translation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory

variable {st a b z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d n : Nat} {x : SExpr} {w : Option Check.Ty} {y v : V} {s : Span}
  {f : Ident} {key : String} {id : Nat} {fs : List Check.Field}

/-- The lookup and its result type belong to the receiver's
post-state. The field write and the enclosing checks preserve both
the derived row and the registered callable in the selected model. -/
theorem getterKey {g model ty}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (finalState : c.st = st)
    (later : Pass.During a st)
    (lookup : (Check.derivedField id f.text).run a = .ok (some (key,ty),a)) :
    c.derivedKey (.def_ id) f.text = some key ∧
      ∃ ps, c.st.callables.get? key = some (.fn ps ty) := by
  obtain ⟨history⟩ := checkedHistory checked
  have mem := later.getters.keep (Pass.derivedFieldRow lookup)
  obtain ⟨name,slot,keyEq⟩ := BodyStmt.methodKeys history selected _ _ _ _ mem
  obtain ⟨row,decl,rfl⟩ := Option.map_eq_some_iff.mp slot
  have any : (st.derived.any fun (i,n,_) => i == id && n == f.text) = true :=
    List.any_eq_true.mpr ⟨_,mem,by simp⟩
  constructor
  · simp [Cx.derivedKey,finalState,any,decl,keyEq]
  rw [finalState]
  exact later.derivedField history (BodyLimits.roots_distinctDeclarations selected) lookup

theorem VisitPath.getter
    (path : ValuePath rs c (d+3) b (.mk (.field x f) s) w (n+1))
    (selected : BodyLimits.roots st = .ok rs) (finalState : c.st = st)
    (scan : ScanTrace rs c)
    (run : (Check.exprBodyAt (d+1) (.mk (.field x f) s) w).run b = .ok (v,z))
    (child : (Check.exprAt d x none).run b = .ok (y,a))
    (ty : y.ty = .def_ id) (kind : a.types[id]!.kind = .struct fs)
    (miss : fs.find? (·.name == f.text) = none)
    (lookup : (Check.derivedField id f.text).run a = .ok (some (key,v.ty),a))
    (note : (Check.noteRes f.span (.fn key)).run a = .ok ((),z)) :
    c.resAtRec c.unit f.span = some (.fn key) ∧
      c.derivedKey (.def_ id) f.text = some key ∧
      ∃ ps, c.st.callables.get? key = some (.fn ps v.ty) := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  have record := fieldOwner selected finalState scan path run child ty kind
  simp only [miss,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at record
  have post := ((Pass.Safe.noteRes _ _).progress (b := true) note).during
  exact ⟨record.read (path.bodyRecording selected run) note,
    getterKey checked selected finalState (post.trans (path.afterExit selected run)) lookup⟩

/-- The receiver's type survives even before choosing the translation
branch. Only the enclosing field needs to be a value visit. -/
theorem VisitPath.fieldBase
    (path : ValuePath rs c (d+3) b (.mk (.field x f) s) w (n+1))
    (selected : BodyLimits.roots st = .ok rs)
    (child : (Check.exprAt d x none).run b = .ok (y,a)) :
    c.tyAtRec c.unit x.sp = some y.ty := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨history⟩ := checkedHistory checked
  obtain ⟨_,_,_,_,_,root,lift⟩ := path.anchored.field
  obtain ⟨state,_,q,_,saved⟩ := root.committed history selected (lift (.here child))
  obtain ⟨_,unit,owner,_⟩ := exprPreserves child
  have key : c.key = q.key := Option.some.inj ((owner.trans path.owner).symm.trans saved.owner)
  have keep := (saved.full child).survives state (unit.trans (path.facts selected).caller).symm key
  obtain ⟨t,read,_,exactTy⟩ := BodyStmt.TypeWrite.agreement child
    (path.facts selected).recording.1 keep
  exact (exactTy rfl) ▸ read

/-- A nonempty resolution rules out a stored hit. For a getter,
the receiver and inline call use the same context and budget after paying for any conversion. -/
theorem ScanTrace.resolvedField {name k}
    (scan : ScanTrace rs c)
    (path : ValuePath rs c (d+3) b (.mk (.field x f) s) w (n+1))
    (paid : n+1 - BodyLimits.Failure.charge c s = k+1)
    (present : c.resAtRec c.unit f.span ≠ none)
    (read : c.tyAtRec c.unit x.sp = some (.def_ id))
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩) :
    fs.find? (·.name == f.text) = none ∧
    ∀ {key}, c.resAtRec c.unit f.span = some (.fn key) →
      ∃ j, ∃ q : BodyLimits.ScanCx, q.toCx = c ∧ BodyLimits.Scanned j c k (.value x) ∧
        BodyLimits.Failure.inlineCall j q k f.span key (some x) [] = .ok () ∧
        (BodyLimits.Failure.visit j q (k-1) (.value x) = .ok () → BodyLimits.Scanned j c (k-1) (.value x)) := by
  obtain ⟨_|j,h⟩ := scan.fieldValue path
  · contradiction
  obtain ⟨q,same,ok,close⟩ := BodyRecords.openScan h
  obtain ⟨_,_,rest⟩ := BodyLimits.splitRun ok
  obtain ⟨_,_,passed⟩ := BodyLimits.splitRun rest
  obtain ⟨r,dispatch,branch⟩ := BodyLimits.splitRun passed
  obtain ⟨p,get,ret⟩ := BodyLimits.splitRun dispatch
  change BodyLimits.resolution q f.span = .ok p at get
  rw [BodyLayout.PathVisit.resolutionRun] at get
  split at get
  · contradiction
  cases get
  have eq : BodyLimits.resolved q f.span = c.resAtRec c.unit f.span := by rw [same]; rfl
  obtain ⟨res,hit⟩ := Option.ne_none_iff_exists'.mp present
  have ty : BodyLimits.typed q x.sp = some (.def_ id) := by rw [same]; exact read
  have row : q.st.types[id]? = some ⟨name,.struct fs⟩ := by rw [same]; exact decl
  simp only [eq,hit,_root_.Surface.Expr.k,ty,row,Option.isSome_some,↓reduceIte] at ret
  split at ret
  · contradiction
  rename_i miss
  cases ret
  constructor
  · cases found : fs.find? (·.name == f.text) with
    | none => rfl
    | some fd =>
      have valid := List.find?_some found
      exact False.elim (miss (List.any_eq_true.mpr ⟨fd,List.mem_of_find?_eq_some found,valid⟩))
  intro key resolved
  cases Option.some.inj (hit.symm.trans resolved)
  have left : n+1 - BodyLimits.Failure.charge q s = k+1 := by rw [same]; exact paid
  obtain ⟨_,child,call⟩ := BodyLimits.splitRun branch
  rw [← show n+1 - BodyLimits.Failure.charge q s - 1 = k by rw [left,Nat.succ_sub_one]]
  exact ⟨j,q,same,close _ _ _ child,call,close _ _ _⟩

/-- Both dispatch paths use the checker's receiver and name write.
The inline scan retains the context that visited that same receiver. -/
structure GetterSite (c : Cx) (d : Nat) (b : St) (x : SExpr) (f : Ident) (v : V)
    (z : St) (k id : Nat) (key : String) (ρ : Ty) : Prop where
  child : ∃ base m, (Check.exprAt d x none).run b = .ok (base,m) ∧ base.ty = .def_ id ∧
    (Check.noteRes f.span (.fn key)).run m = .ok ((),z)
  layout : Front.lay c.st Front.layDepth (.def_ id) = some ρ
  resolved : c.resAtRec c.unit f.span = some (.fn key)
  method : c.derivedKey (.def_ id) f.text = some key
  signature : ∃ ps, c.st.callables.get? key = some (.fn ps v.ty)
  scanned : ∃ j, ∃ q : BodyLimits.ScanCx, q.toCx = c ∧ BodyLimits.Scanned j c k (.value x) ∧
    BodyLimits.Failure.inlineCall j q k f.span key (some x) [] = .ok () ∧
    (BodyLimits.Failure.visit j q (k-1) (.value x) = .ok () → BodyLimits.Scanned j c (k-1) (.value x))

/-- The translator reconstructs a key from the nominal row. Identify
it with the selected source header before reading parameter types. -/
theorem GetterSite.owner {ρ}
    (site : GetterSite c d b x f v z n id key ρ)
    (checked : ∃ g m, Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (finalState : c.st = st) :
    GetterOwner.Owns c.st id f.text key := by
  subst st
  obtain ⟨_,_,ok⟩ := checked
  obtain ⟨history⟩ := checkedHistory ok
  have method := site.method
  simp only [Cx.derivedKey] at method
  split at method
  · rename_i any
    obtain ⟨⟨i,name,k,ty⟩,mem,hit⟩ := List.any_eq_true.mp any
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨rfl,eq⟩ := hit
    subst name
    obtain ⟨owner,slot,keyEq⟩ := BodyStmt.methodKeys history selected _ _ _ _ mem
    obtain ⟨row,decl,rfl⟩ := Option.map_eq_some_iff.mp slot
    rw [decl,Option.map_some] at method
    have same : k = key := keyEq.trans (Option.some.inj method)
    rw [← same]
    exact GetterOwner.registered history selected mem
  · contradiction

/-- A field call supplies only its receiver. Use the actual scan for
the number of arguments and the completed visit for the number of
source binders. This also covers a getter reached after conversion. -/
theorem GetterSite.declaration {ρ}
    (site : GetterSite c d b x f v z n id key ρ)
    (checked : ∃ g m, Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (finalState : c.st = st) :
    ∃ fn home t, Declaration c.st key fn home ⟨[t],false,v.ty⟩ ∧
      fn.selfParam.isSome = true ∧ fn.params = [] := by
  subst st
  obtain ⟨_,_,ok⟩ := checked
  obtain ⟨history⟩ := checkedHistory ok
  obtain ⟨ps,sig⟩ := site.signature
  have table : BodyHistory.signature (c.st.callables.get? key) = some ⟨ps,false,v.ty⟩ := by rw [sig]; rfl
  obtain ⟨_,p,pos,rfl⟩ := callableCoverage history selected table
  have decl := declarationPreservation selected pos
  have same := Option.some.inj (decl.callable.symm.trans table)
  rw [same] at decl
  obtain ⟨j,q,rfl,_,call,_⟩ := site.scanned
  obtain ⟨receiver,count⟩ := BodyLayout.Requirements.invokeArity decl.item sig call
  have hasSelf : p.item.selfParam.isSome = true := receiver.symm
  have arity : ps.length = p.item.params.length + p.item.selfParam.toList.length := decl.arity
  rw [List.length_drop,arity,Nat.add_sub_cancel] at count
  have empty : p.item.params = [] := List.length_eq_zero_iff.mp count.symm
  have one : ps.length = 1 := by
    rw [arity,empty]
    cases h : p.item.selfParam with
    | none => rw [h] at hasSelf; contradiction
    | some => rfl
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp one
  exact ⟨_,_,t,decl,hasSelf,empty⟩

/-- Recover the actual source declaration via the ordinary book.
Its receiver parameter is preserved through the remainder of setup,
both drains and model lowering. -/
theorem GetterOwner.parameter {g model id field fn home t result}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (own : GetterOwner.Owns st id field key)
    (decl : Declaration st key fn home ⟨[t],false,result⟩)
    (self : fn.selfParam.isSome = true) (empty : fn.params = []) :
    t = .def_ id := by
  obtain ⟨u,name,f,valid,hit,_,rfl⟩ := own
  obtain ⟨ph⟩ := phases history
  have unique := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have trail := (Pass.direct ph.calls).effect.toEffect.trail.trans (Pass.logs ph).1
  have start : Account history.source [] := by
    rw [recordingStartOfStable (w := history) (resolvedInputStability history)]
    exact Pass.emptyStart _
  have book := (Pass.setupRun ph.setup).2.2.2.2 start (trail.unique unique)
  have atSetup := trail.env.valid.mp valid
  have mem : (u,some name,none,f) ∈ Pass.slots ph.declared (List.range ph.declared.units.size) :=
    List.mem_flatMap.mpr ⟨u,atSetup.1,List.mem_map.mpr ⟨_,atSetup.2,rfl⟩⟩
  rw [trail.env.keyEq] at decl
  obtain ⟨_,p,pos,_⟩ := callableCoverage history selected decl.callable
  obtain ⟨visit,hv,_⟩ := Option.bind_eq_some_iff.mp pos.position
  have visited := List.mem_of_getElem? hv
  obtain ⟨pre,post⟩ := BodyStmt.Calls.visitLinks ph visit visited
  have link := pre.trans ((BodyStmt.Calls.Link.ofEffect
    ((Pass.Safe.job _).run (history.completed visit visited))).trans post)
  obtain ⟨_,present,source⟩ := book.listed _ mem
  obtain ⟨value,read⟩ := Option.ne_none_iff_exists'.mp present
  have same := (link.read unique.order read).trans read.symm
  have initial := source _ (by rw [← same]; exact decl.callable)
  have eq := Option.some.inj ((link.keep unique.order initial).item.symm.trans decl.item)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have setup := ph.setup
  unfold declarations at setup
  obtain ⟨⟨⟩,_,_,h⟩ := bindRun setup
  obtain ⟨⟨⟩,_,_,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,_,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,_,h⟩ := bindRun h
  obtain ⟨⟨⟩,a,calls,h⟩ := bindRun h
  obtain ⟨_,_,derived,h⟩ := bindRun h
  obtain ⟨_,_,specs,finish⟩ := bindRun h
  have later : Pass.Progress true a ph.declared :=
    ((Pass.Safe.declareDerived.progress derived).trans
      (Pass.Safe.declareSpecs.progress specs)).trans (Pass.Safe.defineConsts.progress finish)
  have env := later.toEffect.env
  rw [trail.env.names,trail.env.units,env.names,env.units] at hit
  obtain ⟨ret,written⟩ := Ordinary.registeredReceiver calls
    (later.order.sublist.nodup (trail.unique unique).order) (env.valid.mp atSetup) hit
    decl.kind self empty
  have saved := (later.toEffect.calls.trans link.toCallFrame).read unique.order written
  have table := decl.callable
  rw [env.keyEq,saved] at table
  cases table
  rfl

/-- Foreign calls discard both stacks. For a local getter this is
the ordinary branch before any recursive retry. Both the body and
the unmarked result conversion are checked in the callee scope. -/
def GetterBodyScan (c : Cx) (key : String) (fn : _root_.Surface.FnItem) (home n : Nat)
    (result : Check.Ty) : Prop :=
  let caller := if home != c.unit then {c with stack := [], recs := []} else c
  ((caller.recs.lookup key).isSome || caller.active.contains key) = false →
    ∃ j, BodyLimits.Failure.visit j (BodyLimits.Failure.callScope caller key fn home)
      (n-2) (.block false fn.body) = .ok () ∧ GetterInline.ReturnScan c key home result fn.body

theorem GetterSite.checks {ρ fn home t}
    (site : GetterSite c d b x f v z n id key ρ)
    (decl : Declaration c.st key fn home ⟨[t],false,v.ty⟩) (receiver : fn.selfParam.isSome = true) :
    0 < n ∧ (∃ σ, Front.lay c.st Front.layDepth t = some σ) ∧
      (home ≠ c.unit → Front.lay c.st Front.layDepth v.ty = some .int ∨
        Front.lay c.st Front.layDepth v.ty = some .bool) ∧
      GetterBodyScan c key fn home n v.ty := by
  obtain ⟨j,q,rfl,_,call,_⟩ := site.scanned
  obtain ⟨ps,sig⟩ := site.signature
  have same := decl.callable
  rw [sig] at same
  cases same
  have ordinary : GetterBodyScan q.toCx key fn home n v.ty := by
    intro off
    exact ⟨j,BodyLayout.Requirements.invokeReturn decl.item sig call off⟩
  obtain ⟨_,paid,rest⟩ := BodyLimits.splitRun call
  have paidEnough : 0 < n := by
    cases n with
    | zero => contradiction
    | succ => exact Nat.succ_pos _
  refine ⟨paidEnough,?_⟩
  have param : BodyLimits.layout q.toCx f.span t = .ok () →
      ∃ σ, Front.lay q.st Front.layDepth t = some σ := by
    intro checked
    cases h : Front.lay q.st Front.layDepth t with
    | some σ => exact ⟨σ,rfl⟩
    | none =>
      simp only [BodyLimits.layout,h,Option.isNone_none,↓reduceIte] at checked
      obtain ⟨_,_,bad⟩ := BodyLimits.splitRun checked
      contradiction
  simp only [decl.item,sig,pure_bind,Option.isSome_some,receiver,bne_self_eq_false,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte,
    List.isEmpty_nil,Bool.not_true] at rest
  by_cases foreign : (home != q.unit) = true
  · rw [ite_eq_left foreign] at rest
    split at rest
    all_goals try contradiction
    all_goals
      obtain ⟨_,layouts,_⟩ := BodyLimits.splitRun rest
      exact ⟨param (BodyLimits.eachScan layouts _ (by simp)),
        fun _ => by first | left; assumption | right; assumption,ordinary⟩
  · rw [ite_eq_right foreign] at rest
    obtain ⟨_,layouts,_⟩ := BodyLimits.splitRun rest
    exact ⟨param (BodyLimits.eachScan layouts _ (by simp)),
      fun bad => False.elim (foreign (bne_iff_ne.mpr bad)),ordinary⟩

/-- Lexical extensions keep the caller's identity. At an expression
visit there is no installed recursive signature, and a pure caller
must be one of the selected predicate declarations. -/
theorem VisitPath.pureCaller (path : ValuePath rs c (d+2) b x w n) :
    c.recs = [] ∧ ∀ ps r, st.callables.get? c.key = some (.fn ps r) →
      ps = [rs.state] ∧ r = .bool := by
  have root : ∀ {tail step i a xs k Γ cx}, BodyStmt.StmtPath rs tail step i a xs k Γ cx →
      cx.recs = [] ∧ ∀ ps r, st.callables.get? cx.key = some (.fn ps r) →
        ps = [rs.state] ∧ r = .bool := by
    intro tail step i a xs k Γ cx pos
    induction pos with
    | root entry _ =>
      have req := entry.requested
      have keyEq := (requestedCaller req).2.2
      rw [keyEq]
      unfold BodyEntry.Requested at req
      split at req
      · rcases req with ⟨_,hit,rfl⟩ | ⟨_,hit,rfl⟩
        · exact ⟨rfl,by rw [hit]; intro _ _ eq; cases eq⟩
        · exact ⟨by unfold Cx.bindState; split <;> rfl,by rw [hit]; intro _ _ eq; cases eq⟩
      · obtain ⟨⟨_,test,_,rfl⟩,rfl⟩ := req
        refine ⟨by unfold Cx.bindState; split <;> rfl,?_⟩
        have hit := test.property
        unfold BodyLimits.BooleanAt at hit
        rw [hit]
        intro ps r eq
        cases eq
        exact ⟨rfl,rfl⟩
    | suffix _ _ move ih =>
      have same := BodyStmt.moveCaller move
      exact ⟨(congrArg Cx.recs same).trans ih.1,
        fun ps r lookup => ih.2 ps r
          ((congrArg (fun c => st.callables.get? c.key) same.symm).trans lookup)⟩
  obtain ⟨_,_,_,_,_,_,⟨outer,same,boundary⟩,_⟩ := path.anchored
  change (BodyStmt.caller c).recs = [] ∧ ∀ ps r,
    st.callables.get? (BodyStmt.caller c).key = some (.fn ps r) → _
  rw [same]
  change outer.recs = [] ∧ ∀ ps r, st.callables.get? outer.key = some (.fn ps r) → _
  cases boundary with
  | predicate pos | binding pos | matching pos => exact root pos
  | action site =>
    cases site with
    | returned pos _ _ | guard pos => exact root pos

theorem GetterSite.routes {ρ fn home t} {i e hint k}
    (site : GetterSite c d b x f v z n id key ρ)
    (decl : Declaration c.st key fn home ⟨[t],false,v.ty⟩)
    (path : ValuePath rs c (i+2) b e hint k) (finalState : c.st = st)
    (body : GetterBodyScan c key fn home n v.ty) :
    (home = c.unit ∧ key = c.key ∧ t = rs.state ∧ v.ty = .bool) ∨
      GetterInline.Inactive c key home ∧ 2 < n ∧
      ∃ j, BodyLimits.Failure.visit j
        (BodyLimits.Failure.callScope (if home != c.unit then {c with stack := [], recs := []} else c)
          key fn home) (n-2) (.block false fn.body) = .ok () ∧
        GetterInline.ReturnScan c key home v.ty fn.body := by
  suffices (home = c.unit ∧ key = c.key ∧ t = rs.state ∧ v.ty = .bool) ∨
      GetterInline.Inactive c key home by
    rcases this with recCall | off
    · exact .inl recCall
    obtain ⟨j,seen,scan⟩ := body off
    exact .inr ⟨off,GetterInline.room seen,j,seen,scan⟩
  obtain ⟨empty,pure⟩ := path.pureCaller
  by_cases foreign : (home != c.unit) = true
  · exact .inr (by unfold GetterInline.Inactive; rw [ite_eq_left foreign]; rfl)
  by_cases localKey : key = c.key
  · obtain ⟨ps,sig⟩ := site.signature
    have same := decl.callable
    rw [sig] at same
    cases same
    rw [finalState,localKey] at sig
    obtain ⟨params,ret⟩ := pure _ _ sig
    exact .inl ⟨by simpa using foreign,localKey,(List.cons.inj params).1,ret⟩
  right
  simp [GetterInline.Inactive,foreign,empty,path.matchScope.active,localKey]

/-- Keep the caller's source lookup for the smaller retry visit.
The scanner installs the signature only after that visit. -/
theorem GetterSite.retry {ρ σ τ fn home t} {i e hint k}
    (site : GetterSite c d b x f v z n id key ρ)
    (decl : Declaration c.st key fn home ⟨[t],false,v.ty⟩)
    (receiver : fn.selfParam.isSome = true)
    (path : ValuePath rs c (i+2) b e hint k)
    (param : Front.lay c.st Front.layDepth t = some σ)
    (layout : Front.lay c.st Front.layDepth v.ty = some τ)
    (localUnit : home = c.unit) (same : key = c.key) :
    (v.ty == .nat) = false ∧ (t == .nat) = false ∧ 4 < n ∧
    ∃ j, BodyLimits.Scanned j c (n-1) (.value x) ∧
      BodyLimits.Failure.visit j
        {BodyLimits.Failure.callScope c key fn home with recs := [(key,σ,τ)]}
        (n-4) (.block false fn.body) = .ok () := by
  obtain ⟨ps,sig⟩ := site.signature
  have one := decl.callable
  rw [sig] at one
  cases one
  have active : c.active.contains key = true := by simp [path.matchScope.active,same]
  obtain ⟨j,q,rfl,_,call,close⟩ := site.scanned
  obtain ⟨ret,arg,replay,paid,seen⟩ :=
    GetterInline.retryScan call decl.item sig receiver param layout localUnit path.pureCaller.1 active
  exact ⟨ret,arg,paid,j,close replay,seen⟩

/-- The scanner's parameter and the translated receiver share the
same nominal type, hence the same layout even on recursive retry. -/
theorem GetterSite.parameterLayout {ρ fn home t}
    (site : GetterSite c d b x f v z n id key ρ)
    (checked : ∃ g m, Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (finalState : c.st = st)
    (decl : Declaration c.st key fn home ⟨[t],false,v.ty⟩)
    (receiver : fn.selfParam.isSome = true) (empty : fn.params = []) :
    t = .def_ id ∧ Front.lay c.st Front.layDepth t = some ρ := by
  have own := site.owner checked selected finalState
  subst st
  obtain ⟨_,_,ok⟩ := checked
  obtain ⟨history⟩ := checkedHistory ok
  obtain rfl := GetterOwner.parameter history selected own decl receiver empty
  exact ⟨rfl,site.layout⟩

theorem GetterInline.bindingType.read {Φ : FnTyEnv} {Γ : TyEnv} {ρ : Ty}
    {recv : Tm Φ Γ ρ} {v : Var} (run : Tm.var v = .ok (STm.mk ρ recv)) :
    bindingType recv = ρ := by
  unfold Tm.var at run
  split at run
  · rename_i t bound
    cases run
    simp [bindingType,bound]
  · contradiction

theorem GetterInline.bindingType.selfValue {Φ : FnTyEnv} {Γ : TyEnv} {ρ : Ty}
    {recv : Tm Φ Γ ρ} (plain : c.wantAtRec c.unit s = none)
    (run : tr n Φ Γ c (.mk .selfValue s) = .ok ⟨ρ,recv⟩) : bindingType recv = ρ := by
  cases n with
  | zero => rw [tr] at run; contradiction
  | succ n =>
    rw [tr,plain] at run
    cases name : c.self with
    | none => simp [name] at run
    | some v =>
      simp only [name] at run
      exact bindingType.read run

theorem GetterInline.bindingType.localPath {Φ : FnTyEnv} {Γ : TyEnv} {ρ : Ty}
    {recv : Tm Φ Γ ρ} {p : _root_.Surface.Path} {name : String}
    (plain : c.wantAtRec c.unit s = none) (found : c.resAtRec c.unit p.span = some (.local_ name))
    (run : tr (n+2) Φ Γ c (.mk (.path p) s) = .ok ⟨ρ,recv⟩) : bindingType recv = ρ := by
  rw [tr,plain] at run
  change trPath (n+1) Φ Γ c p.span s = _ at run
  rw [trPath] at run
  simp only [Cx.res,found,Bind.bind,Except.bind,Pure.pure,Except.pure] at run
  split at run
  · exact bindingType.read run
  split at run
  · exact bindingType.read run
  · contradiction

/-- A singleton layout projects by identity. A larger layout emits
a projection, so the temporary has the result type even when the
base is a widened variable. -/
theorem GetterInline.bindingType.field {Φ : FnTyEnv} {Γ : TyEnv} {ρ : Ty}
    {ts : List Ty} {i : Nat} {base : Tm Φ Γ (Front.tupTy ts)} {recv : Tm Φ Γ ρ}
    (run : Tm.field ts i base = .ok ⟨ρ,recv⟩)
    (single : ts = [ρ] → bindingType base = Front.tupTy ts) : bindingType recv = ρ := by
  induction i generalizing ts with
  | zero =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      cases ts with
      | nil =>
        rw [Tm.field] at run
        cases run
        exact single rfl
      | cons u us =>
        rw [Tm.field] at run
        cases run
        rfl
  | succ i ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      cases ts with
      | nil => contradiction
      | cons u us =>
        rw [Tm.field] at run
        exact ih run (fun _ => rfl)

/-- An ordinary conditional always builds an ite. Even when both
branches return the same variable, the enclosing receiver is a let. -/
theorem GetterInline.bindingType.conditional {Φ : FnTyEnv} {Γ : TyEnv} {ρ : Ty}
    {recv : Tm Φ Γ ρ} {test other : SExpr} {yes : SBlock}
    (plain : c.wantAtRec c.unit s = none)
    (run : tr n Φ Γ c (.mk (.if_ test yes (some other)) s) = .ok ⟨ρ,recv⟩) :
    bindingType recv = ρ := by
  cases n with
  | zero => rw [tr] at run; contradiction
  | succ n =>
    cases yes
    rw [tr,plain] at run
    simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at run
    repeat' first | contradiction | split at run
    cases run
    rfl

/-- Empty blocks and singleton projections can retain a variable.
Larger stored projections need no hypothesis about the base term. -/
inductive BindingOperand (c : Cx) : St → SExpr → Prop where
  | component {b : St} {x : SExpr} {i : Nat} {pos s : Span}
      (base : ∀ t, c.tyAtRec c.unit x.sp = some (.tuple [t]) → BindingOperand c b x) :
      BindingOperand c b (.mk (.component x i pos) s)
  | conditional {b : St} {test other : SExpr} {yes : SBlock} {s : Span} :
      BindingOperand c b (.mk (.if_ test yes (some other)) s)
  | direct {b : St} {x : SExpr} (read : BodyRecords.DirectOperand b x) : BindingOperand c b x
  | block {b u : St} {x : SExpr} {p s : Span} (enter : Check.enter.run b = .ok ((),u))
      (tail : BindingOperand c u x) : BindingOperand c b (.mk (.block (.mk [] x p)) s)
  | stored {b : St} {x : SExpr} {f : Ident} {s : Span}
      (base : ∀ σ, storedTypes c x = .ok [σ] → BindingOperand c b x)
      (absent : c.resAtRec c.unit f.span = none) :
      BindingOperand c b (.mk (.field x f) s)

/-- These receivers never take a literal shortcut in trAt. Success
therefore returns exactly the term produced at the preceding fuel. -/
theorem BindingOperand.fromExpected {Φ : FnTyEnv} {Γ : TyEnv} {ρ : Ty} {recv : Tm Φ Γ ρ}
    (shape : BindingOperand c b x) (ok : trAt (n+1) Φ Γ c ρ x = .ok recv) :
    tr n Φ Γ c x = .ok ⟨ρ,recv⟩ := by
  have eq : trAt (n+1) Φ Γ c ρ x =
      (tr n Φ Γ c x >>= fun t => t.at ρ "an expression") := by
    rw [trAt]
    all_goals
      cases shape with
      | direct read => cases read <;> simp
      | block | stored | component | conditional => simp
  rw [eq] at ok
  cases run : tr n Φ Γ c x with
  | error => rw [run] at ok; contradiction
  | ok term =>
    obtain ⟨σ,u⟩ := term
    rw [run] at ok
    change u.at? ρ _ = _ at ok
    unfold Tm.at? at ok
    split at ok
    · rename_i same
      subst σ
      cases ok
      rfl
    · contradiction

/-- A singleton projection returns its base unchanged. If its
component cannot be coerced, neither can the enclosing tuple. -/
theorem singletonSource {t : Check.Ty} (safe : ¬ BodyRecords.ConversionSource t) :
    ¬ BodyRecords.ConversionSource (.tuple [t]) := by
  rintro (bad | ⟨dst,bad⟩)
  · contradiction
  rw [Check.needsCoerce.eq_def] at bad
  split at bad
  · contradiction
  cases dst <;> try contradiction
  rename_i ts _
  cases ts with
  | nil => contradiction
  | cons u us =>
    cases us with
    | cons => contradiction
    | nil =>
      apply safe
      exact .inr ⟨u,by simpa [Check.narrowsToNat,Check.needsCoerceAny] using bad⟩

theorem singletonComponent {cs : List Check.Ty} {i : Nat} {t : Check.Ty} {ρ : Ty}
    (mapped : cs.mapM c.lay = .ok [ρ]) (item : cs[i]? = some t) : cs = [t] := by
  cases cs with
  | nil => simp at item
  | cons u us =>
    rw [List.mapM_cons] at mapped
    cases h : c.lay u <;> rw [h] at mapped <;> try contradiction
    cases g : us.mapM c.lay <;> rw [g] at mapped <;> try contradiction
    cases mapped
    cases us with
    | nil => cases i <;> simp at item; rw [item]
    | cons v vs =>
      rw [List.mapM_cons] at g
      cases h' : c.lay v <;> rw [h'] at g <;> try contradiction
      cases g' : vs.mapM c.lay <;> rw [g'] at g <;> cases g

theorem BindingOperand.precise {g model j} {Φ : FnTyEnv} {Γ : TyEnv} {ρ : Ty} {recv : Tm Φ Γ ρ}
    (shape : BindingOperand c b x)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (facts : VisitFacts b st c.unit)
    (edge : Enclosed rs c d b x none)
    (run : (Check.exprAt d x none).run b = .ok (y,a))
    (safe : ¬ BodyRecords.ConversionSource y.ty) (later : Pass.During a st)
    (scan : BodyLimits.Scanned j c n (.value x))
    (translated : tr n Φ Γ c x = .ok ⟨ρ,recv⟩) : GetterInline.bindingType recv = ρ := by
  induction shape generalizing d y a j n ρ with
  | conditional =>
    exact GetterInline.bindingType.conditional
      (edge.bindingPlain checked selected frame run safe scan) translated
  | @direct b x read =>
    have plain := edge.bindingPlain checked selected frame run safe scan
    cases read with
    | self => exact GetterInline.bindingType.selfValue plain translated
    | @path p pos seen =>
      obtain ⟨h,r,m,rfl,trace⟩ := traceExpr run
      obtain ⟨name,t,info,seg,hit⟩ := seen
      have raw := trace.body
      have note : (Check.noteRes p.span (.local_ name.text)).run b = .ok ((),m) := by
        cases h with
        | zero => rw [Check.exprBodyAt] at raw; contradiction
        | succ h =>
          rw [Check.exprBodyAt.eq_def] at raw
          exact (BodyRecords.localPathRun seg hit raw).2
      obtain ⟨paid,clean⟩ := PathForm.paid (.simple (p := p)) scan
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).1)
      obtain ⟨q,eq,ok,_⟩ := BodyRecords.openScan scan
      have site := (BodyLimits.Failure.valueSite ok).1
      rw [eq] at site
      have found := edge.replayName .free checked selected frame facts trace
        ((BodyRecords.bodyInterval trace).trans later) site note clean
      obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
      exact GetterInline.bindingType.localPath plain found translated
  | @stored b x f s base absent ih =>
    have plain := edge.bindingPlain checked selected frame run safe scan
    obtain ⟨_,_,_,_,m,ts,idx,_,next,child,owner,post,cost,seen,_,types,_,_,project⟩ :=
      edge.storedReplay .free absent checked selected frame facts run later scan
    change c.wantAtRec c.unit s = none at plain
    simp only [BodyLimits.Failure.charge,plain,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,Nat.sub_zero] at cost
    rw [cost,project Φ c.met m (.inl plain)] at translated
    change (trAt (m+1) Φ Γ c (Front.tupTy ts) x >>= Tm.field ts idx) = _ at translated
    cases ok : trAt (m+1) Φ Γ c (Front.tupTy ts) x with
    | error => rw [ok] at translated; contradiction
    | ok term =>
      rw [ok] at translated
      change Tm.field ts idx term = _ at translated
      apply GetterInline.bindingType.field translated
      intro one
      rw [one] at types
      exact ih ρ types frame facts next child (by rw [owner]; exact BodyRecords.nominalSource)
        post seen ((base ρ types).fromExpected ok)
  | @component b x i pos s base ih =>
    have plain := edge.bindingPlain checked selected frame run safe scan
    obtain ⟨h,r,m,rfl,trace⟩ := traceExpr run
    have raw := trace.body
    cases h with
    | zero => rw [Check.exprBodyAt] at raw; contradiction
    | succ h =>
      obtain ⟨v,cs,child,ty,item⟩ := componentRun raw
      have next := edge.component
      obtain ⟨k,cost,seen⟩ := ReplayOperand.componentScan (fun site sg w => by
        rw [(next.replayRead .free checked selected frame child site).1,ty]
        simp) scan
      have read := (next.replayRead .free checked selected frame child (replaySite seen)).1
      rw [ty] at read
      obtain ⟨_,lay⟩ := siteLayout (replaySite seen) read
      obtain ⟨ts,_,_,mapped,_⟩ := projectionLayout lay item
      change c.wantAtRec c.unit s = none at plain
      simp only [BodyLimits.Failure.charge,plain,Option.isSome_none,Bool.false_eq_true,
        ↓reduceIte,Nat.sub_zero] at cost
      rw [cost,tr,plain] at translated
      simp only [Cx.checkTy,read,Bind.bind,Except.bind,Pure.pure,Except.pure,mapped] at translated
      cases ok : trAt (k+1) Φ Γ c (Front.tupTy ts) x with
      | error => rw [ok] at translated; contradiction
      | ok term =>
        rw [ok] at translated
        apply GetterInline.bindingType.field translated
        intro one
        rw [one] at mapped
        have single := singletonComponent mapped item
        rw [single] at read ty
        rw [ReplayHint.free.result trace] at safe
        exact ih r.ty read frame facts next child (ty.symm ▸ singletonSource safe)
          ((BodyRecords.bodyInterval trace).trans later) seen ((base r.ty read).fromExpected ok)
  | @block b u x p s enter _ ih =>
    have plain := edge.bindingPlain checked selected frame run safe scan
    obtain ⟨h,r,m,rfl,trace⟩ := traceExpr run
    have raw := trace.body
    cases h with
    | zero => rw [Check.exprBodyAt] at raw; contradiction
    | succ h =>
      obtain ⟨i,_,mid,rfl,start,child,leave⟩ := emptyBlockRun raw
      rw [enter] at start
      cases start
      have tail := edge.anchored.blockChild enter (.tailValue (n := n))
      have post := ((Pass.Safe.leave.progress (b := true) leave).during).trans
        ((BodyRecords.bodyInterval trace).trans later)
      obtain ⟨k,cost,seen⟩ := replayBlockScan scan
      change c.wantAtRec c.unit s = none at plain
      simp only [BodyLimits.Failure.charge,plain,Option.isSome_none,Bool.false_eq_true,
        ↓reduceIte,Nat.sub_zero] at cost
      rw [cost,tr,plain] at translated
      change trBlock (k+1) Φ Γ c [] x = _ at translated
      rw [trBlock.eq_def] at translated
      rw [ReplayHint.free.result trace] at safe
      exact ih (frame.entered enter) (facts.advance (Pass.Safe.enter.progress enter))
        tail child safe post seen translated

theorem GetterInline.Tail.boolean {Φ : FnTyEnv} {ρ : Ty} {u : Bool}
    (plain : c.wantAtRec c.unit s = none) :
    GetterInline.Tail (n+1) Φ c ρ (.mk (.bool u) s) .bool := by
  intro Δ name _
  exact ⟨_,boolValue u (cx := {c with self := some name}) plain⟩

theorem GetterInline.Tail.selfValue {Φ : FnTyEnv} {ρ : Ty}
    (plain : c.wantAtRec c.unit s = none) :
    GetterInline.Tail (n+1) Φ c ρ (.mk .selfValue s) ρ := by
  intro Δ name bound
  exact ⟨_,receiver (cx := {c with self := some name}) plain rfl bound⟩

/-- The body scan budgets both entry into the empty block and
translation of the tail, even if the tail has no operands. -/
theorem GetterInline.tailRoom {j p} {q : BodyLimits.ScanCx}
    (seen : BodyLimits.Failure.visit j q n (.block false (.mk [] x p)) = .ok ()) :
    1 < n := by
  cases j with
  | zero => contradiction
  | succ j =>
    cases n with
    | zero => contradiction
    | succ n =>
      change BodyLimits.Failure.visit j q n (.value x) = .ok () at seen
      cases j with
      | zero => contradiction
      | succ j =>
        have paid := (BodyLimits.Failure.valueSite seen).2
        omega

/-- A self read returns the binding type. The ordinary call can
retain a variable at a subtype, whereas retry unpacks its parameter. -/
inductive GetterInline.Leaf (a : Cx) (ρ : Ty) : SExpr → Ty → Prop where
  | boolean {s : Span} {u : Bool} (plain : a.wantAtRec a.unit s = none) : Leaf a ρ (.mk (.bool u) s) .bool
  | selfValue {s : Span} (plain : a.wantAtRec a.unit s = none) : Leaf a ρ (.mk .selfValue s) ρ

theorem GetterInline.Leaf.tail {Φ : FnTyEnv} {ρ τ : Ty}
    (leaf : Leaf c ρ x τ) (recs : List (String × Ty × Ty)) :
    Tail (n+1) Φ {c with recs} ρ x τ := by
  cases leaf with
  | boolean plain => exact Tail.boolean plain
  | selfValue plain => exact Tail.selfValue plain

def GetterInline.LeafBody (a : Cx) (ρ : Ty) (body : SBlock) (τ : Ty) : Prop :=
  ∃ x p, body = .mk [] x p ∧ Leaf a ρ x τ

theorem GetterInline.LeafBody.ordinary {j body} {q : BodyLimits.ScanCx}
    {ρ τ : Ty} {Φ : FnTyEnv} {Γ : TyEnv} {recv : Tm Φ Γ ρ}
    (leaf : LeafBody c (bindingType recv) body τ)
    (seen : BodyLimits.Failure.visit j q n (.block false body) = .ok ()) :
    BodyTerm n c recv body τ := by
  obtain ⟨x,p,rfl,kind⟩ := leaf
  have paid := tailRoom seen
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  exact Tail.ordinary (kind.tail c.recs)

theorem GetterInline.LeafBody.retry {home j body} {q : BodyLimits.ScanCx}
    {ρ τ : Ty} {Φ : FnTyEnv} {Γ : TyEnv}
    (leaf : LeafBody (scope c key home) ρ body τ)
    (seen : BodyLimits.Failure.visit j q n (.block false body) = .ok ()) :
    RetryTerm n Φ Γ c key home ρ τ body := by
  obtain ⟨x,p,rfl,kind⟩ := leaf
  have paid := tailRoom seen
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  exact Tail.retry (kind.tail [(key,ρ,τ)])

/-- A discrepancy requires a variable with a strictly different
lookup type. A translated non-variable always uses the temporary. -/
theorem GetterInline.bindingType.mismatch {Φ : FnTyEnv} {Γ : TyEnv} {ρ : Ty} {recv : Tm Φ Γ ρ}
    (diff : bindingType recv ≠ ρ) :
    ∃ v σ, recv.e = .var v ∧ Γ v = some σ ∧ TypedTLA.Subtype σ ρ ∧ σ ≠ ρ := by
  unfold bindingType at diff
  split at diff
  · rename_i v eq
    have typed := recv.ok
    rw [eq] at typed
    obtain ⟨σ,hit,le⟩ := variableBinding typed
    exact ⟨v,σ,eq,hit,le,by simpa [hit] using diff⟩
  · contradiction

/-- Reduce a visited field to the callee block and return conversion.
An already active predicate takes the retry route immediately. An
inactive getter can also request a retry from within its body. -/
theorem GetterSite.inlineTerm {Φ : FnTyEnv} {Γ : TyEnv} {ρ τ : Ty} {fn home t} {i e hint k}
    (site : GetterSite c d b x f v z n id key ρ)
    (decl : Declaration c.st key fn home ⟨[t],false,v.ty⟩)
    (receiver : fn.selfParam.isSome = true) (empty : fn.params = [])
    (path : ValuePath rs c (i+2) b e hint k) (selected : BodyLimits.roots st = .ok rs)
    (finalState : c.st = st)
    (layout : Front.lay st Front.layDepth v.ty = some τ) (recv : Tm Φ Γ ρ)
    (binding : BindingOperand c b x → GetterInline.bindingType recv = ρ)
    (retry : ∀ j, BodyLimits.Scanned j c (n-1) (.value x) →
      (¬ ReplayOperand b c x →
        ∃ u, tr (n-1) (Φ.extend key ρ τ) Γ c x = .ok ⟨ρ,u⟩) →
      ∃ u, tr (n-1) (Φ.extend key ρ τ) Γ c x = .ok ⟨ρ,u⟩)
    (rest :
      let done := ∃ b, inlineFn n Φ Γ c key (some ⟨ρ,recv⟩) (some x) [] = .ok ⟨τ,b⟩
      let a := GetterInline.scope c key home
      (home = c.unit → key = c.key → t = rs.state → v.ty = .bool →
        ∀ j, 4 < n →
          BodyLimits.Scanned j c (n-1) (.value x) →
          BodyLimits.Failure.visit j
            {BodyLimits.Failure.callScope c key fn home with recs := [(key,ρ,τ)]}
            (n-4) (.block false fn.body) = .ok () →
          (¬ ReplayOperand b c x →
            ∃ u, tr (n-1) (Φ.extend key ρ τ) Γ c x = .ok ⟨ρ,u⟩) ∧
          (¬ GetterInline.LeafBody a ρ fn.body τ →
            GetterInline.RetryTerm (n-4) Φ Γ c key home ρ τ fn.body)) ∧
      (∀ j, GetterInline.Inactive c key home → 2 < n →
        BodyLimits.Failure.visit j
          (BodyLimits.Failure.callScope (if home != c.unit then {c with stack := [], recs := []} else c)
            key fn home) (n-2) (.block false fn.body) = .ok () →
        ¬ GetterInline.LeafBody a (GetterInline.bindingType recv) fn.body τ →
        (GetterInline.LeafBody a ρ fn.body τ → ¬ BindingOperand c b x ∧
          ∃ v σ, recv.e = .var v ∧ Γ v = some σ ∧ TypedTLA.Subtype σ ρ ∧ σ ≠ ρ) →
        (GetterInline.once (n-2) c a recv fn.body = .error (recErr key) ∧ done) ∨
          GetterInline.BodyTerm (n-2) a recv fn.body τ)) :
    ∃ b, inlineFn n Φ Γ c key (some ⟨ρ,recv⟩) (some x) [] = .ok ⟨τ,b⟩ := by
  obtain ⟨_,_,foreign,bodyScan⟩ := site.checks decl receiver
  have param := (site.parameterLayout path.checkedModel selected finalState decl receiver empty).2
  obtain ⟨ps,sig⟩ := site.signature
  have one := decl.callable
  rw [sig] at one
  cases one
  rw [← finalState] at layout
  rcases site.routes decl path finalState bodyScan with
    ⟨localUnit,same,state,boolean⟩ | ⟨off,room,j,seen,scan⟩
  · obtain ⟨ret,arg,room,j,second,block⟩ := site.retry decl receiver path param layout localUnit same
    obtain ⟨computed,other⟩ := rest.1 localUnit same state boolean j room second block
    have term : GetterInline.RetryTerm (n-4) Φ Γ c key home ρ τ fn.body := by
      by_cases leaf : GetterInline.LeafBody (GetterInline.scope c key home) ρ fn.body τ
      · exact leaf.retry block
      exact other leaf
    have replay := retry j second computed
    have left : n-1 = n-4+3 := by omega
    rw [left] at replay
    rw [← Nat.sub_add_cancel (Nat.le_of_lt room)]
    exact GetterInline.retry decl.item sig decl.kind receiver empty param layout localUnit
      path.pureCaller.1 (by simp [path.matchScope.active,same]) ret arg replay term
  have run (body : GetterInline.BodyTerm (n-2) (GetterInline.scope c key home) recv fn.body τ) :
      ∃ u, inlineFn n Φ Γ c key (some ⟨ρ,recv⟩) (some x) [] = .ok ⟨τ,u⟩ := by
    have allowed (other : home ≠ c.unit) : τ = .int ∨ τ = .bool := by
      simpa only [layout,Option.some.injEq] using foreign other
    rw [← Nat.sub_add_cancel (Nat.le_of_lt room)]
    exact GetterInline.ordinary decl.item sig decl.kind receiver empty param layout allowed off scan body
  by_cases leaf : GetterInline.LeafBody (GetterInline.scope c key home)
      (GetterInline.bindingType recv) fn.body τ
  · exact run (leaf.ordinary seen)
  refine (rest.2 j off room seen leaf ?_).elim And.right run
  intro nominal
  have diff : GetterInline.bindingType recv ≠ ρ := by
    intro same
    apply leaf
    rw [same]
    exact nominal
  exact ⟨fun shape => diff (binding shape),GetterInline.bindingType.mismatch diff⟩

/-- Field translation reduces to evaluating the receiver and
inlining the selected function at the scanner's exact budget. -/
theorem BodyUse.getterTerm {k} {mark : Option (Nat × Nat × Nat)}
    {Φ : FnTyEnv} {Γ : TyEnv} {result out} {τ : Ty}
    (here : BodyUse rs (d+1) b (.mk (.field x f) s) w v z result out (n+1) Φ Γ c τ)
    (scan : ScanTrace rs c)
    (paid : n+1 - BodyLimits.Failure.charge c s = k+1)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (present : c.resAtRec c.unit f.span ≠ none)
    (invoke : ∀ {id key ρ}, GetterSite c d b x f v z k id key ρ →
      ∃ recv, tr k Φ Γ {c with met := mark} x = .ok ⟨ρ,recv⟩ ∧
        ∃ t, inlineFn k Φ Γ {c with met := mark} key (some ⟨ρ,recv⟩) (some x) [] = .ok ⟨τ,t⟩) :
    ∃ t, tr (k+1) Φ Γ {c with met := mark} (.mk (.field x f) s) = .ok ⟨τ,t⟩ := by
  obtain rfl := here.functions
  have path := here.path
  have body := here.finish.body
  obtain ⟨base,m,owner,fields,child,ty,kind,finish⟩ := fieldRun body
  have read := path.fieldBase here.selected child
  rw [ty] at read
  have later : Pass.Tables m c.st := by
    rw [here.finalState]
    have post := (path.afterExit here.selected body).toTables
    cases finish with
    | stored _ _ eq => exact eq ▸ post
    | derived _ _ note => exact ((Pass.Safe.noteRes _ _).tables note).trans post
  obtain ⟨name,decl⟩ := (retainsTypeOfTables later (.def_ owner)).declaration kind
    (by intro bad; contradiction)
  obtain ⟨absent,dispatch⟩ := scan.resolvedField path paid present read decl
  cases finish with
  | stored hit => rw [absent] at hit; contradiction
  | @derived key miss lookup note =>
    obtain ⟨hit,method,ps,sig⟩ := path.getter here.selected here.finalState scan body
      child ty kind miss lookup note
    obtain ⟨j,q,same,seen,call,close⟩ := dispatch hit
    obtain ⟨j',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom seen).1)
    obtain ⟨a,eq,ok,_⟩ := BodyRecords.openScan seen
    have site := (BodyLimits.Failure.valueSite ok).1
    rw [eq] at site
    obtain ⟨ρ,layout⟩ := siteLayout site read
    obtain ⟨recv,translated,done⟩ := invoke (id := owner) (key := key) (ρ := ρ)
      ⟨⟨_,_,child,ty,note⟩,layout,hit,method,⟨_,sig⟩,⟨_,q,same,seen,call,close⟩⟩
    have visible : c.st.opaqueTys.contains owner = false := by
      rw [here.finalState,path.noOpaque]; rfl
    exact BodyStmt.Fields.derivedTerm (c := {c with met := mark}) skip read visible decl layout miss method
      translated done

open BodyHistory.Pass (ResFrame)
open BodyLayout.PathVisit (resOwner innerOwner expectedOwner)

/-- The receiver scan checks the path span even when the name and
the full field expression have different source positions. -/
theorem cleanReceiverPath {p : _root_.Surface.Path} {j}
    (scan : BodyLimits.Scanned j c n (.value (.mk (.path p) s))) :
    1 < n ∧ BodyLimits.Failure.resolutionClash c p.span = false := by
  obtain ⟨room,clean⟩ := PathForm.paid .simple scan
  exact ⟨by omega,clean⟩

/-- Carry the receiver's lookup through the receiver wrappers and
the getter's subsequent resolution write at the field name. -/
theorem VisitPath.receiverName {p : _root_.Surface.Path} {pos j name fuel}
    (path : ValuePath rs c (d+3) b (.mk (.field (.mk (.path p) pos) f) s) w (n+1))
    (selected : BodyLimits.roots st = .ok rs) (finalState : c.st = st)
    (body : (Check.exprBodyAt (d+1) (.mk (.field (.mk (.path p) pos) f) s) w).run b =
      .ok (v,z))
    (write : (Check.noteRes p.span (.local_ name)).run b = .ok ((),a))
    (later : Pass.During a z) (same : BodyLayout.PathVisit.owner z = BodyLayout.PathVisit.owner a)
    (scan : BodyLimits.Scanned j c fuel (.value (.mk (.path p) pos))) :
    1 < fuel ∧ c.resAtRec c.unit p.span = some (.local_ name) := by
  obtain ⟨room,clean⟩ := cleanReceiverPath scan
  have post : Pass.During a c.st := by
    rw [finalState]
    exact later.trans (path.afterExit selected body)
  have active := (path.facts selected).recording.1
  have wrote : ResFrame.Wrote b c.st (if b.inMono || b.synthetic then some c.key else none)
      (c.unit,p.span.lo,p.span.hi) (.local_ name) := by
    rw [← (path.facts selected).caller]
    split
    · exact (ResFrame.specialized write active (by assumption) path.owner).later post.resolutions
    exact (ResFrame.ordinary write active (Bool.eq_false_iff.mpr (by assumption))).later
      post.resolutions
  refine ⟨room,BodyLayout.PathVisit.selected (c := ⟨c,Thunk.mk fun _ => some b⟩)
    (sp := p.span) (a := b) wrote ?_ clean⟩
  intro off
  exact path.anchored.noShadow path selected body
    ((Prod.mk.inj (same.trans (resOwner write))).2.trans off) _

/-- On an unconverted receiver with a known layout, dropping the
lexical environment preserves the self scan. The recording address
is unchanged. -/
theorem getterSelfScan {j ρ}
    (scan : BodyLimits.Scanned (j+1) c n (.value (.mk .selfValue s)))
    (plain : c.wantAtRec c.unit s = none)
    (read : c.tyAtRec c.unit s = some y.ty)
    (layout : Front.lay c.st Front.layDepth y.ty = some ρ) :
    BodyLimits.Scanned (j+1) (BodyRecords.ValueScan.scanCx c) n (.value (.mk .selfValue s)) := by
  have ty : BodyLimits.typed c s = some y.ty := read
  have ty' : BodyLimits.typed (BodyRecords.ValueScan.scanCx c) s = some y.ty := read
  have view : BodyLimits.site (BodyRecords.ValueScan.scanCx c) s = BodyLimits.site c s := by
    have want : (BodyRecords.ValueScan.scanCx c).wantAtRec
        (BodyRecords.ValueScan.scanCx c).unit s = none := plain
    have lay : Front.lay (BodyRecords.ValueScan.scanCx c).st Front.layDepth y.ty = some ρ := layout
    simp only [BodyLimits.site,ty,ty',want,plain,BodyLimits.layout,lay,layout,
      Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    rfl
  change (BodyLimits.site c s >>= fun _ => BodyLimits.budget c s
    (n - (if (c.wantAtRec c.unit s).isSome then 1 else 0)) "expression" >>= fun _ =>
    Except.ok ()) = .ok () at scan
  change (BodyLimits.site (BodyRecords.ValueScan.scanCx c) s >>= fun _ => BodyLimits.budget c s
    (n - (if (c.wantAtRec c.unit s).isSome then 1 else 0)) "expression" >>= fun _ =>
    Except.ok ()) = .ok ()
  rwa [view]

/-- Read direct receivers in the enclosing lexical frame, with
the receiver's own scan budget and lookup address. The caller's
conversion marker changes neither the binding nor the resolution. -/
theorem BodyUse.directGetter {Φ Ψ : FnTyEnv} {Γ : TyEnv} {result out j parent} {τ ρ : Ty}
    {mark : Option (Nat × Nat × Nat)}
    (here : BodyUse rs (d+1) b (.mk (.field x f) s) w v z result out (parent+1) Φ Γ c τ)
    (child : (Check.exprAt d x none).run b = .ok (y,a))
    (note : (Check.noteRes f.span (.fn key)).run a = .ok ((),z))
    (layout : Front.lay c.st Front.layDepth y.ty = some ρ)
    (scan : BodyLimits.Scanned j c n (.value x))
    (direct : BodyRecords.DirectReceiver b c x) :
    ∃ t, tr n Ψ Γ {c with met := mark} x = .ok ⟨ρ,t⟩ ∧ GetterInline.bindingType t = ρ := by
  cases direct with
  | self plain =>
    cases j with
    | zero => contradiction
    | succ j =>
      have base : BodyRecords.ProjectionBase c d b (.mk .selfValue _) y a (j+1) n ρ :=
        ⟨child,here.path.fieldBase here.selected child,
          getterSelfScan scan plain (here.path.fieldBase here.selected child) layout,layout⟩
      obtain ⟨recv,ok⟩ := (base.selfValue (Φ := Ψ) (mark := mark) here.scope plain).1
      exact ⟨recv,ok,GetterInline.bindingType.selfValue (c := {c with met := mark}) plain ok⟩
  | @path p pos seen plain =>
    obtain ⟨x,t,info,seg,hit⟩ := seen
    obtain ⟨i,r,m,eq,trace⟩ := traceExpr child
    have raw := trace.body
    have typed := trace.resultEq
    have step : r.ty = t ∧ (Check.noteRes p.span (.local_ x.text)).run b = .ok ((),m) := by
      cases i with
      | zero => rw [Check.exprBodyAt] at raw; contradiction
      | succ i =>
        rw [Check.exprBodyAt.eq_def] at raw
        exact BodyRecords.localPathRun seg hit raw
    have later := (BodyRecords.bodyInterval trace).trans
      ((Pass.Safe.noteRes _ _).progress (b := true) note).during
    obtain ⟨_,inner,meet,_⟩ := trace.continuation
    have same := (resOwner note).trans ((expectedOwner meet).trans (innerOwner trace.body inner))
    obtain ⟨room,found⟩ := here.path.receiverName here.selected here.finalState here.finish.body
      step.2 later same scan
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    have marked : Frame st b Γ {c with met := mark} :=
      { here.toFrame with scope := ⟨here.scope.receiver,here.scope.visible⟩ }
    obtain ⟨σ,lay,translated⟩ := lexicalRead (k := k) (Φ := Ψ) marked plain found hit
    rw [here.finalState,typed,step.1] at layout
    cases lay.symm.trans layout
    obtain ⟨recv,ok⟩ := translated
    exact ⟨recv,ok,GetterInline.bindingType.localPath (c := {c with met := mark}) plain found ok⟩

/-- Connect the final field write to the receiver visit. Nested
blocks may have left the lexical scope that supplied the variable. -/
theorem BodyUse.getterBinding {Φ : FnTyEnv} {Γ : TyEnv} {result out j parent}
    {τ ρ : Ty} {recv : Tm Φ Γ ρ}
    (here : BodyUse rs (d+1) b (.mk (.field x f) s) w v z result out (parent+1) Φ Γ c τ)
    (site : GetterSite c d b x f v z n id key ρ)
    (scan : BodyLimits.Scanned j c n (.value x))
    (translated : tr n Φ Γ c x = .ok ⟨ρ,recv⟩)
    (shape : BindingOperand c b x) : GetterInline.bindingType recv = ρ := by
  obtain ⟨y,a,child,ty,note⟩ := site.child
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  have post := ((Pass.Safe.noteRes _ _).progress (b := true) note).during
  have later := post.trans (here.path.afterExit here.selected here.finish.body)
  exact shape.precise checked here.selected here.toFrame (here.path.facts here.selected)
    here.path.anchored.field child (by rw [ty]; exact BodyRecords.nominalSource) later scan translated

/-- The retry reads self or a local under the extended function
environment. Only computed receivers need another translation proof. -/
theorem BodyUse.replayGetter {Φ : FnTyEnv} {Γ : TyEnv} {result out j parent}
    {τ ρ σ ret : Ty} {mark : Option (Nat × Nat × Nat)}
    (here : BodyUse rs (d+1) b (.mk (.field x f) s) w v z result out (parent+1) Φ Γ c τ)
    (site : GetterSite c d b x f v z n id key ρ)
    (scan : BodyLimits.Scanned j c (n-1) (.value x))
    (rest : ¬ BodyRecords.DirectOperand b x →
      ∃ t, tr (n-1) (Φ.extend key σ ret) Γ {c with met := mark} x = .ok ⟨ρ,t⟩) :
    ∃ t, tr (n-1) (Φ.extend key σ ret) Γ {c with met := mark} x = .ok ⟨ρ,t⟩ := by
  by_cases direct : BodyRecords.DirectOperand b x
  · obtain ⟨y,a,child,ty,note⟩ := site.child
    have plain := here.path.receiverPlain here.selected child ty (here.path.fieldBase here.selected child) scan
    exact (here.directGetter child note (by rw [ty]; exact site.layout) scan
      (direct.receiver plain)).imp fun _ pass => pass.1
  exact rest direct

/-- The field encloses the original receiver check. Its resolution
write connects the child exit to the enclosing post-state, even for
a converted parent. Replay uses the retry's scan and marker. -/
theorem BodyUse.replayComputed {Φ : FnTyEnv} {Γ : TyEnv} {result out j parent}
    {τ ρ σ ret : Ty} {mark : Option (Nat × Nat × Nat)}
    (here : BodyUse rs (d+1) b (.mk (.field x f) s) w v z result out (parent+1) Φ Γ c τ)
    (site : GetterSite c d b x f v z n id key ρ)
    (scan : BodyLimits.Scanned j c (n-1) (.value x))
    (rest : ¬ ReplayOperand b c x →
      ∃ t, tr (n-1) (Φ.extend key σ ret) Γ {c with met := mark} x = .ok ⟨ρ,t⟩) :
    ∃ t, tr (n-1) (Φ.extend key σ ret) Γ {c with met := mark} x = .ok ⟨ρ,t⟩ := by
  by_cases chain : ReplayOperand b c x
  · obtain ⟨y,a,child,ty,note⟩ := site.child
    obtain ⟨_,_,checked⟩ := here.path.checkedModel
    have post := ((Pass.Safe.noteRes _ _).progress (b := true) note).during
    have later := post.trans (here.path.afterExit here.selected here.finish.body)
    exact (chain.ready (Φ := Φ.extend key σ ret) checked here.selected here.toFrame
      (here.path.facts here.selected) (mark := mark) .free here.path.anchored.field child later
      (ρ := ρ) (by rw [ty]; exact site.layout) scan (Nat.le_refl _)).1
  exact rest chain

/-- Inlining consumes the exact translated receiver. The remaining
receiver premise applies only outside the two direct forms. -/
theorem BodyUse.getterArguments {Φ : FnTyEnv} {Γ : TyEnv} {result out j parent} {τ ρ : Ty}
    {mark : Option (Nat × Nat × Nat)}
    (here : BodyUse rs (d+1) b (.mk (.field x f) s) w v z result out (parent+1) Φ Γ c τ)
    (base : ∃ y a, (Check.exprAt d x none).run b = .ok (y,a) ∧ y.ty = .def_ id ∧
      (Check.noteRes f.span (.fn key)).run a = .ok ((),z))
    (layout : Front.lay c.st Front.layDepth (.def_ id) = some ρ)
    (scan : BodyLimits.Scanned j c n (.value x))
    (rest : c.wantAtRec c.unit x.sp = none →
      BodyRecords.PendingCall Φ Γ {c with met := mark} b n x key ρ τ) :
    ∃ recv, tr n Φ Γ {c with met := mark} x = .ok ⟨ρ,recv⟩ ∧
      ∃ t, inlineFn n Φ Γ {c with met := mark} key (some ⟨ρ,recv⟩) (some x) [] = .ok ⟨τ,t⟩ := by
  obtain ⟨y,a,child,ty,note⟩ := base
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  have plain := here.path.anchored.field.nominalPlain checked here.selected here.toFrame child ty scan
  have rest := rest plain
  have value : ∃ recv, tr n Φ Γ {c with met := mark} x = .ok ⟨ρ,recv⟩ := by
    by_cases direct : BodyRecords.DirectOperand b x
    · exact (here.directGetter (mark := mark) child note (by rw [ty]; exact layout) scan
        (direct.receiver plain)).imp fun _ pass => pass.1
    exact rest.receiver direct
  obtain ⟨recv,term⟩ := value
  exact ⟨recv,term,rest.invoke recv term⟩


/-- A resolved, converted field needs only the pending call. It uses
one step for conversion and one for dispatch. A stored field or other
syntax still needs its own translation under the installed marker. -/
theorem BodyUse.markedFields {Φ : FnTyEnv} {Γ : TyEnv} {result out dst kind} {τ : Ty}
    (here : BodyUse rs (d+1) b (.mk kind s) w v z result out (n+2) Φ Γ c τ)
    (trace : ScanTrace rs c) (want : c.wantAtRec c.unit s = some dst)
    (rest :
      let marked := {c with met := some (c.unit,s.lo,s.hi)}
      let raw := ∃ t, tr (n+1) Φ Γ marked (.mk kind s) = .ok ⟨τ,t⟩
      match kind with
      | .field x f =>
        if c.resAtRec c.unit f.span = none then raw else
          ∀ {id key ρ}, GetterSite c d b x f v z n id key ρ →
            c.wantAtRec c.unit x.sp = none → BodyRecords.PendingCall Φ Γ marked b n x key ρ τ
      | _ => raw) :
    ∃ t, tr (n+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk kind s) = .ok ⟨τ,t⟩ := by
  dsimp only at rest
  split at rest
  · split at rest
    · exact rest
    rename_i here present
    refine here.getterTerm (k := n) (mark := some (c.unit,s.lo,s.hi)) trace
      (by simp [BodyLimits.Failure.charge,want]) (.inr rfl) present ?_
    intro id key ρ site
    obtain ⟨_,_,_,seen,_⟩ := site.scanned
    exact here.getterArguments (mark := some (c.unit,s.lo,s.hi)) site.child site.layout seen
      (rest site)
  · exact rest

/-- The records lane's pending call uses its own Visit. The expression
induction has both full and inner checks, so use its smaller checked
child at the same getter budget to fill the receiver side. -/
theorem BodyUse.pendingGetter {Φ : FnTyEnv} {Γ : TyEnv} {result out j} {τ ρ : Ty}
    (here : BodyUse rs (d+1) b (.mk (.field x f) s) w v z result out (n+1) Φ Γ c τ)
    (go : Descent rs d Φ Γ c)
    (base : ∃ y a, (Check.exprAt d x none).run b = .ok (y,a) ∧ y.ty = .def_ id ∧
      (Check.noteRes f.span (.fn key)).run a = .ok ((),z))
    (layout : Front.lay c.st Front.layDepth (.def_ id) = some ρ)
    (plain : c.wantAtRec c.unit s = none) (hit : c.resAtRec c.unit f.span = some (.fn key))
    (scan : BodyLimits.Scanned j c n (.value x))
    (invoke : ∀ recv : Tm Φ Γ ρ, tr n Φ Γ c x = .ok ⟨ρ,recv⟩ →
      ∃ t, inlineFn n Φ Γ c key (some ⟨ρ,recv⟩) (some x) [] = .ok ⟨τ,t⟩) :
    BodyRecords.PendingCall Φ Γ c b n x key ρ τ := by
  obtain ⟨y,a,child,ty,_⟩ := base
  have path := VisitPath.getterReceiver here.path plain hit scan
  rw [here.finalState] at layout
  exact ⟨fun _ => go.child (Nat.le_refl _) path here.toFrame child
    (fun _ _ _ _ => by rw [ty]; exact layout),invoke⟩
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
