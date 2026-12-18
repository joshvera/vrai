import Pipeline.Surface.Tr.Whole.Records.BodyStmtCost
import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks
import Pipeline.Surface.Tr.Whole.Records.BodyDispatch
import Pipeline.Surface.Tr.Families.Records
import Pipeline.Surface.Tr.Families.Flat
import Pipeline.Surface.Tr.Model

/-! F0019, #440. Records and pattern matching, first checkpoint.
The completed lemmas and induction principles are audited in WholeBodyRecordsTest. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open Pipeline.Surface.Front (CTy)

variable {st : St} {rs : BodyLimits.RequestRoots st}
  {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {τ σ : Ty}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {d k : Nat} {sp : Span} {before after : St} {want : Option CTy} {v : V}

open BodyStmt (Ready letEnv wrapAction StmtReached)

section
variable {c : Cx} {b : St} {fuel : Nat}

/-- Statement selection ran before the translator installed any
conversion marker. Keep that same scan during receiver descent. -/
def ValueScan.scanCx (c : Cx) : Cx := BodyStmt.scanCx {c with met := none}

private theorem unmarkedRequest {step r} (req : BodyEntry.Requested rs step r c) :
    c.met = none := by
  have bound : c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn → c.met = none := by
    rintro rfl
    unfold Cx.bindState
    split <;> rfl
  cases step with
  | false => exact bound req.2
  | true =>
    rcases req with ⟨_,_,rfl⟩ | ⟨_,_,ctx⟩
    · rfl
    exact bound ctx

theorem ValueScan.unmarkedStatements {tail step ss}
    (path : BodyStmt.StmtPath rs tail step d b ss fuel Γ c) : c.met = none := by
  induction path with
  | root entry _ => exact unmarkedRequest entry.requested
  | suffix _ _ move ih => exact (congrArg Cx.met (BodyStmt.moveCaller move)).trans ih

theorem ValueScan.atStatement {tail step ss}
    (path : BodyStmt.StmtPath rs tail step d b ss fuel Γ c) :
    ValueScan.scanCx c = BodyStmt.scanCx c := by
  unfold ValueScan.scanCx
  rw [← ValueScan.unmarkedStatements path]

end

/-- Coverage may return a later visit of this key. Only the committed
visit fixes the state at the head of the record's enclosing block. -/
theorem committedVisit {g : Graph} {model : String} {step : Bool} {root : BodyLimits.Root}
    {sig : BodyHistory.Signature}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs step root before cx)
    (found : BodyHistory.signature (st.callables.get? root.key) = some sig) :
    ∃ w : BodyHistory.History g model st, ∃ j q,
      BodyHistory.At w j q ∧ q.key = root.key ∧ q.item = root.fn ∧
      q.start.cur = root.unit ∧ q.sig = sig ∧ BodyStmt.BlockTrace q ∧
      BodyEntry.CommittedEntry st root.key q.start (.graph g model) ∧
      Check.enter.run q.start = .ok ((),before) := by
  obtain ⟨w,_⟩ := checkedReached hc
  obtain ⟨i,p,position,key⟩ := BodyHistory.callableCoverage w selected found
  obtain ⟨j,q,atQ,qKey,committed,checked⟩ := (BodySound.dispatch position).2
  rw [key] at qKey committed
  have decl := BodyHistory.declarationPreservation selected atQ
  have item := decl.item
  have fn := decl.callable
  rw [qKey,entry.installed] at item
  rw [qKey,found] at fn
  obtain ⟨body,unit⟩ := Prod.mk.inj (Option.some.inj item.symm)
  have same := BodyHistory.recordingStartOfStable (w := w) (BodyHistory.resolvedInputStability w)
  have state : BodyEntry.CommittedEntry st root.key q.start := by
    refine ⟨⟨_,w.info,w.final,rfl,?_,w.output⟩,?_⟩
    · rw [← same]; exact w.run
    · have h := committed.atEntry
      rw [BodyEntry.entryAt,BodyEntry.Recording.input,w.input,BodyHistory.okBind] at h
      rw [BodyEntry.entryAt,BodyEntry.Recording.input,BodyHistory.okBind,← same]
      exact h
  obtain ⟨start,finish,original,_,_,_,_,entered,_⟩ := entry.block
  rw [BodyEntry.entryUnique original state] at entered
  exact ⟨w,j,q,atQ,qKey,body,unit,Option.some.inj fn.symm,checked,committed,entered⟩

/-- The checker and translator both have an empty product, with no child reads. -/
theorem emptyTuple (run : (Check.exprBodyAt (d+1) (.mk (.tuple []) sp) want).run before =
    .ok (v,after)) (plain : cx.wantAtRec cx.unit sp = none) :
    before = after ∧ v.ty = .tuple [] ∧
    ∃ t, tr (k+2) Φ Γ cx (.mk (.tuple []) sp) = .ok ⟨Front.tupTy [],t⟩ := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  change Except.ok (ε := Check.Diag)
    (({ ty := .tuple [], plain := .pack [] } : V),before) = .ok (v,after) at run
  cases run
  refine ⟨rfl,rfl,Tm.tup [] [] rfl,?_⟩
  rw [tr,plain]
  simp only [trList]
  rfl

theorem tupleCons {e : SExpr} {es : List SExpr} {a : STm Φ Γ} {xs : List (STm Φ Γ)}
    (first : tr k Φ Γ cx e = .ok a) (rest : trList k Φ Γ cx es = .ok xs) :
    trList (k+1) Φ Γ cx (e::es) = .ok (a::xs) := by
  rw [trList,first,rest]
  rfl

theorem emptyRecord {id : Nat} {name : String}
    (layout : Families.Records.Layout cx sp id name [] [])
    (p : _root_.Surface.Path) (args : List TypeExpr) :
    ∃ t, tr (k+2) Φ Γ cx (.mk (.struct p args [] none) sp) = .ok ⟨Front.tupTy [],t⟩ :=
  ⟨_,Families.Records.construct layout .nil p args⟩

set_option maxHeartbeats 1500000 in
/-- A nullary variant may have siblings with nonempty payloads. -/
theorem nullaryAt {ts : List Ty} {i : Nat} (slot : ts[i]? = some .bool) :
    ∃ t : Tm Φ Γ (Front.sumTy ts), nullary ts i = .ok t := by
  unfold nullary
  induction ts generalizing i with
  | nil => simp at slot
  | cons a ts ih =>
    cases ts with
    | nil =>
      cases i with
      | zero =>
        have eq : a = .bool := by simpa using slot
        subst a
        exact ⟨Tm.boolLit false,rfl⟩
      | succ i => simp at slot
    | cons b ts =>
      cases i with
      | zero =>
        have eq : a = .bool := by simpa using slot
        subst a
        exact ⟨Tm.inl (Front.sumTy (b::ts)) (Tm.boolLit false),rfl⟩
      | succ i =>
        have tail : (b::ts)[i]? = some .bool := by simpa using slot
        obtain ⟨t,run⟩ := ih tail
        let liftRight : E (Tm Φ Γ (Front.sumTy (b::ts))) →
            E (Tm Φ Γ (Front.sumTy (a::b::ts))) :=
          fun child => do return Tm.inr a (← child)
        exact ⟨Tm.inr a t,congrArg liftRight run⟩

theorem constructorPath {c : CTy} {ts : List Ty} {i : Nat} {s : Span}
    (recorded : cx.res s = .ok (.ctor c i))
    (payloads : cx.payloadTys c = .ok ts) (slot : ts[i]? = some .bool) :
    ∃ t, trPath (k+1) Φ Γ cx s sp = .ok ⟨Front.sumTy ts,t⟩ := by
  obtain ⟨t,hit⟩ := nullaryAt (Φ := Φ) (Γ := Γ) slot
  refine ⟨t,?_⟩
  rw [trPath,recorded]
  simp only [Bind.bind,Except.bind,payloads,hit]
  rfl

theorem component {e : SExpr} {is : Span} {cs : List CTy} {ts : List Ty} {i : Nat}
    {u : Tm Φ Γ (Front.tupTy ts)} {a : STm Φ Γ}
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.checkTy e.sp = .ok (.tuple cs))
    (layout : cs.mapM cx.lay = .ok ts) (child : trAt k Φ Γ cx (Front.tupTy ts) e = .ok u)
    (slot : Tm.field ts i u = .ok a) :
    tr (k+1) Φ Γ cx (.mk (.component e i is) sp) = .ok a := by
  rw [tr,plain]
  simp only [Bind.bind,Except.bind,read,layout,child,slot]

theorem storedField {e : SExpr} {f : Ident} {c : CTy} {fs : List Check.Field}
    {ts : List Ty} {i : Nat} {u : Tm Φ Γ (Front.tupTy ts)} {a : STm Φ Γ}
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.checkTy e.sp = .ok c)
    (ordinary : readsHandler cx c = .ok ()) (decl : cx.structFields c = .ok fs)
    (layout : fs.mapM (cx.lay ·.ty) = .ok ts)
    (index : fs.findIdx? (·.name == f.text) = some i)
    (child : trAt k Φ Γ cx (Front.tupTy ts) e = .ok u) (slot : Tm.field ts i u = .ok a) :
    tr (k+1) Φ Γ cx (.mk (.field e f) sp) = .ok a := by
  rw [tr,plain]
  simp only [Bind.bind,Except.bind,read,ordinary,decl,layout,index,child,slot]

/-- Both bound expressions are translated in the retained recording owner. -/
theorem boundChild {key : String} {e : SExpr} {u : Nat} {adjust : Bool} {a : Tm Φ Γ .int}
    (recorded : cx.st.boundExprs.get? key = some (e,u,adjust))
    (child : trAt k Φ Γ { cx with
      unit := u, key := cx.st.boundOwner key, locals := [], self := none } .int e = .ok a) :
    trBound (k+1) Φ Γ cx key = .ok (a,adjust) := by
  rw [trBound]
  simp only [recorded,child,Bind.bind,Except.bind] <;> rfl

theorem rangeField {main : Nat} {lo hi : String} {x : SOpen Φ}
    {l h a : Tm Φ Γ .int} {excl : Bool}
    (lower : trBound 1000 Φ Γ cx lo = .ok (l,false))
    (upper : trBound 1000 Φ Γ cx hi = .ok (h,excl))
    (field : x Γ = .ok ⟨.int,a⟩) :
    ∃ p, tyOk cx main (k+1) (.range lo hi) x = .ok (some p) ∧
      p Γ = .ok (Tm.mem a (Tm.rangeSet (if excl then exclBounds l h else (l,h)).1
        (if excl then exclBounds l h else (l,h)).2)) := by
  let p : Open Φ .bool := fun Δ => do
    let (left,_) ← trBound 1000 Φ Δ cx lo
    let (right,adj) ← trBound 1000 Φ Δ cx hi
    let (left,right) := if adj then exclBounds left right else (left,right)
    return Tm.mem (← (← x Δ).at .int "an integer") (Tm.rangeSet left right)
  refine ⟨p,by rw [tyOk]; rfl,?_⟩
  unfold p
  rw [lower,upper,field]
  simp only [Bind.bind,Except.bind] <;>
    cases (if excl then exclBounds l h else (l,h)) <;> rfl

abbrev Arms := List _root_.Surface.Arm

/-- Translation of a checked pattern must yield usable lets, not just a
condition. The arm sees exactly the result of those lets. -/
def Matched (Γ : TyEnv) (c : Cx) (n : Nat) (p : Pattern) (t : CTy)
    (u : Open Φ σ) : Prop :=
  ∃ r, matchPat .testing n c p t σ u = .ok r ∧ Ready r.lets Γ ∧ ∃ a, r.cond Γ = .ok a

variable {u : Open Φ σ} {t : CTy} {p : Pattern} {arms : Arms}

theorem wildcard : Matched Γ cx (k+1) (.mk .wild sp) t u := by
  refine ⟨⟨trueO,true,[],cx⟩,?_,True.intro,Tm.boolLit true,rfl⟩
  rw [matchPat]
  rfl

theorem namePattern {q : _root_.Surface.Path}
    (free : ctorOf cx t q = .ok none)
    (shape : (∃ pos, q = ⟨[],pos⟩) ∨ ∃ x pos, q = ⟨[x],pos⟩)
    (read : ∃ a, u Γ = .ok a) :
    Matched Γ cx (k+1) (.mk (.path q) sp) t u := by
  let name := Check.pathText q
  refine ⟨⟨trueO,true,[⟨cx.name name,σ,u⟩],cx.bind name⟩,?_,
    ⟨read,True.intro⟩,Tm.boolLit true,rfl⟩
  rcases shape with ⟨pos,rfl⟩ | ⟨x,pos,rfl⟩ <;>
    rw [matchPat] <;> simp only [free] <;> rfl

theorem boolPattern {input : Open Φ .bool} {x : Tm Φ Γ .bool}
    (read : input Γ = .ok x) (b : Bool) :
    Matched Γ cx (k+1) (.mk (.bool b) sp) t input := by
  let test : Open Φ .bool := fun Δ => do
    return Tm.eq (← (← input Δ).at? .bool "a boolean") (Tm.boolLit b)
  refine ⟨⟨test,false,[],cx⟩,?_,True.intro,Tm.eq x (Tm.boolLit b),?_⟩
  · rw [matchPat]; rfl
  · change test Γ = _
    unfold test
    rw [read]
    rfl

theorem intPattern {input : Open Φ .int} {x : Tm Φ Γ .int}
    (read : input Γ = .ok x) (i : Int) :
    Matched Γ cx (k+1) (.mk (.int i) sp) t input := by
  let test : Open Φ .bool := fun Δ => do
    return Tm.eq (← (← input Δ).at? .int "an integer") (Tm.intLit i)
  refine ⟨⟨test,false,[],cx⟩,?_,True.intro,Tm.eq x (Tm.intLit i),?_⟩
  · rw [matchPat]; rfl; simp
  · change test Γ = _
    unfold test
    rw [read]
    rfl

theorem fixedPattern {s w} {input : Open Φ (.bv s w)} {x : Tm Φ Γ (.bv s w)}
    (read : input Γ = .ok x) (i : Int) (fits : inBvBounds s w i = true) :
    Matched Γ cx (k+1) (.mk (.int i) sp) t input := by
  let test : Open Φ .bool := fun Δ => do
    return Tm.eq (← (← input Δ).at? (.bv s w) "a fixed-width integer") (← checkedBvLit s w i)
  refine ⟨⟨test,false,[],cx⟩,?_,True.intro,Tm.eq x (Tm.bvLit s w i),?_⟩
  · rw [matchPat]; rfl
  · change test Γ = _
    unfold test
    simp only [read,checkedBvLit,fits,↓reduceIte,Bind.bind,Except.bind,Tm.at?,dite_eq_left rfl,pure,Except.pure] <;> rfl

theorem noFields {ts : List Ty} {input : Open Φ (Front.tupTy ts)} (r : PRes Φ) :
    subPats .testing (k+1) cx ts input [] r = .ok r := by
  rw [subPats]; rfl

theorem binderWild :
    bindPat (Φ := Φ) k cx (.mk .wild sp) t σ = .ok (cx.name "_",[],cx.bind "_") := rfl

theorem binderName (x : Ident) (s : Span) :
    bindPat (Φ := Φ) k cx (.mk (.path ⟨[x],s⟩) sp) t σ =
      .ok (cx.name x.text,[],cx.bind x.text) := rfl

theorem valueEnd :
    trArmsSeq (k+1) Φ Γ cx τ t σ u [] =
      .ok (Tm.mapIdx (Tm.mapEmpty .bool τ) (Tm.boolLit false)) := by
  rw [trArmsSeq]; rfl

theorem actionEnd :
    trArmsSeqA (k+1) Φ Γ cx F alg out t σ u [] =
      .ok (alg.req (Tm.unreachable .bool) (alg.any [])) := by
  rw [trArmsSeqA]; rfl

/-- Action analogue of Families.Matching.Ordered. The body is translated
in r.cx and only the failure branch goes back to the outer scope. -/
theorem actionCons {r : PRes Φ} {body : SExpr} {a : Tm Φ Γ .bool}
    (single : ∀ ps s, p ≠ Pattern.mk (.or ps) s)
    (pattern : matchPat .testing k cx p t σ u = .ok r)
    (ready : Ready r.lets Γ)
    (child : ∃ b, trA k Φ (letEnv r.lets Γ) r.cx F alg out body = .ok b)
    (test : r.cond Γ = .ok a)
    (later : r.isTrue = false → ∃ b, trArmsSeqA k Φ Γ cx F alg out t σ u arms = .ok b) :
    ∃ b, trArmsSeqA (k+1) Φ Γ cx F alg out t σ u (.mk p body sp :: arms) = .ok b := by
  obtain ⟨b,done⟩ := wrapAction (alg := alg)
    (body := fun Δ => trA k Φ Δ r.cx F alg out body) ready child
  rw [trArmsSeqA]
  · cases yes : r.isTrue with
    | true =>
      simp only [pattern,Bind.bind,Except.bind,done,yes,↓reduceIte]
      exact ⟨b,rfl⟩
    | false =>
      obtain ⟨tail,rest⟩ := later yes
      simp only [pattern,Bind.bind,Except.bind,done,yes,Bool.false_eq_true,↓reduceIte,test,rest]
      exact ⟨_,rfl⟩
  · exact single

theorem guardPattern {r : PRes Φ} {e tail : SExpr} {ss : List SStmt}
    {a : Tm Φ Γ σ} {cond : Tm Φ (Γ.extend (cx.temp "l") σ) .bool}
    (read : cx.checkTy e.sp = .ok t) (rhs : tr k Φ Γ cx e = .ok ⟨σ,a⟩)
    (pat : matchPat (Φ := Φ) .testing k cx.deeper p t σ (fun _ => varAt (cx.temp "l") σ) = .ok r)
    (test : r.cond (Γ.extend (cx.temp "l") σ) = .ok cond)
    (ready : Ready r.lets (Γ.extend (cx.temp "l") σ))
    (child : ∃ b, trBlockA k Φ (letEnv r.lets (Γ.extend (cx.temp "l") σ))
      r.cx F alg out ss tail = .ok b) :
    ∃ b, trBlockA (k+1) Φ Γ cx F alg out (.requireLet p e sp :: ss) tail = .ok b := by
  obtain ⟨b,done⟩ := wrapAction (alg := alg)
    (body := fun Δ => trBlockA k Φ Δ r.cx F alg out ss tail) ready child
  rw [trBlockA.eq_def]
  simp only [read,rhs,Bind.bind,Except.bind,pat,test,done]
  exact ⟨_,rfl⟩

/-- A prefix fixes the state of a tuple child, including all earlier writes. -/
def componentChecks (xs : List SExpr) (w : Option CTy) : List (SExpr × Option CTy) :=
  let wants : List (Option CTy) := match w with
    | some (.tuple ts) => if ts.length == xs.length then ts.map some else xs.map fun _ => none
    | _ => xs.map fun _ => none
  xs.zip wants

/-- Only an actual non-variable translation of the post-row spread
introduces a temporary. The caller's path bounds the translation budget. -/
inductive ComputedBase (Γ : TyEnv) (c : Cx) (d : Nat) (b : St) (p : _root_.Surface.Path)
    (args : List TypeExpr) (gs : Families.Records.Entries) (s : Span) (w : Option CTy)
    (spread : SExpr) (τ : Ty) (fuel : Nat) : Prop where
  | checked {m id k Φ} {term : Tm Φ Γ τ}
      (last : CheckedSpread d b p args gs s w m spread id)
      (layout : c.lay (.def_ id) = .ok τ) (fits : k+2 ≤ fuel)
      (run : trAt (k+1) Φ Γ c τ spread = .ok term)
      (nonvar : ∀ v, term.e ≠ .var v) :
      ComputedBase Γ c d b p args gs s w spread τ fuel

/-- The recorded destination fixes both the translation marker and
the extra unit spent before descending to the children. -/
inductive ValueEntry (c : Cx) (s : Span) : Option (Nat × Nat × Nat) → Nat → Prop where
  | plain (absent : c.wantAtRec c.unit s = none) : ValueEntry c s c.met 0
  | marked {dst} (hit : c.wantAtRec c.unit s = some dst) :
      ValueEntry c s (some (c.unit,s.lo,s.hi)) 1

/-- Expression edges from reached statement suffixes. Depth counts
exprAt, including the two recording wrappers. -/
inductive ValuePath (rs : BodyLimits.RequestRoots st) :
    TyEnv → Cx → Nat → St → SExpr → Option CTy → Nat → Prop where
  | predicate {Γ c i b e n} (site : StmtReached rs false i b [] e n Γ c) :
      ValuePath rs Γ c i b e (some .bool) n
  | returned {Γ c i b z n} {e : SExpr} (site : StmtReached rs true (i+1) b [] e (n+1) Γ c)
      (ordinary : match e.k with
        | .any .. | .block .. | .if_ .. | .match_ .. | .random .. => False
        | _ => True)
      (probe : (Check.actionCallAt i e).run b = .ok (none,z)) :
      ValuePath rs Γ c i z e (some rs.state) n
  | rhs {Γ c i b p ann e s ss tail n w u}
      (site : StmtReached rs false i b (.let_ p ann e s :: ss) tail (n+1) Γ c)
      (annotation : (ann.mapM (Check.tyAt i)).run b = .ok (w,u)) :
      ValuePath rs Γ c i u e w n
  | guard {Γ c i b e s ss tail n}
      (site : StmtReached rs true (i+1) b (.require e s :: ss) tail (n+1) Γ c) :
      ValuePath rs Γ c i b e (some .bool) n
  | scrutinee {Γ c i b e as_ s w n mark fee}
      (parent : ValuePath rs Γ c (i+3) b (.mk (.match_ e as_) s) w (n+(1+fee)))
      (entry : ValueEntry c s mark fee) :
      ValuePath rs Γ {c with met := mark} i b e none n
  | field {Γ c i b e f s w n}
      (parent : ValuePath rs Γ c (i+3) b (.mk (.field e f) s) w (n+2))
      (plain : c.wantAtRec c.unit s = none)
      (stored : c.resAtRec c.unit f.span = none) :
      ValuePath rs Γ c i b e none n
  | markedField {Γ c i b e f s w n dst}
      (parent : ValuePath rs Γ c (i+3) b (.mk (.field e f) s) w (n+3))
      (hit : c.wantAtRec c.unit s = some dst)
      (stored : c.resAtRec c.unit f.span = none) :
      ValuePath rs Γ {c with met := some (c.unit,s.lo,s.hi)} i b e none n
  | getter {Γ c i b e f s w n key}
      (parent : ValuePath rs Γ c (i+3) b (.mk (.field e f) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none)
      (resolved : c.resAtRec c.unit f.span = some (.fn key)) :
      ValuePath rs Γ c i b e none n
  | markedGetter {Γ c i b e f s w n key dst}
      (parent : ValuePath rs Γ c (i+3) b (.mk (.field e f) s) w (n+2))
      (hit : c.wantAtRec c.unit s = some dst)
      (resolved : c.resAtRec c.unit f.span = some (.fn key)) :
      ValuePath rs Γ {c with met := some (c.unit,s.lo,s.hi)} i b e none n
  | component {Γ c i b e j pos s w n}
      (parent : ValuePath rs Γ c (i+3) b (.mk (.component e j pos) s) w (n+2))
      (plain : c.wantAtRec c.unit s = none) :
      ValuePath rs Γ c i b e none n
  | markedComponent {Γ c i b e j pos s w n dst}
      (parent : ValuePath rs Γ c (i+3) b (.mk (.component e j pos) s) w (n+3))
      (hit : c.wantAtRec c.unit s = some dst) :
      ValuePath rs Γ {c with met := some (c.unit,s.lo,s.hi)} i b e none n
  | spread {Γ c i b p args gs s w n m e id}
      (parent : ValuePath rs Γ c (i+4) b (.mk (.struct p args gs (some e)) s) w (n+2))
      (plain : c.wantAtRec c.unit s = none)
      (last : CheckedSpread i b p args gs s w m e id) :
      ValuePath rs Γ c i m e (some (.def_ id)) n
  | written {Γ c i b p args gs base s w n u x e g}
      (parent : ValuePath rs Γ c (i+4) b (.mk (.struct p args gs base) s) w (n+4))
      (plain : c.wantAtRec c.unit s = none)
      (field : WrittenField i b p args gs base s w u x e g) :
      ValuePath rs Γ c i u e (some g.ty) n
  | computed {Γ c i b p args gs spread s w n u x e g τ}
      (parent : ValuePath rs Γ c (i+4) b (.mk (.struct p args gs (some spread)) s) w (n+4))
      (plain : c.wantAtRec c.unit s = none)
      (field : WrittenField i b p args gs (some spread) s w u x e g)
      (held : ComputedBase Γ c i b p args gs s w spread τ (n+4)) :
      ValuePath rs (Γ.extend (c.temp "base") τ) c.deeper i u e (some g.ty) n
  | firstField {Γ c i b e f fs s w n owner} {id : Nat} {name : String}
      {decls : List Check.Field} {field : Check.Field}
      (parent : ValuePath rs Γ c (i+4) b
        (.mk (.struct owner [] ((f,some e)::fs) none) s) w (n+4))
      (plain : c.wantAtRec c.unit s = none)
      (record : b.types[id]? = some ⟨name,.struct decls⟩)
      (resolved :
        (∃ x, owner.segments = [x] ∧ x.text = "Self" ∧ b.body.owner = some (.def_ id)) ∨
        (∃ u x, (Check.scopedPath owner).run b = .ok ((u,[x]),b) ∧
          x.text ≠ "Self" ∧ b.genericStructs.contains (b.units[u]!.pre ++ x.text) = false ∧
          b.names.get? (b.units[u]!.pre ++ x.text) = some (.def_ id)))
      (slot : decls.find? (·.name == f.text) = some field) :
      ValuePath rs Γ c i b e (some field.ty) n
  | element {Γ c i b xs s w n e a z vs} {pre rest : List (SExpr × Option CTy)}
      {mark fee}
      (parent : ValuePath rs Γ c (i+3) b (.mk (.tuple xs) s) w (n+2+pre.length+fee))
      (entry : ValueEntry c s mark fee)
      (position : componentChecks xs w = pre ++ (e,a)::rest)
      (earlier : (pre.mapM fun x => Check.exprAt i x.1 x.2).run b = .ok (vs,z)) :
      ValuePath rs Γ {c with met := mark} i z e a n

structure Visit (rs : BodyLimits.RequestRoots st) (d : Nat) (b : St) (e : SExpr)
    (w : Option CTy) (raw : V) (mid : St) (result : V) (z : St)
    (fuel : Nat) (Γ : TyEnv) (c : Cx) (τ : Ty) : Prop where
  checked : ∃ g m, Check.checkModel g m true = .ok st
  clear : BodyLimits.scan st = .ok ()
  path : ValuePath rs Γ c (d+2) b e w fuel
  frame : BodyStmt.Frame b Γ c
  finalState : c.st = st
  site : BodyLimits.site c e.sp = .ok ()
  body : (Check.exprBodyAt d e w).run b = .ok (raw,mid)
  recorded : ∃ q, (Check.exprInnerAt (d+1) e w).run b = .ok (raw,q) ∧
    (Check.expectedV e raw w).run q = .ok (result,z)
  effective : (Check.exprAt (d+2) e w).run b = .ok (result,z)
  layout : Front.lay st Front.layDepth result.ty = some τ

/-- Scoped checker calls preceding the selected step arm. -/
def stepPrefix (d : Nat) (t state : CTy) (xs : Arms) : Check.M Unit := do
  for .mk p x _ in xs do
    Check.scope do
      let _ ← Check.patternAt d p t none
      Check.stepBranchAt d x state

/-- Replay inference order through the requested arm, including the
needsContext probes before the first pattern. -/
private def armStart (d : Nat) (t : CTy) (want : Option CTy) (xs : Arms)
    (index : Nat) : Check.M St := do
  let mut order := List.range xs.length
  if want.isNone then
    if let some i ← order.findM? fun i => do
        let .mk _ body _ := xs[i]!
        return !(← Check.needsContext body) then
      order := i :: order.filter (· != i)
  let mut w := want
  for i in order do
    if i == index then
      Check.enter
      return ← get
    let .mk pat body _ := xs[i]!
    let result ← Check.scope do
      let _ ← Check.patternAt d pat t none
      Check.exprAt d body w
    if w.isNone then w := some (Check.siblingTy result.ty)
  Check.err default "missing arm"

/-- Match patterns start after the actual scrutinee and scope entry.
A require-let stays in the enclosing scope. A nested tuple starts after
the earlier pattern results, with no invented suffix state. -/
inductive PatternPath (rs : BodyLimits.RequestRoots st) :
    Nat → St → Pattern → CTy → Prop where
  | guard {i b c p e s ss tail n Γ v m}
      (site : StmtReached rs true (i+1) b (.requireLet p e s :: ss) tail n Γ c)
      (value : (Check.exprAt i e none).run b = .ok (v,m)) :
      PatternPath rs i m p v.ty
  | step {i b c e s p x a pre rest n Γ v m q z}
      (site : StmtReached rs true (i+1) b [] (.mk (.match_ e (pre ++ .mk p x a :: rest)) s) n Γ c)
      (value : (Check.exprAt i e none).run b = .ok (v,m))
      (prior : (stepPrefix i v.ty rs.state pre).run m = .ok ((),q))
      (enter : Check.enter.run q = .ok ((),z)) :
      PatternPath rs i z p v.ty
  | value {Γ c i b e p x a xs s w n v m z} {j : Nat}
      (parent : ValuePath rs Γ c (i+3) b (.mk (.match_ e xs) s) w n)
      (arm : xs[j]? = some (.mk p x a))
      (scrut : (Check.exprAt i e none).run b = .ok (v,m))
      (enter : (armStart i v.ty w xs j).run m = .ok (z,z)) :
      PatternPath rs i z p v.ty
  | tuple {i b xs s ts ps m q a} {pre rest : List (Pattern × CTy)}
      (parent : PatternPath rs (i+1) b (.mk (.tuple xs) s) (.tuple ts))
      (position : xs.zip ts = pre ++ (q,a)::rest)
      (earlier : (pre.mapM fun x => Check.patternAt i x.1 x.2 none).run b = .ok (ps,m)) :
      PatternPath rs i m q a

/-- Both queues expand in source order. Binding agreement for the
body must come from inversion of patternAt at the recorded arm. -/
theorem expandAt {ps : List Pattern} {e : SExpr} {a : Span} :
    trArmsSeq (k+1) Φ Γ cx τ t σ u (.mk (.mk (.or ps) sp) e a :: arms) =
      trArmsSeq k Φ Γ cx τ t σ u (ps.map (_root_.Surface.Arm.mk · e a) ++ arms) ∧
    trArmsSeqA (k+1) Φ Γ cx F alg out t σ u (.mk (.mk (.or ps) sp) e a :: arms) =
      trArmsSeqA k Φ Γ cx F alg out t σ u (ps.map (_root_.Surface.Arm.mk · e a) ++ arms) := by
  constructor
  · rw [trArmsSeq]
  · rw [trArmsSeqA]

/-- Each projection starts in the previous pattern's actual context. -/
theorem subCons {ts : List Ty} {input : Open Φ (Front.tupTy ts)}
    {j : Nat} {rest : List (Nat × Pattern × CTy)} {acc r last : PRes Φ}
    (first : matchPat .testing k acc.cx p t (ts.getD j .bool)
      (fieldO ts j input (ts.getD j .bool)) = .ok r)
    (later : subPats .testing k cx ts input rest
      ⟨(andAlso acc.cond acc.isTrue r.cond r.isTrue).1,
       (andAlso acc.cond acc.isTrue r.cond r.isTrue).2,acc.lets ++ r.lets,r.cx⟩ = .ok last) :
    subPats .testing (k+1) cx ts input ((j,p,t)::rest) acc = .ok last := by
  rw [subPats]
  simp only [first,Bind.bind,Except.bind]
  exact later

/-- All successful pattern checks admit induction at smaller checker depth.
The result and post-state are fixed even for a wildcard. -/
theorem patternInduction (selected : BodyLimits.roots st = .ok rs)
    {result : Check.IPat} (path : PatternPath rs d before p t)
    (run : (Check.patternAt d p t none).run before = .ok (result,after))
    (P : Nat → St → Pattern → CTy → Check.IPat → St → Prop)
    (step : ∀ n b kind s a r z, PatternPath rs (n+1) b (.mk kind s) a →
      (Check.patternAt (n+1) (.mk kind s) a none).run b = .ok (r,z) →
      BodyLimits.SpanInjective st →
      (∀ i, i ≤ n → ∀ b' p' a' r' z', PatternPath rs i b' p' a' →
        (Check.patternAt i p' a' none).run b' = .ok (r',z') → P i b' p' a' r' z') →
      P (n+1) b (.mk kind s) a r z) :
    P d before p t result after := by
  induction d using Nat.strongRecOn generalizing before p t result after with
  | ind n ih =>
    cases n with
    | zero => rw [Check.patternAt] at run; contradiction
    | succ n =>
      cases p with
      | mk kind s =>
        apply step n before kind s t result after path run (BodyLimits.roots_spanInjective selected)
        intro i smaller b q a r z edge child
        exact ih i (Nat.lt_succ_of_le smaller) edge child

/-- The shared path and call dispatch belongs here only at constructors. -/
inductive Form (c : Cx) : ExprKind → Prop where
  | tuple (xs) : Form c (.tuple xs)
  | struct (p args fs base) : Form c (.struct p args fs base)
  | field (e f) : Form c (.field e f)
  | component (e i s) : Form c (.component e i s)
  | matchValue (e xs) : Form c (.match_ e xs)
  | guarded (e xs) : Form c (.guardedMatch e xs)
  | path (p : _root_.Surface.Path) (t i)
      (ctor : c.resAtRec c.unit p.span = some (.ctor t i)) : Form c (.path p)
  | generic (p args member) : Form c (.genericPath p args member)
  | call (e : SExpr) (args) (p : _root_.Surface.Path)
      (callee : e.k = .path p ∨ ∃ ts m, e.k = .genericPath p ts (some m))
      (ctor : (∃ t i, c.resAtRec c.unit p.span = some (.ctor t i)) ∨
        p.segments.map (·.text) = ["Some"]) : Form c (.call e args)

variable {e : SExpr}

/-- Strong induction at the raw checker equation. The motive can retain
the recorded wrappers and the path back to the selected entry. -/
theorem bodyInduction (selected : BodyLimits.roots st = .ok rs)
    (run : (Check.exprBodyAt d e want).run before = .ok (v,after))
    (P : Nat → St → SExpr → Option CTy → V → St → Prop)
    (step : ∀ n b kind s w r m,
      (Check.exprBodyAt (n+1) (.mk kind s) w).run b = .ok (r,m) →
      BodyLimits.SpanInjective st →
      (∀ i, i ≤ n → ∀ b' e' w' v' z',
        (Check.exprBodyAt i e' w').run b' = .ok (v',z') → P i b' e' w' v' z') →
      P (n+1) b (.mk kind s) w r m) :
    P d before e want v after := by
  induction d using Nat.strongRecOn generalizing before e want v after with
  | ind n ih =>
    cases n with
    | zero => rw [Check.exprBodyAt] at run; contradiction
    | succ n =>
      cases e with
      | mk kind s =>
        apply step n before kind s want v after run (BodyLimits.roots_spanInjective selected)
        intro i smaller b x w a m checked
        exact ih i (Nat.lt_succ_of_le smaller) checked

theorem letWild (info : Check.Opaque) :
    Check.letPatternAt (d+1) (.mk .wild sp) t info = Check.bind "_" t := by
  rw [Check.letPatternAt] <;> rfl

theorem letEmpty (info : Check.Opaque) :
    Check.letPatternAt (d+1) (.mk (.tuple []) sp) (.tuple []) info =
      Check.bind "(tuple)" (.tuple []) := by
  rw [Check.letPatternAt] <;> rfl

theorem freshRead (x : Var) :
    ∃ a, varAt (Φ := Φ) (Γ := Γ.extend x τ) x τ = .ok a := by
  let t : Tm Φ (Γ.extend x τ) τ := ⟨.var x, .var (by simp [TyEnv.extend])⟩
  have h : Tm.var (Φ := Φ) (Γ := Γ.extend x τ) x = .ok ⟨τ,t⟩ := by
    unfold Tm.var
    split <;> rename_i he <;> simp [TyEnv.extend] at he
    cases he
    rfl
  refine ⟨t,?_⟩
  rw [varAt,h]
  simp [Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast] <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
