import Pipeline.Surface.Tr.Whole.Records.BodyStmtSpread

/-! F0019, #440. A brace initializer spends an expression step and
a field-list step, including when the field list is empty. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Braces
open _root_.Surface TypedTLA
open BodyLimits (Scanned)
open BodyLimits.Failure (charge)
open Front (lay layDepth)

variable {c : Cx} {s : Span} {n : Nat} {p : _root_.Surface.Path}
  {args : List _root_.Surface.TypeExpr} {gs : Families.Records.Entries} {base : Option SExpr}
  {σ : Ty}

theorem room (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs base) s))) :
    2 ≤ n - charge c s := by
  have visit : ∃ q : BodyLimits.ScanCx, q.toCx = scanCx c ∧
      BodyLimits.Failure.visit (999+1) q n (.value (.mk (.struct p args gs base) s)) = .ok () :=
    ⟨_,rfl,seen⟩
  obtain ⟨q,same,ok⟩ := visit
  apply Classical.byContradiction
  intro short
  refine BodyLayout.RecordVisit.Issue.rejects (.spent ?_) ok
  unfold BodyLayout.valueBudget
  rw [same]
  change n - charge c s - 1 = 0
  omega

/-- Use the recorded owner for both the lookup and the result layout. -/
theorem shape (visible : c.st.opaqueTys = [])
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (read : BodyExpr.NumericRead c s σ) :
    ∃ id name, c.checkTy s = .ok (.def_ id) ∧ c.lay (.def_ id) = .ok σ ∧
      ((∃ fs ts, c.st.types[id]? = some ⟨name,.struct fs⟩ ∧ σ = Front.tupTy ts ∧
        fs.mapM (c.lay ·.ty) = .ok ts) ∨ ∃ cs, c.st.types[id]? = some ⟨name,.variant cs⟩) := by
  obtain ⟨_,id,name,hit,kind⟩ := BodyExpr.ScanTrace.recordRoom (d := 999) seen
  change c.tyAtRec c.unit s = some (.def_ id) at hit
  unfold BodyExpr.NumericRead at read
  rw [hit] at read
  change lay c.st layDepth (.def_ id) = some σ at read
  refine ⟨id,name,by rw [Cx.checkTy,hit]; rfl,by rw [Cx.lay,read]; rfl,?_⟩
  rcases kind with ⟨fs,decl,_⟩ | variant
  · obtain ⟨ts,layout,types⟩ := BodyExpr.recordTuple (c := c) (id := id)
      (by simp [visible]) decl read
    exact .inl ⟨fs,ts,decl,layout,types⟩
  · exact .inr variant

open Families.Records (Entries)
variable {Γ : TyEnv} {k id : Nat} {name : String} {fs : List Check.Field} {ts : List Ty}

/-- Keep the actual field translation at its own fuel. Checking the full
list of layouts rules out a successful but truncated zip. -/
def Written (Γ : TyEnv) (c : Cx) (fuel : Nat) (fs : List Check.Field) (ts : List Ty)
    (gs : Entries) (base : Option (Tm .empty Γ (Front.tupTy ts))) : Prop :=
  ∃ xs, trFields fuel .empty Γ c fs ts gs base = .ok xs ∧ xs.map (·.ty) = ts

theorem writtenEmpty {baseTm : Option (Tm .empty Γ (Front.tupTy []))} : Written Γ c (k+1) [] [] gs baseTm := by
  exact ⟨[],by rw [trFields]; rfl,rfl⟩

theorem writtenExplicit (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (kids : BodyExpr.FieldChildren .empty Γ c k fs gs false) :
    Written Γ c (k+1) fs ts gs none := by
  obtain ⟨xs,row⟩ := BodyExpr.orderedFields
    (base := (none : Option (Tm .empty Γ (Front.tupTy ts)))) (j := 0) mapped rfl kids
  exact ⟨xs,Families.Records.fields row,row.types⟩

theorem construct
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (read : c.checkTy s = .ok (.def_ id)) (layout : c.lay (.def_ id) = .ok (Front.tupTy ts))
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩) (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (fields : Written Γ c (k+1) fs ts gs none) :
    ∃ a, tr (k+2) .empty Γ c (.mk (.struct p args gs none) s) = .ok ⟨Front.tupTy ts,a⟩ := by
  obtain ⟨xs,run,types⟩ := fields
  have bypass : c.wantAtRec c.unit s = none ∨
      ∃ dst, c.wantAtRec c.unit s = some dst ∧ (c.met != some (c.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  refine ⟨Tm.tup ts xs types,?_⟩
  rw [tr]
  rcases bypass with eq | ⟨_,eq,off⟩
  all_goals
    rw [eq]
    try simp only [off,Bool.false_eq_true,↓reduceIte]
    simp only [read,Bind.bind,Except.bind,layout,decl,mapped,run,tupOf,
      dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
    rfl

/-- The translated term decides whether fields read the base directly
or through a single generated binding. Only the chosen row is required. -/
def Spread (Γ : TyEnv) (c : Cx) (k : Nat) (fs : List Check.Field) (ts : List Ty)
    (gs : Entries) (x : SExpr) : Prop :=
  ∃ a, trAt (k+1) .empty Γ c (Front.tupTy ts) x = .ok a ∧
    ((∃ v, a.e = .var v) → Written Γ c (k+1) fs ts gs (some a)) ∧
    ((∀ v, a.e ≠ .var v) → ∀ bv, varAt (c.temp "base") (Front.tupTy ts) = .ok bv →
      Written (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper (k+1) fs ts gs (some bv))

theorem update {x : SExpr}
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (read : c.checkTy s = .ok (.def_ id)) (layout : c.lay (.def_ id) = .ok (Front.tupTy ts))
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩) (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (fields : Spread Γ c k fs ts gs x) :
    ∃ a, tr (k+2) .empty Γ c (.mk (.struct p args gs (some x)) s) = .ok ⟨Front.tupTy ts,a⟩ := by
  obtain ⟨a,child,direct,computed⟩ := fields
  have bypass := skipMeeting skip
  by_cases h : ∃ v, a.e = .var v
  · obtain ⟨xs,run,types⟩ := direct h
    obtain ⟨_,var⟩ := h
    refine ⟨Tm.tup ts xs types,?_⟩
    rw [tr]
    rcases bypass with eq | ⟨_,eq,off⟩
    all_goals
      rw [eq]
      try simp only [off,Bool.false_eq_true,↓reduceIte]
      simp only [read,Bind.bind,Except.bind,layout,decl,mapped,child,var,run,tupOf,
        dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
      rfl
  · obtain ⟨bv,bound⟩ := BodyRecords.freshRead (Φ := .empty) (Γ := Γ)
      (τ := Front.tupTy ts) (c.temp "base")
    obtain ⟨xs,run,types⟩ := computed (fun v eq => h ⟨v,eq⟩) bv bound
    refine ⟨Tm.letIn (c.temp "base") a (Tm.tup ts xs types),?_⟩
    rw [tr]
    rcases bypass with eq | ⟨_,eq,off⟩
    all_goals
      rw [eq]
      try simp only [off,Bool.false_eq_true,↓reduceIte]
      simp only [read,Bind.bind,Except.bind,layout,decl,mapped,child,bound,run,tupOf,
        dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
      split
      · rename_i v eq
        exact (h ⟨v,eq⟩).elim
      · rfl

open _root_.Surface.Check (St V)
open BodyRecords (CheckedSpread)

variable {st b z : St} {v : V} {w : Option Check.Ty} {d : Nat} {x : SExpr}

/-- Both rows start from the original checker scope. The base expression
itself runs later, after all the written entries. -/
def SpreadInputs (Γ : TyEnv) (c : Cx) (k d : Nat) (b : St) (p : _root_.Surface.Path)
    (args : List _root_.Surface.TypeExpr) (gs : Entries) (x : SExpr) (s : Span) (w : Option Check.Ty)
    (σ : Ty) : Prop :=
  ∀ {m id name fs ts}, CheckedSpread d b p args gs s w m x id →
    c.st.types[id]? = some ⟨name,.struct fs⟩ → σ = Front.tupTy ts →
    fs.mapM (c.lay ·.ty) = .ok ts →
    BaseChild Γ c k d m x id ∧
    ∀ a, trAt (k+1) .empty Γ c (Front.tupTy ts) x = .ok a →
      ((∃ v, a.e = .var v) → BodyExpr.Frame c.st b Γ c → Written Γ c (k+1) fs ts gs (some a)) ∧
      ((∀ v, a.e ≠ .var v) →
        BodyExpr.Frame c.st b (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper →
        ∀ bv, varAt (c.temp "base") (Front.tupTy ts) = .ok bv →
        Written (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper (k+1) fs ts gs (some bv))

theorem rhsSpread {mark}
    (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.struct p args gs (some x)) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z)
    (sites : Sites c d b (.mk (.struct p args gs (some x)) s) w z)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs (some x)) s)))
    (layout : lay st layDepth v.ty = some σ)
    (work : SpreadInputs Γ { c with met := mark } (n-charge c s-2) (d-4) b p args gs x s w σ) :
    ∃ a, tr (n-charge c s) .empty Γ { c with met := mark }
      (.mk (.struct p args gs (some x)) s) = .ok ⟨σ,a⟩ := by
  let cx := { c with met := mark }
  let k := n-charge c s-2
  have paid := room seen
  have cost : n-charge c s = k+2 := by unfold k; omega
  obtain ⟨caller,_,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have check := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at check; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at check
    dsimp only [_root_.Surface.Expr.k] at check
    cases i with
    | zero => rw [Check.structExprAt] at check; contradiction
    | succ i =>
      cases (BodyRecords.structChecks check).1 with
      | @record a id fs m _ _ start decl rows finish =>
        cases finish with
        | @update _ y _ child =>
          have body := trace.body
          have last : CheckedSpread i b p args gs s w m x id :=
            .atEnd body rfl start decl rows child
          have baseSlot := sites.spread rfl rfl last child
          have read := nominalRead trace frame.recording sites.parent rfl
          have found : cx.checkTy s = .ok (.def_ id) := by
            change c.tyAtRec c.unit s = _ at read
            change c.checkTy s = _
            rw [Cx.checkTy,read]; rfl
          have tail := rows.tables.trans (((BodyHistory.Pass.step i).exprAt _ _).tables child)
          obtain ⟨visible,name,kept⟩ := Fields.retained (tables.body run body) tail decl
          have intrinsic : lay c.st layDepth (.def_ id) = some σ := by
            rw [frame.finalState]
            exact trace.intrinsicLayout.trans layout
          obtain ⟨ts,rfl,mapped⟩ := BodyExpr.recordTuple (c := c) visible kept intrinsic
          have mappedTy : cx.lay (.def_ id) = .ok (Front.tupTy ts) := by
            change c.lay _ = _
            rw [Cx.lay,intrinsic]; rfl
          obtain ⟨base,fields⟩ := work last kept rfl mapped
          have checked := caller.transport (BodyExpr.recordPreserves body ⟨y,child⟩)
          have passed : BodyLimits.Failure.expected 999 q (BodyLayout.valueBudget q n s) x = .ok () :=
            BodyLayout.RecordVisit.Edge.passes .spread ok
          rw [budget,cost] at passed
          obtain ⟨t,term⟩ := baseTerm (k := k) checked child baseSlot scanner passed intrinsic base
          obtain ⟨plain,bound⟩ := fields t term
          rw [cost]
          refine update (c := cx) skip found mappedTy kept mapped ⟨t,term,?_,?_⟩
          · exact fun var => plain var caller
          · have marked : Sites cx (i+4) b (.mk (.struct p args gs (some x)) s) w z :=
              ⟨sites.active,sites.fresh,sites.parent,sites.spread⟩
            exact fun other => bound other (marked.extend caller)

/-- Only the selected nominal row is requested. Variant injection and
spread evaluation are separate from direct record construction. -/
def Inputs (Γ : TyEnv) (c : Cx) (n : Nat) (p : _root_.Surface.Path)
    (args : List _root_.Surface.TypeExpr) (gs : Entries)
    (s : Span) (σ : Ty) : Prop :=
  ∀ {k id name}, n = k+2 → c.checkTy s = .ok (.def_ id) → c.lay (.def_ id) = .ok σ →
    (∀ {fs ts}, c.st.types[id]? = some ⟨name,.struct fs⟩ → σ = Front.tupTy ts →
      fs.mapM (c.lay ·.ty) = .ok ts →
      fs ≠ [] → Written Γ c (k+1) fs ts gs none) ∧
    (∀ {cs}, c.st.types[id]? = some ⟨name,.variant cs⟩ →
      ∃ a, tr n .empty Γ c (.mk (.struct p args gs none) s) = .ok ⟨σ,a⟩)

theorem rhsStruct {mark}
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (visible : c.st.opaqueTys = [])
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (read : BodyExpr.NumericRead c s σ)
    (work : Inputs Γ { c with met := mark } (n-charge c s) p args gs s σ) :
    ∃ a, tr (n-charge c s) .empty Γ { c with met := mark }
      (.mk (.struct p args gs none) s) = .ok ⟨σ,a⟩ := by
  have paid := room seen
  obtain ⟨id,name,hit,layout,kind⟩ := shape visible seen read
  let k := n-charge c s-2
  have cost : n-charge c s = k+2 := by unfold k; omega
  specialize work (id := id) (name := name) cost hit layout
  rcases kind with ⟨fs,ts,decl,rfl,mapped⟩ | ⟨cs,decl⟩
  · have child := work.1 decl rfl mapped
    rw [cost]
    apply construct (c := { c with met := mark }) (id := id) skip hit layout decl mapped
    cases fs with
    | nil => cases mapped; exact writtenEmpty
    | cons => exact child (by simp)
  · exact work.2 decl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Braces
