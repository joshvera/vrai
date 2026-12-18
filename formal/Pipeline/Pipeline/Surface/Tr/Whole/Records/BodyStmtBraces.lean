import Pipeline.Surface.Tr.Whole.Records.BodyStmtSpread
import Pipeline.Surface.Tr.Whole.Records.BodyRecordShortSlot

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

open BodyRecords (RowChecks RecordScan AllExplicit FieldValues BooleanFields ShortSources)

/-- The checker publishes distinct field names even when the owner was
specialized. With only Boolean overrides no recursive field proof remains. -/
def Overrides (Γ : TyEnv) (c : Cx) (k i : Nat) (a m : St) (fs : List Check.Field)
    (gs : Entries) : Prop :=
  ¬ BooleanFields c gs → FieldValues i 999 k .empty Γ c a m fs gs

private theorem shortSources (sources : ¬ AllExplicit gs → ShortSources b c fs gs) :
    ShortSources b c fs gs := by
  by_cases explicit : AllExplicit gs
  · intro _ found
    exact (explicit _ (List.mem_of_find?_eq_some found)).elim
  · exact sources explicit

theorem overrides {a m mid : St} {term : Option (Tm .empty Γ (Front.tupTy ts))}
    (scan : RecordScan 999 k c fs gs base)
    (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (rows : RowChecks d fs a gs m)
    (finish : BodyRecords.RowFinish d id fs gs m base mid)
    (spread : term.isSome = base.isSome)
    (scope : BodyEntry.Scope b Γ c) (names : (fs.map (·.name)).Nodup)
    (shorts : ShortSources b c fs gs)
    (work : Overrides Γ c k d a m fs gs) :
    Written Γ c (k+1) fs ts gs term := by
  have values : FieldValues d 999 k .empty Γ c a m fs gs := by
    by_cases bools : BooleanFields c gs
    · exact bools.children names
    · exact work bools
  exact scan.orderedRow mapped scope rows finish spread values names shorts

/-- Both rows start from the original checker scope. The base expression
itself runs later, after all the written entries. -/
def SpreadInputs (Γ : TyEnv) (c : Cx) (k d : Nat) (b : St) (p : _root_.Surface.Path)
    (args : List _root_.Surface.TypeExpr) (gs : Entries) (x : SExpr) (s : Span) (w : Option Check.Ty)
    (σ : Ty) : Prop :=
  ∀ {a m id name fs ts}, CheckedSpread d b p args gs s w m x id →
    BodyRecords.RowStart d p args b a → a.types[id]!.kind = .struct fs →
    RowChecks d fs a gs m → RecordScan 999 k c fs gs (some x) →
    c.st.types[id]? = some ⟨name,.struct fs⟩ → σ = Front.tupTy ts →
    fs.mapM (c.lay ·.ty) = .ok ts →
    BaseChild Γ c k d m x id ∧ (¬ AllExplicit gs → ShortSources b c fs gs) ∧
    ∀ t, trAt (k+1) .empty Γ c (Front.tupTy ts) x = .ok t →
      ((∃ v, t.e = .var v) → BodyExpr.Frame c.st b Γ c → Overrides Γ c k d a m fs gs) ∧
      ((∀ v, t.e ≠ .var v) →
        BodyExpr.Frame c.st b (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper →
        Overrides (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper k d a m fs gs)

theorem rhsSpread {mark}
    (published : BodyRecords.PublishedRows c.st.types)
    (marker : Unmarked c mark d b (.mk (.struct p args gs (some x)) s) w v z)
    (run : (Check.exprAt d (.mk (.struct p args gs (some x)) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z)
    (sites : Sites c d b (.mk (.struct p args gs (some x)) s) w z)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs (some x)) s)))
    (layout : lay st layDepth v.ty = some σ)
    (work : SpreadInputs Γ { c with met := mark } (n-charge c s-2) (d-4) b p args gs x s w σ) :
    ∃ a, tr (n-charge c s) .empty Γ { c with met := mark }
      (.mk (.struct p args gs (some x)) s) = .ok ⟨σ,a⟩ := by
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
          obtain ⟨plain,rfl⟩ := marker rfl trace rfl
          change c.wantAtRec c.unit s = none at plain
          have cost : n-charge c s = n := by simp [charge,plain]
          rw [cost] at work ⊢
          have caller : BodyExpr.Frame c.st b Γ c := by rw [frame.finalState]; exact frame
          have body := trace.body
          have last : CheckedSpread i b p args gs s w m x id :=
            .atEnd body rfl start decl rows child
          have baseSlot := sites.spread rfl rfl last child
          have read := nominalRead trace frame.recording sites.parent rfl
          have found : c.checkTy s = .ok (.def_ id) := by
            change c.tyAtRec c.unit s = _ at read
            change c.checkTy s = _
            rw [Cx.checkTy,read]; rfl
          have tail := rows.tables.trans (((BodyHistory.Pass.step i).exprAt _ _).tables child)
          obtain ⟨visible,name,kept⟩ := Fields.retained (tables.body run body) tail decl
          have intrinsic : lay c.st layDepth (.def_ id) = some σ := by
            rw [frame.finalState]
            exact trace.intrinsicLayout.trans layout
          obtain ⟨ts,rfl,mapped⟩ := BodyExpr.recordTuple (c := c) visible kept intrinsic
          have mappedTy : c.lay (.def_ id) = .ok (Front.tupTy ts) := by
            change c.lay _ = _
            rw [Cx.lay,intrinsic]; rfl
          have typed : Families.Records.Layout c s id name fs ts :=
            ⟨plain,found,mappedTy,kept,mapped⟩
          obtain ⟨k,rfl,scan⟩ := BodyRecords.structBudget typed seen
          obtain ⟨base,sources,fields⟩ := work last start decl rows scan kept rfl mapped
          have names := (published.record kept).names
          have shorts : ShortSources b c fs gs := shortSources sources
          have checked := caller.transport (BodyExpr.recordPreserves body ⟨y,child⟩)
          obtain ⟨t,term⟩ := baseTerm (k := k) checked child baseSlot (scan.2 _ rfl) intrinsic base
          obtain ⟨direct,bound⟩ := fields t term
          refine update (c := c) (.inl plain) found mappedTy kept mapped ⟨t,term,?_,?_⟩
          · exact fun var => overrides scan mapped rows (.update child) rfl caller.scope names shorts
              (direct var caller)
          · intro other bv _
            have ext := sites.extend (τ := Front.tupTy ts) caller
            exact overrides (c := c.deeper) scan mapped rows (.update child) rfl ext.scope names
              (fun first hit lay => (shorts first hit lay).deeper) (bound other ext)

def Direct (Γ : TyEnv) (c : Cx) (k i : Nat) (b : St) (p : _root_.Surface.Path)
    (args : List _root_.Surface.TypeExpr) (gs : Entries) (id : Nat) (fs : List Check.Field) : Prop :=
  ∀ {a m}, BodyRecords.RowStart i p args b a → a.types[id]!.kind = .struct fs →
    RowChecks i fs a gs m → BodyRecords.CompleteRow fs gs → RecordScan 999 k c fs gs none →
    (¬ AllExplicit gs → ShortSources b c fs gs) ∧ Overrides Γ c k i a m fs gs

/-- If the checker chose a named constructor, its resolved owner still
has a variant declaration. It cannot use the struct translation. -/
theorem directFields {mark}
    (published : BodyRecords.PublishedRows c.st.types)
    (marker : Unmarked c mark d b (.mk (.struct p args gs none) s) w v z)
    (run : (Check.exprAt d (.mk (.struct p args gs none) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z) (indices : RhsIndices b w)
    (sites : Sites c d b (.mk (.struct p args gs none) s) w z)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (cost : n-charge c s = k+2)
    (hit : c.checkTy s = .ok (.def_ id)) (layout : c.lay (.def_ id) = .ok (Front.tupTy ts))
    (kept : c.st.types[id]? = some ⟨name,.struct fs⟩) (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (work : Direct Γ { c with met := mark } k (d-4) b p args gs id fs) :
    Written Γ { c with met := mark } (k+1) fs ts gs none := by
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have ty := intrinsic trace frame.recording sites.parent hit
  obtain ⟨plain,rfl⟩ := marker rfl trace ty
  change c.wantAtRec c.unit s = none at plain
  simp only [charge,plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero] at cost
  subst n
  have typed : Families.Records.Layout c s id name fs ts := ⟨plain,hit,layout,kept,mapped⟩
  obtain ⟨_,eq,scan⟩ := BodyRecords.structBudget typed seen
  cases eq
  have check := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at check; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at check
    dsimp only [_root_.Surface.Expr.k] at check
    cases i with
    | zero => rw [Check.structExprAt] at check; contradiction
    | succ i =>
      have post := tables.body run trace.body
      cases (BodyRecords.structChecks check).1 with
      | @record a owner fields m _ _ start decl rows finish =>
        cases ty
        cases finish with
        | whole full =>
          obtain ⟨_,_,held⟩ := Fields.retained post rows.tables decl
          rw [kept] at held
          cases held
          obtain ⟨sources,children⟩ := work start decl rows full scan
          exact overrides (id := id) (term := none) scan mapped rows (.whole full) rfl
            frame.scope (published.record kept).names (shortSources sources) children
      | @variant a t j u cs m _ start ctor ctors rows full note =>
        change t = .def_ id at ty
        subst t
        obtain ⟨le,valid⟩ := start.index indices.1
        have later := rows.tables.trans (((BodyHistory.Pass.Safe.noteRes _ _).tables note).trans
          post.during.toTables)
        have payload := BodyLayout.RecordVisit.payload (c := ⟨c,Thunk.mk fun _ => some b⟩)
          ctor ctors valid (BodyHistory.Index.Bound.more le indices.2) later tables.registry
        simp [Cx.literalCtor,Cx.ctorInfo,kept] at payload

/-- Only the selected nominal row is requested. Variant injection and
spread evaluation are separate from direct record construction. -/
def Inputs (Γ : TyEnv) (c : Cx) (n d : Nat) (b : St) (p : _root_.Surface.Path)
    (args : List _root_.Surface.TypeExpr) (gs : Entries)
    (s : Span) (σ : Ty) : Prop :=
  ∀ {k id name}, n = k+2 → c.checkTy s = .ok (.def_ id) → c.lay (.def_ id) = .ok σ →
    (∀ {fs ts}, c.st.types[id]? = some ⟨name,.struct fs⟩ → σ = Front.tupTy ts →
      fs.mapM (c.lay ·.ty) = .ok ts →
      fs ≠ [] → Direct Γ c k (d-4) b p args gs id fs) ∧
    (∀ {cs}, c.st.types[id]? = some ⟨name,.variant cs⟩ →
      ∃ a, tr n .empty Γ c (.mk (.struct p args gs none) s) = .ok ⟨σ,a⟩)

theorem rhsStruct {mark}
    (published : BodyRecords.PublishedRows c.st.types)
    (marker : Unmarked c mark d b (.mk (.struct p args gs none) s) w v z)
    (run : (Check.exprAt d (.mk (.struct p args gs none) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z) (indices : RhsIndices b w)
    (sites : Sites c d b (.mk (.struct p args gs none) s) w z)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (read : BodyExpr.NumericRead c s σ)
    (work : Inputs Γ { c with met := mark } (n-charge c s) d b p args gs s σ) :
    ∃ a, tr (n-charge c s) .empty Γ { c with met := mark }
      (.mk (.struct p args gs none) s) = .ok ⟨σ,a⟩ := by
  have paid := room seen
  obtain ⟨id,name,hit,layout,kind⟩ := shape tables.visible seen read
  let k := n-charge c s-2
  have cost : n-charge c s = k+2 := by unfold k; omega
  specialize work (id := id) (name := name) cost hit layout
  rcases kind with ⟨fs,ts,decl,rfl,mapped⟩ | ⟨cs,decl⟩
  · have child := work.1 decl rfl mapped
    rw [cost]
    apply construct (c := { c with met := mark }) (id := id) skip hit layout decl mapped
    cases fs with
    | nil => cases mapped; exact writtenEmpty
    | cons =>
      exact directFields published marker run frame tables indices sites seen cost
        hit layout decl mapped (child (by simp))
  · exact work.2 decl

/-- A named payload reads the final path write, after every field.
The scan excludes a resolution clash at the path's own span. -/
theorem namedRead {m mid : St} {raw : V} {cs j}
    (tables : RhsTables c b mid) (frame : BodyExpr.Frame st b Γ c)
    (body : (Check.exprBodyAt d (.mk (.struct p args gs none) s) w).run b = .ok (raw,mid))
    (note : (Check.noteRes p.span (.ctor (.def_ id) j)).run m = .ok ((),mid))
    (hit : c.checkTy s = .ok (.def_ id))
    (decl : c.st.types[id]? = some ⟨name,.variant cs⟩)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.struct p args gs none) s))) :
    c.resAtRec c.unit p.span = some (.ctor (.def_ id) j) := by
  obtain ⟨q,same,job,_⟩ := BodyRecords.contextOf (scanCx c)
  have ok := (job (999+1) _ _).mpr seen
  have read : BodyLimits.typed q s = some (.def_ id) := by
    rw [BodyLimits.typed,same]
    change c.tyAtRec c.unit s = _
    rw [Cx.checkTy] at hit
    split at hit <;> cases hit
    assumption
  have other : BodyLayout.RecordVisit.direct q (.def_ id) = none := by
    simp only [BodyLayout.RecordVisit.direct,same]
    change (match c.st.types[id]? with
      | some {kind := .struct fs, ..} => some fs
      | _ => none) = none
    rw [decl]
  have clean : BodyLimits.Failure.resolutionClash q p.span = false :=
    Bool.eq_false_iff.mpr fun clash =>
      BodyLayout.RecordVisit.Issue.rejects (.lookup read (.conflict other clash)) ok
  have effect := ((BodyHistory.Pass.step d).exprBodyAt _ _).run (b := true) body
  rw [same] at clean
  exact Paths.read tables.toRhsSuffix note (effect.record.trans frame.recording)
    (effect.cur.trans frame.unit) ((exprBodyOwner body).trans frame.owner) clean

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Braces
