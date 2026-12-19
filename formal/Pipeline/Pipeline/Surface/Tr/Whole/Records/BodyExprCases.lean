import Pipeline.Surface.Tr.Whole.Records.BodyExpr
import Pipeline.Surface.Tr.Whole.Records.BodyRecords

/-! F0019, #440. Apply the expression and record cases at the checker
depth of each occurrence. The remaining laws are proof obligations.
They do not change selection, the scan or the source grammar. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (RequestRoots)

variable {st b u z : St} {rs : RequestRoots st} {i n : Nat} {Γ : TyEnv} {c : Cx}
  {Φ : FnTyEnv} {e : SExpr} {s : Span} {w : Option Check.Ty} {r v : V} {τ : Ty}

/-- expectedV may change a source type. Its layout still agrees with
the intrinsic type at the same occurrence. -/
theorem Trace.intrinsicLayout (h : Trace i b e w r u v z) :
    Front.lay st Front.layDepth r.ty = Front.lay st Front.layDepth v.ty := by
  cases w with
  | none => rw [h.resultEq]
  | some t => exact (compatibleLayout (h.accepts t rfl)).trans h.expectedLayout.symm

/-- A lookup at the path span has to explain the actual lexical source
or the declared constructor slot. Constants need a separate body check. -/
def PathInfo (b : St) (c : Cx) (p : _root_.Surface.Path) (raw : Check.Ty) (τ : Ty) : Prop :=
  match c.resAtRec c.unit p.span with
  | some (.local_ x) =>
    ∃ o, (b.body.scopes.findSome? fun sc => sc.lookup x) = some (raw,o)
  | some (.ctor t j) =>
    ∃ ts, c.payloadTys t = .ok ts ∧ ts[j]? = some .bool ∧ τ = Front.sumTy ts
  | some (.atom ..) => τ = .atom
  | some (.const _) => True
  | _ => False

def Projection (st : St) (c : Cx) (x : SExpr) (f : Ident) (base : Check.Ty) (τ : Ty) : Prop :=
  ∃ fs ts j, c.checkTy x.sp = .ok base ∧ readsHandler c base = .ok () ∧
    c.structFields base = .ok fs ∧ fs.mapM (c.lay ·.ty) = .ok ts ∧
    fs.findIdx? (·.name == f.text) = some j ∧ ts[j]? = some τ ∧
    Front.lay st Front.layDepth base = some (Front.tupTy ts)

/-- The base is an actual child of the checked field expression. Read
its declared slot only after recursively proving the base at that layout. -/
theorem Descent.storedTerm {x : SExpr} {f : Ident}
    (go : Descent rs i Φ Γ c) (plain : c.wantAtRec c.unit s = none)
    (stored : c.resAtRec c.unit f.span = none)
    (frame : Frame st b Γ c)
    (path : ValuePath rs c (i+3) b (.mk (.field x f) s) w (n+1))
    (run : (Check.exprBodyAt (i+1) (.mk (.field x f) s) w).run b = .ok (r,u))
    (lookup : ∀ a m, (Check.exprAt i x none).run b = .ok (a,m) → Projection st c x f a.ty τ) :
    ∃ a, tr (n+1) Φ Γ c (.mk (.field x f) s) = .ok ⟨τ,a⟩ := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨a,m,child,_⟩ := BodyHistory.bindRun run
  obtain ⟨fs,ts,j,read,ordinary,decl,mapped,index,item,layout⟩ := lookup a m child
  have edge := VisitPath.stored path plain stored
  have room := (go.budget edge).2.1
  obtain ⟨term,base⟩ := (go.ready (Nat.le_refl _) edge frame child (fun _ _ _ _ => layout)).2
  rw [show n-1+1 = n by omega] at base
  obtain ⟨_,hit⟩ := fieldAt item term
  exact ⟨_,BodyRecords.storedField plain read ordinary decl mapped index base hit⟩

/-- Check the expression supplied for each field. An omission is legal
only with a spread. Shorthand belongs to a different case. -/
def FieldChildren (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat)
    (fs : List Check.Field) (gs : Families.Records.Entries) (spread : Bool) : Prop :=
  ∀ f ∈ fs, ∀ t, c.lay f.ty = .ok t →
    match gs.find? (·.1.text == f.name) with
    | some (_,some e) => ∃ a, trDest k Φ Γ c f.ty t e = .ok a
    | some (_,none) => False
    | none => spread = true

/-- The declaration determines the order and the layout of every
inherited slot. Even a computed spread needs no field-read hypothesis. -/
theorem orderedFields {ts us : List Ty} {fs : List Check.Field} {gs : Families.Records.Entries}
    {base : Option (Tm Φ Γ (Front.tupTy ts))} {j : Nat}
    (decl : fs.mapM (c.lay ·.ty) = .ok us) (offset : ts.drop j = us)
    (kids : FieldChildren Φ Γ c n fs gs base.isSome) :
    ∃ xs, Families.Records.Row n c gs base j fs us xs := by
  induction fs generalizing j us with
  | nil => cases decl; exact ⟨[],.nil⟩
  | cons f fs ih =>
    rw [List.mapM_cons] at decl
    cases lay : c.lay f.ty with
    | error => rw [lay] at decl; contradiction
    | ok t =>
      rw [lay] at decl
      cases rest : fs.mapM (c.lay ·.ty) with
      | error => rw [rest] at decl; contradiction
      | ok tail =>
        rw [rest] at decl
        change Except.ok (ε := String) (t::tail) = .ok us at decl
        cases decl
        have slot : ts[j]? = some t := by
          have h := congrArg (fun xs => xs[0]?) offset
          change (ts.drop j)[0]? = some t at h
          rw [List.getElem?_drop] at h
          exact h
        have after : ts.drop (j+1) = tail := by
          rw [← List.drop_drop,offset]; rfl
        obtain ⟨xs,row⟩ := ih rest after (fun g hg => kids g (List.mem_cons_of_mem _ hg))
        have term := kids f (by simp) _ lay
        cases found : gs.find? (·.1.text == f.name) with
        | some pair =>
          rw [found] at term
          obtain ⟨x,_ | e⟩ := pair
          · contradiction
          · obtain ⟨a,child⟩ := term
            exact ⟨_,.cons (.explicit found child) row⟩
        | none =>
          rw [found] at term
          cases base with
          | none => contradiction
          | some b =>
            obtain ⟨_,read⟩ := fieldAt slot b
            exact ⟨_,.cons (.inherited found rfl read) row⟩

/-- A computed spread puts the explicit field expressions under its
own binder. A variable base leaves the environment unchanged. -/
def RowChildren (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat)
    (fs : List Check.Field) (ts : List Ty) (gs : Families.Records.Entries) :
    Option SExpr → Prop
  | none => FieldChildren Φ Γ c k fs gs false
  | some x => ∃ a, trAt (k+1) Φ Γ c (Front.tupTy ts) x = .ok a ∧
    ((∃ name, a.e = .var name) → FieldChildren Φ Γ c k fs gs true) ∧
    ((∀ name, a.e ≠ .var name) →
      FieldChildren Φ (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper k fs gs true)

theorem rowTerm {id name fs ts gs base}
    (layout : Families.Records.Layout c s id name fs ts)
    (row : RowChildren Φ Γ c n fs ts gs base) (p : _root_.Surface.Path) (args : List TypeExpr) :
    ∃ a, tr (n+2) Φ Γ c (.mk (.struct p args gs base) s) = .ok ⟨Front.tupTy ts,a⟩ := by
  cases base with
  | none =>
    obtain ⟨_,written⟩ := orderedFields (base := (none : Option (Tm Φ Γ (Front.tupTy ts))))
      (j := 0) layout.types rfl row
    exact ⟨_,Families.Records.construct layout written p args⟩
  | some x =>
    obtain ⟨a,child,simple,computed⟩ := row
    by_cases h : ∃ name, a.e = .var name
    · obtain ⟨_,written⟩ := orderedFields (base := some a) (j := 0) layout.types rfl (simple h)
      obtain ⟨_,name⟩ := h
      exact ⟨_,Families.Records.update layout child name written p args⟩
    · have nonvar : ∀ name, a.e ≠ .var name := fun name eq => h ⟨name,eq⟩
      obtain ⟨b,bound⟩ := BodyRecords.freshRead (Φ := Φ) (Γ := Γ) (τ := Front.tupTy ts) (c.temp "base")
      obtain ⟨_,written⟩ := orderedFields (base := some b) (c := c.deeper) (j := 0)
        layout.types rfl (computed nonvar)
      exact ⟨_,Families.Records.computed layout child nonvar bound written p args⟩

/-- A checked guarded match is a value expression. The checker rejects
the action context before it visits the scrutinee. The coverage test uses
only unguarded arms, so this is distinct from an ordinary match. -/
theorem guardedMatchRun {x arms}
    (run : (Check.exprBodyAt (i+1) (.mk (.guardedMatch x arms) s) w).run b = .ok (r,u)) :
    b.body.ctx ≠ .action ∧ ∃ v a, (Check.exprAt i x none).run b = .ok (v,a) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · contradiction
  · rename_i value
    refine ⟨fun h => value (by rw [h]; rfl),?_⟩
    obtain ⟨v,a,child,_⟩ := BodyHistory.bindRun run
    exact ⟨v,a,child⟩

/-- Remaining direct expression cases. A changed expectation is handled
separately, so an ordinary projection or arithmetic operation cannot use
this premise. This is an index of open proofs, never a scanner decision. -/
def Pending (c : Cx) (raw : Check.Ty) : ExprKind → Prop
  | .path p => ∃ key, c.resAtRec c.unit p.span = some (.const key)
  | .genericPath _ _ (some _) => True
  | .field _ f => c.resAtRec c.unit f.span ≠ none
  | .binary op .. =>
    match op with
    | .eq | .ne | .le | .in_ | .union | .intersect | .sub | .concat => True
    | _ => False
  | .struct _ _ gs _ =>
    (∃ id name cs, raw = .def_ id ∧ c.st.types[id]? = some ⟨name,.variant cs⟩) ∨
    ∃ f, (f,none) ∈ gs
  | .call .. | .method .. | .set .. | .map .. | .seq .. | .setOf .. | .mapOf ..
  | .seqOf .. | .quant .. | .if_ .. | .block .. | .match_ .. | .guardedMatch .. => True
  | _ => False

/-- At a skipped arithmetic node the accumulator itself preserves
absence. Only observations on either side and the operand bodies remain. -/
def SkippedWrites (rs : RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b op l r sp w n}, VisitPath rs c false i b (.mk (.binary op l r) sp) w n →
    Arithmetic op → ∀ {d t v z}, ArithSpine op d t i b (.mk (.binary op l r) sp) v z →
    observations c.key c.unit sp b = (none,none,none,none) ∧
    Apart c.key c.unit sp op d t b (.mk (.binary op l r) sp) ∧
    observations c.key c.unit sp c.st = observations c.key c.unit sp z

theorem flatOfWrites (writes : SkippedWrites rs c) : FlatArithmetic rs c := by
  intro i b op l r sp w n path kind
  obtain ⟨_,_,_,_,tree⟩ := path.skippedArithmetic kind
  exact flatAt tree (writes path kind tree)

/-- Shared facts at actual visits. They constrain lookup and recording,
without specifying the parent translation. -/
structure Observations (rs : RequestRoots st) (c : Cx) : Prop where
  budget : PathBudget rs c
  stable : PathStable rs c
  logic : LogicPlain rs c
  scalar : ScalarRecording rs c
  skipped : SkippedWrites rs c
  bases : BaseRecording rs c
  digits : Digits rs c
  noBits : ∀ {i b x s w n}, ValuePath rs c (i+3) b (.mk (.unary .not x) s) w n →
    ∀ a u, (Check.exprAt i x none).run b = .ok (a,u) → Check.isBv a.ty ≠ true
  names : ∀ {i b p s w r u v z n Φ Γ τ},
    ExprReached rs i b (.mk (.path p) s) w r u v z n Φ Γ c τ →
    c.wantAtRec c.unit s = none → PathInfo b c p r.ty τ
  field : ∀ {i b x f s w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b (.mk (.field x f) s) w r u v z n Φ Γ c τ →
    c.wantAtRec c.unit s = none → c.resAtRec c.unit f.span = none →
    ∀ a m, (Check.exprAt i x none).run b = .ok (a,m) → Projection st c x f a.ty τ

/-- Each remaining expression rule gets the same strictly smaller
induction hypothesis. Rows supply children only, including the base
and the scoped field children for a computed spread. -/
structure Cases (rs : RequestRoots st) (c : Cx) : Prop extends Observations rs c where
  meet : ∀ {i b e w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp ≠ none → Ready (n+1) Φ Γ c e τ
  remaining : ∀ {i b e w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp = none → Pending c r.ty e.k →
    Ready (n+1) Φ Γ c e τ
  row : ∀ {i b p args gs base s w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b (.mk (.struct p args gs base) s) w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit s = none → ¬ Pending c r.ty (.struct p args gs base) →
    ∃ k id name fs ts, n = k+1 ∧ τ = Front.tupTy ts ∧
      Families.Records.Layout c s id name fs ts ∧ RowChildren Φ Γ c k fs ts gs base

theorem pathTerm {p : _root_.Surface.Path}
    (frame : Frame st b Γ c) (plain : c.wantAtRec c.unit s = none)
    (layout : Front.lay st Front.layDepth r.ty = some τ)
    (info : PathInfo b c p r.ty τ) (done : ¬ Pending c r.ty (.path p)) :
    ∃ t, tr (n+2) Φ Γ c (.mk (.path p) s) = .ok ⟨τ,t⟩ := by
  unfold PathInfo at info
  cases hit : c.resAtRec c.unit p.span with
  | none => rw [hit] at info; contradiction
  | some res =>
    rw [hit] at info
    cases res with
    | fn => contradiction
    | const k => exact False.elim (done ⟨k,hit⟩)
    | local_ x =>
      obtain ⟨_,visible⟩ := info
      obtain ⟨σ,lay,term⟩ := lexicalRead (Φ := Φ) (k := n) (sp := s) frame plain hit visible
      rw [layout] at lay
      cases lay
      exact term
    | atom tid idx =>
      have eq : τ = .atom := info
      subst τ
      refine ⟨Tm.atomLit (c.atomBase tid + idx),?_⟩
      rw [tr,plain]
      change trPath (n+1) Φ Γ c p.span s = _
      rw [trPath]
      simp only [Cx.res,hit] <;> rfl
    | ctor t j =>
      obtain ⟨ts,payload,slot,rfl⟩ := info
      have read : c.res p.span = .ok (.ctor t j) := by rw [Cx.res,hit]; rfl
      obtain ⟨_,term⟩ := BodyRecords.constructorPath (Φ := Φ) (Γ := Γ) (sp := s) (k := n)
        read payload slot
      exact ⟨_,by rw [tr,plain]; exact term⟩

set_option maxHeartbeats 1600000 in
/-- Structural translation at a checked occurrence. Descent can only
call the induction hypothesis at smaller intrinsic checker depth. -/
theorem Cases.translate (laws : Cases rs c)
    (visit : ExprReached rs i b e w r u v z (n+1) Φ Γ c τ) :
    Ready (n+1) Φ Γ c e τ := by
  refine bodyInduction visit.selected visit.body (fun i b x w r m => ∀ y q n t,
    ExprReached rs i b x w r m y q (n+1) Φ Γ c t → Ready (n+1) Φ Γ c x t)
    ?_ v z n τ visit
  intro d b kind sp w raw mid checked _ ih value last k target here
  have go : Descent rs d Φ Γ c :=
    ⟨here.selected,here.scan,here.functions,laws.budget,laws.stable,
      fun j le b x w a m y z n t h => ih j le b x w a m h.body y z n t h⟩
  by_cases plain : c.wantAtRec c.unit sp = none
  case neg => exact laws.meet here go plain
  by_cases pending : Pending c raw.ty kind
  · exact laws.remaining here go plain pending
  have layout := here.toTrace.intrinsicLayout.trans here.layout
  have numeric : NumericSite kind → NumericRead c sp target := by
    intro num
    obtain ⟨t,ty⟩ := numericScalar num checked
    obtain ⟨σ,lay,read⟩ := scalarRead laws.scalar here.path here.toTrace here.finalState here.site ty
    rw [scalarLayout ty,lay] at layout
    cases layout
    exact read
  apply readyOfValue
  · rintro ⟨xs,eq⟩
    change kind = .set xs at eq
    subst kind
    exact pending trivial
  cases kind with
  | bool x =>
    obtain ⟨_,ty,h⟩ := checkedBool (Φ := Φ) (Γ := Γ) (k := k) checked plain
    rw [ty] at layout
    cases layout
    exact ⟨_,h⟩
  | int => exact integerTerm checked layout (numeric trivial) plain (laws.digits.valid here.path)
  | bitVec => exact suffixTerm checked layout (numeric trivial) plain (laws.digits.valid here.path)
  | selfValue =>
    obtain ⟨x,σ,name,lay,bound⟩ := here.selfPresent (Δ := Γ) (fun _ _ h => h)
    rw [layout] at lay
    cases lay
    exact ⟨_,receiver plain name bound⟩
  | path p =>
    have enough := (laws.budget here.path).2.2.1 p rfl
    cases k with
    | zero => omega
    | succ => exact pathTerm here.toFrame plain layout (laws.names here plain) pending
  | genericPath _ _ member =>
    cases member with
    | none =>
      rw [Check.exprBodyAt.eq_def] at checked
      simp only [_root_.Surface.Expr.k] at checked
      obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun checked
      contradiction
    | some => exact False.elim (pending trivial)
  | field x f =>
    have stored : c.resAtRec c.unit f.span = none := Classical.byContradiction pending
    exact go.storedTerm plain stored here.toFrame here.path checked (laws.field here plain stored)
  | struct p args gs base =>
    obtain ⟨j,id,name,fs,ts,rfl,rfl,decl,row⟩ := laws.row here go plain pending
    exact rowTerm decl row p args
  | component =>
    obtain ⟨σ,lay,term⟩ := go.componentTerm laws.bases plain here.toFrame here.path checked
    rw [layout] at lay
    cases lay
    exact term
  | index => exact go.indexTerm laws.digits laws.bases plain here.toFrame here.path checked layout
  | tuple => exact go.tupleTerm plain here.toFrame here.path checked layout
  | range =>
    obtain ⟨ty,term⟩ := go.intervalTerm plain here.toFrame here.path checked
    rw [ty] at layout
    cases layout
    exact term
  | unary op x =>
    cases op with
    | not =>
      obtain ⟨ty,term⟩ := go.notTerm plain here.toFrame here.path checked (laws.noBits here.path)
      rw [ty] at layout
      cases layout
      exact term
    | neg =>
      exact go.negativeTerm plain here.toFrame here.path checked layout (numeric trivial) laws.digits laws.scalar
  | binary op l h =>
    cases op with
    | implies | or | and =>
      obtain ⟨ty,term⟩ := go.binaryLogic (by simp [Logical]) laws.logic here.toFrame here.path checked
      rw [ty] at layout
      cases layout
      exact term
    | lt | gt | ge | xor | shl | shr =>
      exact go.scalarTerm (by constructor) laws.scalar plain here.toFrame here.path checked layout
    | add | mul | div | rem =>
      exact go.arithmeticTerm (by constructor) laws.scalar (flatOfWrites laws.skipped) plain
        here.toFrame here.path checked layout
    | eq | ne | le | in_ | union | intersect | sub | concat => exact False.elim (pending trivial)
  | call | method | set | map | seq | setOf | mapOf | seqOf | quant | if_ | block | match_ | guardedMatch =>
    exact False.elim (pending trivial)
  | floatLit | charLit | strLit =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind,here.ordinary] at checked
    contradiction
  | hole | try_ | within | random | closure | lambda =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k] at checked
    contradiction
  | any bs _ =>
    cases bs <;> rw [Check.exprBodyAt.eq_def] at checked <;>
      simp only [_root_.Surface.Expr.k] at checked <;> contradiction

/-- Cross the two recording wrappers at the exact source input state. -/
theorem Cases.atVisit (laws : Cases rs c) (selected : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.scan st = .ok ()) (path : ValuePath rs c i b e w n)
    (frame : Frame st b Γ c) (run : (Check.exprAt i e w).run b = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some τ) : Ready n .empty Γ c e τ := by
  obtain ⟨j,raw,mid,rfl,trace⟩ := traceExpr run
  obtain ⟨site,room,_⟩ := laws.budget path
  cases n with
  | zero => contradiction
  | succ => exact laws.translate ⟨trace,frame,selected,scan,path,rfl,site,layout⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
