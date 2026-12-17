import Pipeline.Surface.Tr.Whole.Records.BodyStmtHead
import Pipeline.Surface.Tr.Whole.Records.BodyExprProjection

/-! F0019, #440. Read the annotation compared by the round 11 scan.
Keep the check at declaration scope separate from the raw RHS type,
which can precede narrowing. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots AtDeclaration PlainReplay ActionKeyAt)

variable {st : St} {rs : RequestRoots st} {b m : St} {c : Cx} {Γ : TyEnv}
  {n d : Nat} {e tail : SExpr} {p : Pattern} {te : TypeExpr} {s : Span}
  {xs : List SStmt} {t : Check.Ty}

/-- The scanner and ordinary let translator both give precedence to
the recorded struct owner of a bare Self. All other cases use annTy. -/
theorem replayRead (h : PlainReplay (scanCx c) te e t) :
    c.letAnnotation te e.sp = .ok t := by
  change (do
    if !false then
      if let .mk (.path ⟨[x], _⟩ []) _ := te then
        if x.text == "Self" then
          if let some (.def_ i) := c.tyAtRec c.unit e.sp then
            if let some {kind := .struct _, ..} := c.st.types[i]? then return .def_ i
    return (← ((Check.ty te).run { c.st with cur := c.unit }).toOption).1
    : Option Check.Ty) = some t at h
  have regular {u : TypeExpr} (ok : (do
      return (← ((Check.ty u).run { c.st with cur := c.unit }).toOption).1
      : Option Check.Ty) = some t) : c.annTy u = .ok t := by
    unfold Cx.annTy
    split
    · rename_i eq; rw [eq] at ok; cases ok; rfl
    · rename_i eq; rw [eq] at ok; contradiction
  unfold Cx.letAnnotation
  simp only [Bool.not_false,↓reduceIte] at h
  repeat' first
    | exact regular h
    | solve | cases h; rfl
    | split at h <;> try simp_all only [Bool.false_eq_true,↓reduceIte]

theorem StmtReached.notChoice (selected : BodyLimits.roots st = .ok rs) {ann : Ann}
    (here : StmtReached rs true d b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) :
    ∀ path fn a arg, e.k = .call (.mk (.path path) fn) [.mk a arg] →
      Check.pathText path ≠ "one_of" := by
  intro path fn a arg eq key
  obtain ⟨one,pos,rfl,name⟩ := oneOfPath key
  obtain ⟨_,sp⟩ := e
  cases eq
  have simple := ((here.path.scanned selected here.scan).oneOf key).1
  refine plain ⟨?_,one,pos,fn,a,arg,sp,rfl,name⟩
  unfold BodyLimits.simple at simple
  split at simple
  · exact ⟨_,_,_,rfl⟩
  · contradiction

theorem StmtReached.predicateRead (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs false d b (.let_ p (some te) e s :: xs) tail n Γ c) :
    ∃ ty, AtDeclaration (scanCx c) te ty ∧ Replay c (some te) e (some ty) := by
  obtain ⟨ty,decl,h⟩ := (here.path.scanned selected here.scan).predicateAnnotation
  refine ⟨ty,decl,?_⟩
  simp [Replay,Option.mapM,replayRead h]; rfl

theorem StmtReached.actionRead (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true d b (.let_ p (some te) e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) :
    (ActionKeyAt (scanCx c) e none ∧
      ∃ ty, AtDeclaration (scanCx c) te ty ∧ Replay c (some te) e (some ty)) ∨
    (∃ key, ActionKeyAt (scanCx c) e (some key) ∧ c.annNoNat (some te) = .ok ()) := by
  have seen := here.path.scanned selected here.scan
  rcases seen.actionAnnotation (here.notChoice selected plain) with
    ⟨negative,ty,decl,h⟩ | ⟨key,positive,ok⟩
  · refine .inl ⟨negative,ty,decl,?_⟩
    simp [Replay,Option.mapM,replayRead h]; rfl
  · exact .inr ⟨key,positive,ok⟩

theorem StmtReached.matchRead (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true d b (.requireLet p e s :: xs) tail n Γ c) :
    BodyLimits.Scanned 1000 (scanCx c) n (.value e) ∧
    ∃ raw, c.checkTy e.sp = .ok raw ∧ BodyLimits.pattern (scanCx c) false n raw p = .ok () := by
  obtain ⟨scan,t,read,pat⟩ := (here.path.scanned selected here.scan).matchGuard
  change c.tyAtRec c.unit e.sp = some t at read
  exact ⟨scan,t,by rw [Cx.checkTy,read]; rfl,pat⟩

variable {step : Bool} {ann : Ann} {z : St} {w : Option Check.Ty} {j : Nat}

/-- The action probe sits between annotation and value. An ordinary
predicate let starts its RHS immediately after the annotation. -/
def BeforeRhs {p : Pattern} (step : Bool) (d : Nat) (b : St) (ann : Ann) (e : SExpr)
    (w : Option Check.Ty) (z : St) : Prop :=
  if step then ¬ Draw p e ∧ Probe d b ann e w none z
  else (ann.mapM (Check.tyAt d)).run b = .ok (w,z)

/-- These are occurrence lookup laws. The declaration law is needed
only at an annotation, and the action law only at a syntactic call.
They contain no statement translations. -/
structure LetLookups (rs : RequestRoots st) : Prop where
  declaration : ∀ {step d b p te e s xs tail n Γ c w z t},
    StmtReached rs step (if step then d+1 else d) b (.let_ p (some te) e s :: xs) tail n Γ c →
    BeforeRhs (p := p) step d b (some te) e w z →
    AtDeclaration (scanCx c) te t → w = some t
  negative : ∀ {d b p ann e s xs tail n Γ c w z},
    StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c →
    ¬ Draw p e → ¬ NonCall e → Probe d b ann e w none z →
    ActionKeyAt (scanCx c) e none ∧ calledAction c e = none
  positive : ∀ {d b p ann e s xs tail n Γ c w call z},
    StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c →
    ¬ Draw p e → Probe d b ann e w (some call) z →
    ActionKeyAt (scanCx c) e (some call.key) ∧ c.st.fxOps.lookup call.key = none ∧
    c.st.callables.get? call.key = some (.action call.params call.state) ∧
    ∃ recv args f home, calledAction c e = some (call.key,recv,args) ∧
      c.st.fnDefs.get? call.key = some (f,home)
  rawCompatible : ∀ {step d b p ann e s xs tail n Γ c w z v u raw},
    StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c →
    BeforeRhs (p := p) step d b ann e w z →
    (Check.exprAt d e w).run z = .ok (v,u) → ¬ Simple p →
    c.checkTy e.sp = .ok raw →
    Check.compatible raw v.ty = true

theorem NonCall.noKey (h : NonCall e) (c : Cx) : ActionKeyAt c e none := by
  obtain ⟨k,_⟩ := e
  cases k <;> first | rfl | exact False.elim h

theorem LetLookups.noCall (laws : LetLookups rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w none z) :
    ActionKeyAt (scanCx c) e none ∧ calledAction c e = none := by
  by_cases h : NonCall e
  · exact ⟨h.noKey _,h.negative _⟩
  · exact laws.negative here plain h probe

theorem LetLookups.ordinary (selected : BodyLimits.roots st = .ok rs)
    (laws : LetLookups rs)
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs)
      tail (if step then j+2 else j+1) Γ c)
    (start : BeforeRhs (p := p) step d b ann e w z) :
    Replay c ann e w ∧ BodyLimits.RhsScan (scanCx c) j e w ∧
    (¬ Simple p → ∃ raw, c.checkTy e.sp = .ok raw ∧
      BodyLimits.pattern (scanCx c) true (j+1) raw p = .ok ()) := by
  have seen := here.path.scanned selected here.scan
  obtain ⟨a,read,rhs,pat⟩ := seen.ordinary (j := j)
    (by rintro rfl; exact here.notChoice selected start.1)
    (by rintro rfl; exact (laws.noCall here start.1 start.2).1)
  have same : w = a ∧ Replay c ann e a := by
    cases read with
    | none =>
      refine ⟨?_,rfl⟩
      cases step
      · change (Option.mapM (Check.tyAt d) (none : Ann)).run b = .ok (w,z) at start
        cases start; rfl
      · obtain ⟨_,_,check,_⟩ := start
        cases check; rfl
    | some h =>
      refine ⟨laws.declaration (d := d) here start h.1,?_⟩
      simp [Replay,Option.mapM,replayRead h.2]; rfl
  obtain ⟨rfl,replay⟩ := same
  refine ⟨replay,rhs,?_⟩
  intro complex
  have notName : BodyLimits.simple p = none := by
    unfold BodyLimits.simple
    split
    · exact False.elim (complex ⟨_,_,_,rfl⟩)
    · rfl
  obtain ⟨raw,read,matched⟩ := pat notName
  change c.tyAtRec c.unit e.sp = some raw at read
  exact ⟨raw,by rw [Cx.checkTy,read]; rfl,matched⟩

theorem LetLookups.stepReads (selected : BodyLimits.roots st = .ok rs)
    (laws : LetLookups rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c) :
    StepReads d b m c p ann e := by
  refine ⟨here.choiceRead selected,?_,?_⟩
  · rintro plain w t ⟨z,v,u,probe,expr,rfl,_⟩
    obtain ⟨j,rfl,_⟩ := here.letRoom selected plain
    have start : BeforeRhs (p := p) true d b ann e w z := ⟨plain,probe⟩
    obtain ⟨read,_,pat⟩ := laws.ordinary (d := d) (j := j) selected here start
    refine ⟨(laws.noCall here plain probe).2,read,?_⟩
    intro complex
    obtain ⟨raw,lookup,_⟩ := pat complex
    exact ⟨raw,lookup,BodyExpr.compatibleLayout (laws.rawCompatible (d := d) here start expr complex lookup)⟩
  · intro plain w call z probe
    obtain ⟨j,rfl,_⟩ := here.letRoom selected plain
    obtain ⟨key,fx,sig,recv,args,f,home,found,item⟩ := laws.positive here plain probe
    have seen := (here.path.scanned selected here.scan).bound
      (here.notChoice selected plain) key sig
    refine ⟨seen.1,fx,recv,args,f,home,found,?_⟩
    simp only [actionOf,item,sig]; rfl

theorem LetLookups.valueReads {want v after τ} (selected : BodyLimits.roots st = .ok rs)
    (laws : LetLookups rs)
    (here : ValueReached rs d want b (.let_ p ann e s :: xs) tail v after n Γ c τ)
    (source : Rhs d b m p ann e w t)
    (result : ¬ Simple p → ∃ raw, c.tyAtRec c.unit tail.sp = some raw ∧
      Front.lay st Front.layDepth raw = Front.lay st Front.layDepth v.ty) :
    ValueReads c p ann e tail w t τ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.zero_lt_of_lt here.site.budget))
  obtain ⟨z,a,u,start,expr,rfl,_⟩ := source.checked
  obtain ⟨read,_,pat⟩ :=
    laws.ordinary (d := d) (j := j) (w := w) (z := z) selected here.site start
  refine ⟨read,?_⟩
  intro complex
  obtain ⟨raw,lookup,_⟩ := pat complex
  refine ⟨⟨raw,lookup,BodyExpr.compatibleLayout
    (laws.rawCompatible (d := d) (w := w) here.site start expr complex lookup)⟩,?_⟩
  obtain ⟨_,found,layout⟩ := result complex
  simp only [Cx.tyAt,Cx.checkTy,found,Bind.bind,Except.bind,pure,Except.pure,
    Cx.lay,here.site.finalState,layout,here.result]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
