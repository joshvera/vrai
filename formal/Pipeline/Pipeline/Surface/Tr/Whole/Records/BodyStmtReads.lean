import Pipeline.Surface.Tr.Whole.Records.BodyStmtHead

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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
