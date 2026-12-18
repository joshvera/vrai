import Pipeline.Surface.Tr.Whole.Records.BodyStmtLocalPath
import Pipeline.Surface.Tr.Whole.Records.BodyQuantCases

/-! F0019, #440. A local read may supply the only element of a
quantified set domain. Its path and expression spans can differ. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyLimits.Failure (charge)
open Front (lay layDepth)

variable {c target : Cx} {b z : St} {Γ : TyEnv} {d n depth : Nat}
  {s pos : Span} {p : _root_.Surface.Path} {raw : V}

/-- The sole element can be the inference seed or a fresh visit in
the loop. In both cases its check spans the entire set body. -/
theorem singletonChildren
    (same : BodyQuant.literalSource target = BodyQuant.literalSource c)
    (frame : BodyExpr.Frame target.st b Γ target) (post : RhsSuffix target z)
    (visible : BodyRecords.LocalPath b p) (plain : c.wantAtRec c.unit s = none) :
    BodyQuant.SetChildren c.st d depth n .empty Γ target b z [.mk (.path p) s] none raw True
      (scanCx {c with met := none}) := by
  intro vs t σ pivot start result _ _ _ init _ _ i x pre rest h a v u hit split len prior check last
  have idx : i = 0 := by
    have := List.getElem?_eq_some_iff.mp hit
    simp only [List.length_singleton] at this
    obtain ⟨lt,_⟩ := this
    omega
  cases idx
  cases hit
  obtain rfl := List.length_eq_zero_iff.mp len
  have empty : rest = [] := by simpa using split.symm
  subst rest
  simp only [BodyQuant.setLoop,List.forIn_nil,StateT.run_pure] at prior last
  cases prior
  cases last
  have actual : ∃ w, BodyQuant.LiteralOperand d depth (n-1-0) (scanCx {c with met := none})
      b (.mk (.path p) s) w v z σ := by
    cases check with
    | reused _ skip find op =>
      cases skip
      have eq := (BodyExpr.contextIndexRun (fun i => [Expr.mk (.path p) s][i]!) find).1
      cases eq
      exact ⟨_,op⟩
    | fresh other op =>
      cases init with
      | absent find =>
        have eq := (BodyExpr.contextIndexRun (fun i => [Expr.mk (.path p) s][i]!) find).1
        cases eq
        exact ⟨_,op⟩
      | found find _ =>
        have bound := BodyQuant.pivotInBounds find
        simp only [List.length_singleton] at bound
        exact False.elim (other _ _ rfl (by omega))
  obtain ⟨w,op⟩ := actual
  refine ⟨by intro _ bad; contradiction,?_⟩
  intro _ _ scan
  cases depth with
  | zero => contradiction
  | succ depth =>
    have free := (BodyQuant.literalReads same s).2.2.trans plain
    have layout : lay target.st layDepth v.ty = some σ := by
      rw [show target.st = c.st from congrArg Prod.fst same]
      exact op.layout
    have term := Paths.localValue (src := {c with met := none}) (mark := target.met)
      visible (.inl free) frame post op.checked scan same layout
    simp only [charge,free,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero] at term
    exact BodyQuant.ChildValue.ofReady (BodyExpr.readyOfValue (by rintro ⟨es,h⟩; cases h) term)

inductive LocalSet (c : Cx) (b : St) : ExprKind → Prop where
  | name {p : _root_.Surface.Path} (visible : BodyRecords.LocalPath b p) : LocalSet c b (.path p)
  | singleton {p : _root_.Surface.Path} {pos : Span} (visible : BodyRecords.LocalPath b p)
      (plain : c.wantAtRec c.unit pos = none) : LocalSet c b (.set [.mk (.path p) pos])

/-- A local set needs the layout of the enclosing collection. Its
element layout alone does not supply the extra layer of layout fuel. -/
theorem localDomain {target : Cx} {kind : ExprKind} {t : Check.Ty}
    (same : (target.st,target.unit,target.key) = (c.st,c.unit,c.key))
    (frame : BodyExpr.Frame target.st b Γ target) (post : RhsSuffix target z)
    (shape : LocalSet c b kind) (plain : c.wantAtRec c.unit s = none)
    (keep : BodyQuant.WritesInside (scanCx {c with met := none}) b z (.mk kind s)) :
    BodyQuant.DomainIH depth d n .empty Γ (scanCx {c with met := none}) target b z
      (.in_ (.mk kind s)) t := by
  intro σ element i v _ checked kind seen
  cases depth with
  | zero => contradiction
  | succ depth =>
    have paid := seen
    unfold Scanned at paid
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite paid
    obtain ⟨_,hit,_,equal⟩ := TypeWrite.agreement checked frame.recording (keep (.here checked))
    rw [equal rfl,kind] at hit
    change c.tyAtRec c.unit s = some (.set t) at hit
    change BodyLimits.site (scanCx {c with met := none}) s = .ok () at site
    obtain ⟨τ,layout⟩ := BodyExpr.siteLayout site hit
    change lay c.st layDepth (.set t) = some τ at layout
    obtain ⟨_,rfl,inner⟩ := BodyQuant.setLayout layout
    obtain state : target.st = c.st := congrArg Prod.fst same
    rw [state,inner] at element
    have result : lay target.st layDepth v.ty = some (.set σ) := by
      rw [state,kind,← Option.some.inj element]
      exact layout
    have free := (BodyQuant.literalReads same s).2.2.trans plain
    cases shape with
    | name visible =>
      have term := Paths.localValue (src := {c with met := none}) (mark := target.met)
        visible (.inl free) frame post checked seen same result
      simpa only [charge,free,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero]
        using term
    | singleton visible child =>
      obtain ⟨j,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr checked
      cases j with
      | zero => have bad := trace.body; rw [Check.exprBodyAt.eq_def] at bad; contradiction
      | succ j =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt room))
        have read : target.tyAt s = .ok (.set σ) := by
          rw [(BodyQuant.literalReads same s).1]
          apply BodyExpr.collectionRead
          unfold BodyExpr.RecordedLayout
          rw [hit,← Option.some.inj element]
          exact layout
        have source : BodyQuant.literalSource target =
            BodyQuant.literalSource (scanCx {c with met := none}) := same
        rw [state] at result
        refine (BodyQuant.setAtTrace (Φ := .empty) (Γ := Γ) source trace frame.recording
          (st := c.st) rfl result plain read seen ?_).1
        intro h eq _
        subst j
        exact singletonChildren same frame (post.body checked trace.body) visible child

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
