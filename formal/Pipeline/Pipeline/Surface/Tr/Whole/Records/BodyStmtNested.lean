import Pipeline.Surface.Tr.Whole.Records.BodyStmtMembership
import Pipeline.Surface.Tr.Whole.Records.BodyStmtBranches
import Pipeline.Surface.Tr.Whole.Records.BodyRecursive

/-! F0019, #440. A value block below a let initializer uses the current
scanner depth. Names spend one step, tuple bindings spend two. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Nested
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx stmtCost)
open BodyLimits.Failure (visit suffix charge valueSite)
open BodyLayout
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {d n i : Nat}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s pos : Span} {xs : List SStmt}
  {tail : SExpr} {mark : Option (Nat × Nat × Nat)}

def Children (d i : Nat) (w : Option Check.Ty) (tail : SExpr) (σ : Ty) :
    List SStmt → St → TyEnv → Cx → Nat → Prop
  | [], b, Γ, c, n =>
    ∀ {q v z}, BodyExpr.Frame c.st b Γ c → (Check.exprAt d tail w).run b = .ok (v,z) →
      ScanCx.toCx q = scanCx { c with met := none } → visit i q (n-1) (.value tail) = .ok () →
      lay c.st layDepth v.ty = some σ → ∃ t, tr (n-1) .empty Γ c tail = .ok ⟨σ,t⟩
  | .let_ p ann e s :: xs, b, Γ, c, n =>
    ∀ {q m hint t}, BodyExpr.Frame c.st b Γ c → Rhs d b m p ann e hint t →
      ScanCx.toCx q = scanCx { c with met := none } →
      suffix i q n false (.let_ p ann e s :: xs) tail = .ok () →
      ValueReads c p ann e tail hint t σ ∧
      ∃ τ, LetChild .empty Γ c (n-1) e hint t τ ∧
        (∀ x path pat, p = .mk (.path ⟨[x],path⟩) pat →
          let Δ := Γ.extend (c.name x.text) τ
          BodyExpr.Frame c.st m Δ (c.bind x.text) ∧
          Children d i w tail σ xs m Δ (c.bind x.text) (n-1)) ∧
        (¬ Simple p → ∀ raw, c.checkTy e.sp = .ok raw →
          ∃ r, PatternChild .empty c (n-1) p raw τ r ∧
            let Δ := Γ.extend (c.temp "l") τ
            Ready r.lets Δ ∧ BodyExpr.Frame c.st m (letEnv r.lets Δ) r.cx ∧
            Children d i w tail σ xs m (letEnv r.lets Δ) r.cx (n-2))
  | _, _, _, _, _ => True

theorem sequence (frame : BodyExpr.Frame c.st b Γ c)
    (run : (values d w xs tail).run b = .ok (v,z))
    (layout : lay c.st layDepth v.ty = some σ)
    (scanner : q.toCx = scanCx { c with met := none })
    (ok : suffix (i+1) q n false xs tail = .ok ())
    (children : Children d (i+1) w tail σ xs b Γ c n) :
    ∃ t, trBlock n .empty Γ c xs tail = .ok ⟨σ,t⟩ := by
  induction xs generalizing b Γ c n with
  | nil =>
    rw [BodyLimits.Failure.empty] at ok
    simp only [values,List.forIn_nil,pure_bind] at run
    obtain ⟨_,term⟩ := children frame run scanner ok layout
    have room := (valueSite (d := i) (e := tail) ok).2
    cases n with
    | zero => contradiction
    | succ => exact ⟨_,valueNil term⟩
  | cons stmt xs ih =>
    obtain ⟨m,head,rest⟩ := valuesCons run
    cases stmt with
    | require | requireLet => rw [binding] at head; contradiction
    | let_ p ann e s =>
      obtain ⟨hint,t,checked⟩ := rhsRun head
      obtain ⟨reads,τ,child,name,pattern⟩ := children frame checked scanner ok
      obtain ⟨_,rhs⟩ := letTerm child reads.annotation
      have pass := suffixAfter (xs := [.let_ p ann e s]) (ys := xs) ok
      have last := (valueSite (d := i) (e := tail) (suffixTail pass)).2
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at pass last
      by_cases simple : Simple p
      · obtain ⟨x,path,pat,rfl⟩ := simple
        obtain ⟨post,more⟩ := name x path pat rfl
        have cost : stmtCost false (.let_ (.mk (.path ⟨[x],path⟩) pat) ann e s) = 1 := rfl
        rw [cost] at pass last
        obtain ⟨_,term⟩ := ih (c := c.bind x.text) post rest layout scanner pass more
        cases n with
        | zero => omega
        | succ => exact ⟨_,valueName path pat s rhs term⟩
      · obtain ⟨⟨raw,read,_⟩,ty⟩ := reads.pattern simple
        obtain ⟨r,pat,ready,post,more⟩ := pattern simple raw read
        rw [patternCost simple] at pass last
        have same : caller r.cx = caller c := bindingCaller (cx := c.deeper) pat.matched
        have scan : q.toCx = scanCx { r.cx with met := none } := by
          rw [scanner]
          exact congrArg (fun a => { a with self := none, met := none }) same.symm
        have term := ih ⟨post.scope,rfl,post.unit,post.owner,post.recording,post.ordinary⟩ rest
          (post.finalState.symm ▸ layout) scan pass more
        obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
        exact valuePattern simple read rhs pat ty ready term

def Inputs (c : Cx) (Γ : TyEnv) (n i d : Nat) (b : St) (w : Option Check.Ty)
    (block : _root_.Surface.Block) (σ : Ty) : Prop :=
  let .mk xs tail _ := block
  ∀ {u}, Check.enter.run b = .ok ((),u) → Children d i w tail σ xs u Γ c n

theorem block (frame : BodyExpr.Frame c.st b Γ c)
    (run : (Check.blockAt d (.mk xs tail pos) w).run b = .ok (v,z))
    (layout : lay c.st layDepth v.ty = some σ)
    (scanner : q.toCx = scanCx { c with met := none })
    (ok : visit (i+2) q n (.block false (.mk xs tail pos)) = .ok ())
    (children : Inputs c Γ n (i+1) (d-1) b w (.mk xs tail pos) σ) :
    ∃ t, trBlock n .empty Γ c xs tail = .ok ⟨σ,t⟩ := by
  cases d with
  | zero => rw [Check.blockAt.eq_1] at run; contradiction
  | succ d =>
    rw [blockRun] at run
    obtain ⟨u,y,enter,body,_⟩ := BodyHistory.scopeRun run
    obtain ⟨a,_,check,ret⟩ := BodyHistory.bindRun body
    cases ret
    have ty : lay c.st layDepth a.ty = some σ := by split at layout <;> exact layout
    cases n with
    | zero => contradiction
    | succ n =>
      rw [blockSucc] at ok
      exact sequence (Branches.entered frame enter) check ty scanner ok (children enter)

theorem rhsBlock {depth : Nat} {blk : _root_.Surface.Block} (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.block blk) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+3) (scanCx c) n (.value (.mk (.block blk) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : Inputs { c with met := mark } Γ (n-charge c s-1) (depth+1) (d-4) b w blk σ) :
    ∃ t, tr (n-charge c s) .empty Γ { c with met := mark } (.mk (.block blk) s) =
      .ok ⟨σ,t⟩ := by
  obtain ⟨xs,tail,pos⟩ := blk
  let a := { c with met := mark }
  obtain ⟨caller,room,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  have pass : visit (depth+2) q (valueBudget q n s) (.block false (.mk xs tail pos)) = .ok () :=
    BranchChild.passes (d := depth+2) .block ok
  rw [budget] at pass
  obtain ⟨j,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases j with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ j =>
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    rw [← frame.finalState] at intrinsic
    obtain ⟨_,term⟩ := block (i := depth) (w := w) (d := j) caller body intrinsic scanner pass children
    change trBlock _ .empty Γ a xs tail = .ok _ at term
    change ∃ t, tr _ .empty Γ a _ = .ok ⟨_,t⟩
    have bypass : a.wantAtRec a.unit s = none ∨
        ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
      skipMeeting skip
    rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
    rcases bypass with eq | ⟨_,eq,off⟩ <;>
      simp only [tr, *, Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Nested