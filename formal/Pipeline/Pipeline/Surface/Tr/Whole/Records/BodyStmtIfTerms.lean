import Pipeline.Surface.Tr.Whole.Records.BodyStmtIfWrites
import Pipeline.Surface.Tr.Whole.Records.BodyExprIfRows

/-! F0019, #440. Follow a flattened conditional in source order.
The checker depth stays fixed. Scanner depth and translator fuel
decrease as each nested else-if re-enters the translator. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout
open BodyLayout.Conditions (Chain Row)
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {d i n j : Nat}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s pos : Span} {test no last e : SExpr}
  {yes : _root_.Surface.Block} {rows : Array Row} {sites : Array Span}
  {h : Schedule d b rows sites last w v z} {mark : Option (Nat × Nat × Nat)}

private theorem branchDepth
    (ok : visit i q n (.value (.mk (.if_ test yes (some no)) s)) = .ok ()) :
    3 ≤ i := by
  obtain ⟨xs,t,pos⟩ := yes
  cases i with
  | zero => contradiction
  | succ i =>
    have pass : visit i q (valueBudget q n s-1) (.block false (.mk xs t pos)) = .ok () :=
      BranchChild.passes (d := i) .yes ok
    cases i with
    | zero => contradiction
    | succ i =>
      cases i with
      | succ i => omega
      | zero =>
        generalize valueBudget q n s - 1 = k at pass
        cases k with
        | zero => contradiction
        | succ k =>
          rw [blockSucc] at pass
          have bad := suffixTail pass
          rw [depthZero] at bad
          contradiction

private theorem headRow {rs : List Row}
    (eq : rows.toList.drop j = (test,yes)::rs) :
    j < rows.size ∧ rows[j]! = (test,yes) ∧ rows.toList.drop (j+1) = rs := by
  have lt : j < rows.size := by
    have len := congrArg List.length eq
    simp only [List.length_drop,Array.length_toList,List.length_cons] at len
    omega
  have hit := congrArg List.head? eq
  simp only [List.head?_drop,Array.getElem?_toList,List.head?_cons,
    Array.getElem?_eq_getElem lt,Option.some.injEq] at hit
  refine ⟨lt,(getElem!_pos rows j lt).trans hit,?_⟩
  rw [← List.drop_drop,eq]
  rfl

def RowChildren (h : Schedule d b rows sites last w v z) (c : Cx) (Γ : TyEnv)
    (σ : Ty) (j i n : Nat) : Prop :=
  ∀ {y}, h.out.2.2[j]! = some y → ∀ r : RowAt d b rows last w j y,
    TestChild c Γ i n d r.before rows[j]!.1 ∧
    Nested.Inputs c Γ (n-1) (i-1) (d-1) r.start r.hint rows[j]!.2 σ

private theorem RowChildren.terms {rs : List Row} {xs tail pos}
    (children : RowChildren h c Γ σ j (i+2) n)
    (frame : BodyExpr.Frame c.st b Γ c) (layout : lay c.st layDepth v.ty = some σ)
    (eq : rows.toList.drop j = (test,.mk xs tail pos)::rs)
    (scanner : q.toCx = scanCx { c with met := none })
    (guard : expected (i+2) q n test = .ok ())
    (block : visit (i+2) q (n-1) (.block false (.mk xs tail pos)) = .ok ()) :
    (∃ x, trAt n .empty Γ c .bool test = .ok x) ∧
    (∃ x, trBlockAt n .empty Γ c σ xs tail = .ok x) := by
  obtain ⟨lt,hit,_⟩ := headRow eq
  obtain ⟨y,slot,⟨r⟩⟩ := h.atRow lt
  have ty := ((h.layouts (by omega)).2 j lt y slot c.st layDepth).trans layout
  obtain ⟨testIH,yesIH⟩ := children slot r
  have cond := r.test
  have arm := r.body
  rw [hit] at cond arm testIH yesIH
  exact ⟨testTerm (r.pre.frame frame) cond scanner guard testIH,
    yesTerm (r.frame frame) arm ty scanner block yesIH⟩

theorem translateRow {rs : List Row}
    (frame : BodyExpr.Frame c.st b Γ c) (layout : lay c.st layDepth v.ty = some σ)
    (eq : rows.toList.drop j = (test,yes)::rs)
    (read : c.tyAt s = .ok σ)
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (scanner : q.toCx = scanCx { c with met := none })
    (ok : visit i q n (.value (.mk (.if_ test yes (some no)) s)) = .ok ())
    (children : RowChildren h c Γ σ j (i-1) (valueBudget q n s))
    (other : expected (i-1) q (valueBudget q n s) no = .ok () →
      ∃ x, trAt (valueBudget q n s) .empty Γ c σ no = .ok x) :
    ∃ t, tr (n-charge q s) .empty Γ c (.mk (.if_ test yes (some no)) s) =
      .ok ⟨σ,t⟩ := by
  have enough := branchDepth ok
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3,by omega⟩
  obtain ⟨xs,tail,pos⟩ := yes
  have room : charge q s < n := (valueSite (d := k+2) ok).2
  obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := RowChildren.terms (i := k) children frame layout eq scanner
    (BranchChild.passes (d := k+2) .test ok) (BranchChild.passes (d := k+2) .yes ok)
  obtain ⟨_,e⟩ := other (BranchChild.passes (d := k+2) .no ok)
  rw [show n-charge q s = valueBudget q n s+1 by unfold valueBudget; omega]
  cases hit : c.wantAtRec c.unit s with
  | none => exact ⟨_,valueIf pos s hit read a b e⟩
  | some dst =>
    have marker := skip.resolve_left (by simp [hit])
    rw [tr,hit]
    simp only [marker,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,read,a,b,e,
      Bind.bind,Except.bind]
    exact ⟨_,rfl⟩

def TailChildren (h : Schedule d b rows sites last w v z) (c : Cx) (Γ : TyEnv) (σ : Ty)
    (j n : Nat) (e : SExpr) : Nat → Prop
  | 0 => True
  | i+1 =>
    match e with
    | .mk (.if_ _ _ (some no)) s =>
      c.wantAtRec c.unit s = none ∧ Retained c z s ∧
      RowChildren h c Γ σ j i (n-2) ∧ TailChildren h c Γ σ (j+1) (n-2) no i
    | .mk (.block (.mk [] t _)) s =>
      c.wantAtRec c.unit s = none ∧
        Nested.Children (scanCx { c with met := none }) d (i-1) h.hint t σ [] h.before Γ c (n-2)
    | _ =>
      ∀ {q}, BodyExpr.Frame c.st h.before Γ c →
        (Check.exprAt d e h.hint).run h.before = .ok (h.final,h.after) →
        ScanCx.toCx q = scanCx { c with met := none } → expected (i+1) q n e = .ok () →
        lay c.st layDepth h.final.ty = some σ → ∃ x, trAt n .empty Γ c σ e = .ok x

private theorem peeledDepth {t : SExpr}
    (ok : expected 2 q n (.mk (.block (.mk [] t pos)) s) = .ok ()) : False := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [BodyLimits.Failure.expectedSucc] at ok
    rw [indirect .block] at ok
    have pass : visit 1 q (valueBudget q n s) (.block false (.mk [] t pos)) = .ok () :=
      BranchChild.passes (d := 1) .block ok
    generalize valueBudget q n s = k at pass
    cases k with
    | zero => contradiction
    | succ k =>
      rw [blockSucc] at pass
      have bad := suffixTail pass
      rw [depthZero] at bad
      contradiction

private theorem finishTerm
    (frame : BodyExpr.Frame c.st b Γ c)
    (final : ∀ test yes o, e.k ≠ .if_ test yes o)
    (lastEq : last = Conditions.finish e)
    (layout : lay c.st layDepth h.final.ty = some σ)
    (scanner : q.toCx = scanCx { c with met := none })
    (room : 2 ≤ i) (ok : expected i q n e = .ok ())
    (children : TailChildren h c Γ σ j n e i) :
    ∃ x, trAt n .empty Γ c σ e = .ok x := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
  have run := (congrArg (fun x => (Check.exprAt d x h.hint).run h.before) lastEq.symm).trans h.lastRun
  rw [TailChildren.eq_def] at children
  dsimp only at children
  split at children
  · exact (final _ _ _ rfl).elim
  · cases k with
    | zero => exact (peeledDepth ok).elim
    | succ k =>
      exact peeled (i := k) (h.frame frame) run layout children.1 scanner ok children.2
  · rename_i except
    have same : Conditions.finish e = e := by
      unfold Conditions.finish
      split
      · rename_i t pos eq
        obtain ⟨k,s⟩ := e
        change k = _ at eq
        subst k
        exact (except _ _ _ rfl).elim
      · rfl
    rw [same] at run
    exact children (h.frame frame) run scanner ok layout

/-- A callable's checked row index and surviving stamps supply the
per-row evidence. IfRows owns the descent and the expected-type wrappers. -/
theorem callableArms {rs spans terminal}
    (chain : BodyExpr.IfChain e rs spans terminal) (lastEq : last = Conditions.finish terminal)
    (frame : BodyExpr.Frame c.st b Γ c) (layout : lay c.st layDepth v.ty = some σ)
    (nonempty : 0 < rows.size) (eq : rows.toList.drop j = rs.toList)
    (unit : z.cur = c.unit) (owner : z.within = some c.key)
    (writes : ∀ p ∈ spans.toList, Written z p v.ty)
    (scanner : q.toCx = scanCx { c with met := none })
    (room : 2 ≤ i) (ok : expected i q n e = .ok ())
    (children : TailChildren h c Γ σ j n e i) :
    ∃ x, trAt n .empty Γ c σ e = .ok x := by
  let P : BodyExpr.IfRows.Evidence := fun a k fuel source suffix ps =>
    a = c ∧ 2 ≤ k ∧ (∀ p ∈ ps, Written z p v.ty) ∧
    ∃ idx, rows.toList.drop idx = suffix ∧ TailChildren h c Γ σ idx fuel source k
  refine BodyExpr.IfRows.translate (P := P) chain (by rw [scanner]; exact ⟨rfl,rfl,rfl⟩) ok
    ⟨rfl,room,writes,j,eq,children⟩ ?_ ?_
  · intro a k n test ss x p no s rest ps _ here scan site
    intro fuel u guard arm _
    obtain ⟨same,_,stamps,idx,atRow,kids⟩ := here
    subst a
    have enough := branchDepth scan
    obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
    rw [TailChildren.eq_def] at kids
    obtain ⟨plain,keep,one,later⟩ := kids
    have plainQ : q.toCx.wantAtRec q.unit s = none := by rw [scanner]; exact plain
    have mark : u = c := by simp [u,BodyExpr.IfRows.after,plainQ]
    have budget : fuel = n+1-2 := by
      dsimp only [fuel]
      rw [valueBudget,uncharged plain scanner]
      omega
    rw [← budget] at one later
    have read : BodyExpr.NumericRead q.toCx s σ := by
      rw [scanner] at site ⊢
      exact keep.read (stamps s List.mem_cons_self) unit owner site layout
    obtain ⟨cond,body⟩ := RowChildren.terms (i := m) one frame layout atRow scanner guard arm
    rw [mark]
    exact ⟨read,fun dst hit => by rw [plainQ] at hit; contradiction,cond,body,rfl,by omega,
      fun p mem => stamps p (.tail _ mem),idx+1,(headRow atRow).2.2,later⟩
  · intro a k n final here seen
    obtain ⟨same,bound,_,idx,_,kids⟩ := here
    subst a
    exact finishTerm frame final lastEq (((h.layouts nonempty).1 _ _).trans layout)
      scanner bound seen kids

def Inputs (depth : Nat) (c : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (w : Option Check.Ty)
    (test : SExpr) (yes : _root_.Surface.Block) (no : SExpr) (s : Span) (σ : Ty) : Prop :=
  ∀ {v z rows sites last},
    (Check.exprBodyAt (d+2) (.mk (.if_ test yes (some no)) s) w).run b = .ok (v,z) →
    Chain (.mk (.if_ test yes (some no)) s) rows.toList (s::sites.toList) last →
    ∀ h : Schedule d b rows sites last w v z,
      RowChildren h c Γ σ 0 depth (n-1) ∧ TailChildren h c Γ σ 1 (n-1) no depth

theorem rhsIf {depth : Nat} (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.if_ test yes (some no)) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (read : BodyExpr.NumericRead c s σ)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.if_ test yes (some no)) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : Inputs depth { c with met := mark } Γ (n-charge c s) (d-4) b w test yes no s σ) :
    ∃ x, tr (n-charge c s) .empty Γ { c with met := mark } (.mk (.if_ test yes (some no)) s) =
      .ok ⟨σ,x⟩ := by
  obtain ⟨caller,_,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  obtain ⟨j,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  rw [← frame.finalState] at intrinsic
  cases j with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ j =>
    cases j with
    | zero =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [_root_.Surface.Expr.k] at body
      rw [Check.ifExprAt] at body
      contradiction
    | succ j =>
      obtain ⟨rows,sites,last,chain,⟨h⟩⟩ := fromBody body
      obtain ⟨one,later⟩ := children body chain h
      rw [← budget] at one later
      generalize pos : rows.toList = rs at chain
      cases chain with
      | more rest =>
        have cost : charge q s = charge c s := by rw [scanner]; rfl
        rw [← cost]
        have room := branchDepth ok
        apply translateRow (i := depth+1) (j := 0) caller intrinsic pos (markedRead read) skip
          scanner ok one
        intro pass
        obtain ⟨nonempty,_,tail⟩ := headRow (j := 0) pos
        have effect := ((BodyHistory.Pass.step (j+2)).exprBodyAt _ _).run (b := true) body
        have active := effect.record.trans frame.recording
        obtain ⟨_,_,_,_,_,⟨_,_,_,⟨rs,ps,terminal,syntaxChain,_⟩,_⟩,_⟩ :=
          BodyExpr.valueChainRun body
        obtain ⟨suffix,spans,final⟩ := rest.unique syntaxChain.shared
        exact callableArms syntaxChain final caller intrinsic nonempty (tail.trans suffix)
          (effect.cur.trans frame.unit) ((exprBodyOwner body).trans frame.owner)
          (fun _ mem => closeWrites h.join active (spans.symm ▸ mem)) scanner (by omega) pass later

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional