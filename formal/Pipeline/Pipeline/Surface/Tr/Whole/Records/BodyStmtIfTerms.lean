import Pipeline.Surface.Tr.Whole.Records.BodyStmtIfWrites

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
  obtain ⟨lt,hit,_⟩ := headRow eq
  obtain ⟨y,slot,⟨r⟩⟩ := h.atRow lt
  have ty := ((h.layouts (by omega)).2 j lt y slot c.st layDepth).trans layout
  obtain ⟨testIH,yesIH⟩ := children slot r
  have cond := r.test
  have arm := r.body
  rw [hit] at cond arm testIH yesIH
  obtain ⟨xs,tail,pos⟩ := yes
  exact row (i := k) (r.pre.frame frame) cond (r.frame frame) arm ty read skip scanner ok
    testIH yesIH other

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

theorem remaining {rs : List Row} {spans : List Span}
    (chain : Chain e rs spans last)
    (frame : BodyExpr.Frame c.st b Γ c) (layout : lay c.st layDepth v.ty = some σ)
    (nonempty : 0 < rows.size) (eq : rows.toList.drop j = rs)
    (unit : z.cur = c.unit) (owner : z.within = some c.key)
    (writes : ∀ p ∈ spans, Written z p v.ty)
    (scanner : q.toCx = scanCx { c with met := none })
    (room : 2 ≤ i) (ok : expected i q n e = .ok ())
    (children : TailChildren h c Γ σ j n e i) :
    ∃ x, trAt n .empty Γ c σ e = .ok x := by
  induction chain generalizing i n j with
  | last final =>
    exact finishTerm frame final rfl (((h.layouts nonempty).1 _ _).trans layout)
      scanner room ok children
  | @more test yes no s rs spans last rest ih =>
    obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
    rw [TailChildren.eq_def] at children
    obtain ⟨plain,keep,one,later⟩ := children
    have checked : BodyLimits.site q.toCx s = .ok () := expectedSite ok
    rw [scanner] at checked
    have read := keep.read (writes s List.mem_cons_self) unit owner checked layout
    apply alternative plain scanner ok
    intro scan
    have enough := branchDepth scan
    have budget : valueBudget q (n-1) s = n-2 := by
      rw [valueBudget,uncharged plain scanner]
      omega
    rw [← budget] at one later
    exact translateRow frame layout eq read (.inl plain) scanner scan one
      (fun pass => ih (h := h) (headRow eq).2.2
        (fun p mem => writes p (List.mem_cons_of_mem _ mem)) (by omega) pass later)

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
        exact remaining rest caller intrinsic nonempty tail
          (effect.cur.trans frame.unit) ((exprBodyOwner body).trans frame.owner)
          (fun _ mem => closeWrites h.join active mem) scanner (by omega) pass later

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional