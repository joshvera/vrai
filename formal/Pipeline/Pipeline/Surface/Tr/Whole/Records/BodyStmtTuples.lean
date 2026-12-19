import Pipeline.Surface.Tr.Whole.Records.BodyStmtEmpty
import Pipeline.Surface.Tr.Whole.Records.BodyExprTuple

/-! F0019, #440. Checked tuple elements at initializer and field depths. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyLimits.Failure (visit charge)
open BodyLayout (CollectionLiteral valueBudget)
open BodyExpr (Items Element tupleWants)
open Front (lay layDepth)

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {depth d n i : Nat} {e : SExpr}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s : Span} {xs : List SExpr}
  {ws : List (Option Check.Ty)} {mark : Option (Nat × Nat × Nat)}

private theorem elementIndex
    (pos : Element d b xs ws n u e w i) :
    ∃ j, xs[j]? = some e ∧ i = n-1-j := by
  induction pos with
  | here => exact ⟨0,rfl,by simp⟩
  | later _ _ ih =>
    obtain ⟨j,mem,eq⟩ := ih
    exact ⟨j+1,by simpa using mem,by omega⟩

theorem tupleVisit {q : BodyLimits.ScanCx}
    (ok : visit (depth+1) q n (.value (.mk (.tuple xs) s)) = .ok ()) :
    xs.length < valueBudget q n s ∧
    ∀ {d b ws u e w i}, Element d b xs ws (valueBudget q n s) u e w i →
      visit depth q i (.value e) = .ok () := by
  let a := CollectionLiteral.values .tuple xs
  refine ⟨Nat.lt_of_not_ge fun h =>
    (CollectionLiteral.Issue.spent (a := a) h).rejects (d := depth) ok,?_⟩
  intro d b ws u e w i pos
  obtain ⟨j,mem,rfl⟩ := elementIndex pos
  have row : (e,j) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr mem
  exact (CollectionLiteral.Entry.item (shape := .tuple) row).passes (d := depth) ok

theorem tupleScan (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.tuple xs) s))) :
    xs.length < n - charge c s - 1 ∧
    ∀ {d b ws u e w i}, Element d b xs ws (n - charge c s - 1) u e w i →
      Scanned depth (scanCx c) i (.value e) := by
  unfold Scanned at seen
  exact tupleVisit seen

/-- Only expression children at the actual checked position are
recursive. The lexical frame stays at the caller, whereas the translation
retains any conversion marker installed on the tuple itself. -/
def TupleChildren (depth : Nat) (c : Cx) (Γ : TyEnv) (mark : Option (Nat × Nat × Nat))
    (d : Nat) (b : St) (xs : List SExpr) (ws : List (Option Check.Ty)) (n : Nat) : Prop :=
  ∀ {u e w i v z σ}, Element d b xs ws n u e w i →
    BodyExpr.Frame c.st u Γ c → (Check.exprAt d e w).run u = .ok (v,z) →
    Scanned depth (scanCx c) i (.value e) → lay c.st layDepth v.ty = some σ →
    ∃ t, tr i .empty Γ { c with met := mark } e = .ok ⟨σ,t⟩

def ItemTerms (c : Cx) (Γ : TyEnv) (mark : Option (Nat × Nat × Nat))
    (d : Nat) (b : St) (xs : List SExpr) (ws : List (Option Check.Ty)) (n : Nat) : Prop :=
  ∀ {u e w i v z σ}, Element d b xs ws n u e w i →
    (Check.exprAt d e w).run u = .ok (v,z) → lay c.st layDepth v.ty = some σ →
    ∃ t, tr i .empty Γ { c with met := mark } e = .ok ⟨σ,t⟩

private theorem tupleItems {vs ts}
    (items : Items d b xs ws z vs) (enough : xs.length < n)
    (children : ItemTerms c Γ mark d b xs ws n)
    (le : i ≤ layDepth) (layout : Front.layAll c.st i (vs.map (·.ty)) = some ts) :
    ∃ terms, trList n .empty Γ { c with met := mark } xs = .ok terms ∧ terms.map (·.ty) = ts := by
  induction items generalizing ts n i with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases i with
      | zero => contradiction
      | succ i => cases layout; exact ⟨[],by rw [trList]; rfl,rfl⟩
  | @cons b e w v a xs ws z vs run rest ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases i with
      | zero => contradiction
      | succ i =>
        simp only [List.map_cons] at layout
        obtain ⟨σ,tail,head,lay,rfl⟩ := BodyExpr.layoutCons layout
        have full := BodyExpr.layoutMore (Nat.le_of_succ_le le) head
        obtain ⟨t,term⟩ := children .here run full
        obtain ⟨ts,more,types⟩ := ih (Nat.lt_of_succ_lt_succ enough)
          (fun pos => children (.later run pos))
          (Nat.le_of_succ_le le) lay
        refine ⟨⟨σ,t⟩ :: ts,?_,by simp only [List.map_cons,types]⟩
        rw [trList,term,more]
        rfl

theorem tupleValue (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.tuple xs) s) w).run b = .ok (v,z))
    (enough : xs.length < n - charge c s - 1)
    (layout : lay c.st layDepth v.ty = some σ)
    (children : ItemTerms c Γ mark (d-3) b xs (tupleWants xs w) (n - charge c s - 1)) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark } (.mk (.tuple xs) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have checked := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at checked; contradiction
  | succ i =>
    obtain ⟨_,items,ty⟩ := BodyExpr.tupleRun checked
    rw [ty] at intrinsic
    obtain ⟨ts,lay,rfl⟩ := BodyExpr.tupleLayout intrinsic
    obtain ⟨terms,translated,types⟩ := tupleItems items enough children (Nat.sub_le _ _) lay
    subst ts
    let a := { c with met := mark }
    change ∃ t, tr (n - charge c s) .empty Γ a (.mk (.tuple xs) s) = .ok ⟨_,t⟩
    change trList _ .empty Γ a xs = .ok terms at translated
    rw [show n - charge c s = (n - charge c s - 1) + 1 by omega,tr.eq_def]
    cases want : a.wantAtRec a.unit s with
    | none => simp only [want,translated]; exact ⟨_,rfl⟩
    | some dst =>
      have hit : c.wantAtRec c.unit s = some dst := want
      have off : (a.met != some (a.unit,s.lo,s.hi)) = false := by
        simp [a,skip.resolve_left (by simp [hit])]
      simp only [want,off,Bool.false_eq_true,↓reduceIte,translated]
      exact ⟨_,rfl⟩

private theorem elementFrame (pos : Element d b xs ws n u e w i)
    (frame : BodyExpr.Frame st b Γ c) : BodyExpr.Frame st u Γ c := by
  induction pos with
  | here => exact frame
  | later before _ ih => exact ih (frame.transport (BodyExpr.exprPreserves before))

theorem rhsTuple (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.tuple xs) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.tuple xs) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : TupleChildren depth c Γ mark (d-3) b xs (tupleWants xs w) (n - charge c s - 1)) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark } (.mk (.tuple xs) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨enough,sites⟩ := tupleScan seen
  rw [← frame.finalState] at layout
  apply tupleValue skip run enough layout
  intro u e w i v z σ pos hit ly
  exact children pos (by rw [frame.finalState]; exact elementFrame pos frame) hit (sites pos) ly

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
