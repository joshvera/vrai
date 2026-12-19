import Pipeline.Surface.Tr.Whole.Records.BodyStmtEmpty
import Pipeline.Surface.Tr.Whole.Records.BodyExprElements

/-! F0019, #440. Match source indices to the actual sibling checks,
including a later seed whose result is reused in the loop. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge)
open BodyLayout (CollectionLiteral valueBudget)
open BodyExpr (StepPosition ListPosition Schedule exprPreserves)
open Front (lay layDepth)

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {d n i : Nat} {e : SExpr}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s : Span} {xs : List SExpr}
  {mark : Option (Nat × Nat × Nat)}

theorem literalVisits {depth : Nat} {a : CollectionLiteral}
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk a.kind s))) :
    a.count < n - charge c s - 1 ∧
      ∃ q : ScanCx, q.toCx = scanCx c ∧ ∀ {child},
        CollectionLiteral.Entry q (n - charge c s - 1) a child → child.run depth = .ok () := by
  have scan : ∃ q : ScanCx, q.toCx = scanCx c ∧ visit (depth+1) q n (.value (.mk a.kind s)) = .ok () := by
    unfold Scanned at seen
    exact ⟨_,rfl,seen⟩
  obtain ⟨q,eq,ok⟩ := scan
  have budget : valueBudget q n s = n - charge c s - 1 := by
    unfold valueBudget
    rw [eq]
    rfl
  rw [← budget]
  exact ⟨Nat.lt_of_not_ge fun h => (CollectionLiteral.Issue.spent (a := a) h).rejects
    (d := depth) ok,q,eq,fun row => row.passes (d := depth) ok⟩

private theorem stepFrame {pre indices t} (frame : BodyExpr.Frame st b Γ c)
    (pos : StepPosition d xs pre b indices w i u t) : BodyExpr.Frame st u Γ c := by
  induction pos with
  | here => exact frame
  | next _ run _ ih => exact ih (frame.transport (exprPreserves run))
  | skip _ _ ih => exact ih frame

theorem listFrame {t} (frame : BodyExpr.Frame st b Γ c)
    (pos : ListPosition d xs b w i u t) : BodyExpr.Frame st u Γ c := by
  cases pos with
  | direct _ pos => exact stepFrame frame pos
  | first => exact frame
  | later _ run pos => exact stepFrame (frame.transport (exprPreserves run)) pos

/-- Child hypotheses at the inferred or declared element layout. -/
def ListChildren (depth : Nat) (c : Cx) (Γ : TyEnv) (mark : Option (Nat × Nat × Nat))
    (d : Nat) (b : St) (xs : List SExpr) (w : Option Check.Ty) (n : Nat) : Prop :=
  ∀ {j u t v z σ q}, j < xs.length → ListPosition d xs b w j u t →
    BodyExpr.Frame c.st u Γ c → (Check.exprAt d xs[j]! t).run u = .ok (v,z) →
    ScanCx.toCx q = scanCx c → expected depth q (n-1-j) xs[j]! = .ok () →
    lay c.st layDepth v.ty = some σ →
    ∃ a, trAt (n-1-j) .empty Γ { c with met := mark } σ xs[j]! = .ok a

private theorem indexedTerms (enough : xs.length < n)
    (terms : ∀ j, j < xs.length → ∃ a, trAt (n-1-j) .empty Γ c σ xs[j]! = .ok a) :
    ∃ ts, trListAt n .empty Γ c σ xs = .ok ts := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => contradiction
    | succ => exact ⟨[],by rw [trListAt]; rfl⟩
  | cons x xs ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.length_cons] at enough terms
      obtain ⟨_,head⟩ := terms 0 (by omega)
      simp only [Nat.add_sub_cancel,Nat.sub_zero,List.getElem!_cons_zero] at head
      obtain ⟨_,tail⟩ := ih (n := n) (by omega) (fun j lt => by
        have later := terms (j+1) (Nat.succ_lt_succ lt)
        rwa [List.getElem!_cons_succ,show n+1-1-(j+1) = n-1-j by omega] at later)
      rw [trListAt,head,tail]
      exact ⟨_,rfl⟩

theorem listTerms {depth : Nat} {ty q} (schedule : Schedule d xs b ty z w)
    (frame : BodyExpr.Frame c.st b Γ c) (enough : xs.length < n)
    (caller : ScanCx.toCx q = scanCx c)
    (seen : ∀ {x j}, (x,j) ∈ xs.zipIdx → expected depth q (n-1-j) x = .ok ())
    (layout : lay c.st layDepth ty = some σ) (children : ListChildren depth c Γ mark d b xs w n) :
    ∃ ts, trListAt n .empty Γ { c with met := mark } σ xs = .ok ts := by
  apply indexedTerms enough
  intro j lt
  obtain ⟨_,_,_,_,pos,run,shape⟩ := schedule.element j lt
  have row : (xs[j]!,j) ∈ xs.zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [getElem!_pos xs j lt,List.getElem?_eq_getElem lt]
  exact children lt pos (listFrame frame pos) run caller (seen row) ((shape _ _).trans layout)

theorem markedRead (read : BodyExpr.NumericRead c s σ) :
    ({ c with met := mark } : Cx).tyAt s = .ok σ := by
  let a := { c with met := mark }
  change a.tyAt s = .ok σ
  change BodyExpr.NumericRead a s σ at read
  unfold BodyExpr.NumericRead at read
  cases h : a.tyAtRec a.unit s with
  | none => rw [h] at read; contradiction
  | some t =>
    rw [h] at read
    change lay a.st layDepth t = some σ at read
    simp [Cx.tyAt,Cx.checkTy,Cx.lay,h,read,pure,Except.pure,Bind.bind,Except.bind]

theorem skipMeeting (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi)) :
    let a := { c with met := mark }
    a.wantAtRec a.unit s = none ∨
      ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false := by
  let a := { c with met := mark }
  cases h : c.wantAtRec c.unit s with
  | none => exact .inl h
  | some dst =>
    have off := skip.resolve_left (by simp [h])
    exact .inr ⟨dst,h,by simp [off]⟩

/-- listShape is set syntax for false and sequence syntax for true. -/
def listShape (seq : Bool) (items : List SExpr) : ExprKind :=
  if seq then .seq items else .set items

/-- The scanner follows the list at its actual depth. The caller may
use the elements directly when translating a set at a fixed width. -/
theorem listValues {depth : Nat} {seq : Bool} {x : SExpr}
    (run : (Check.exprAt d (.mk (listShape seq (x::xs)) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (listShape seq (x::xs)) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : ListChildren depth c Γ mark (d-4) b (x::xs)
      (if seq then BodyExpr.seqWant w else BodyExpr.setWant w) (n - charge c s - 1)) :
    ∃ τ, σ = (if seq then .seq τ else .set τ) ∧ 1 < n - charge c s ∧
      ∃ ts, trListAt (n - charge c s - 1) .empty Γ { c with met := mark } τ (x::xs) = .ok ts := by
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  rw [← frame.finalState] at intrinsic
  have caller : BodyExpr.Frame c.st b Γ c := by rw [frame.finalState]; exact frame
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases seq with
    | false =>
      obtain ⟨_,_,rfl,ty,schedule⟩ := BodyExpr.setRun body
      rw [ty] at intrinsic
      obtain ⟨τ,rfl,elem⟩ := BodyExpr.setLayout intrinsic
      obtain ⟨enough,q,eq,visits⟩ := literalVisits (a := .values .set (x::xs)) (c := c) (n := n) (s := s) seen
      exact ⟨τ,rfl,by omega,listTerms schedule caller enough eq
        (fun mem => visits (.item mem)) elem children⟩
    | true =>
      obtain ⟨_,_,rfl,ty,schedule⟩ := BodyExpr.seqRun body
      rw [ty] at intrinsic
      obtain ⟨τ,rfl,elem⟩ := BodyExpr.seqLayout intrinsic
      obtain ⟨enough,q,eq,visits⟩ := literalVisits (a := .values .seq (x::xs)) (c := c) (n := n) (s := s) seen
      exact ⟨τ,rfl,by omega,listTerms schedule caller enough eq
        (fun mem => visits (.item mem)) elem children⟩

theorem rhsList {depth : Nat} {seq : Bool} {x : SExpr}
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (listShape seq (x::xs)) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (read : BodyExpr.NumericRead c s σ)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (listShape seq (x::xs)) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : ListChildren depth c Γ mark (d-4) b (x::xs)
      (if seq then BodyExpr.seqWant w else BodyExpr.setWant w) (n - charge c s - 1)) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (listShape seq (x::xs)) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  have typed : a.tyAt s = .ok σ := markedRead read
  have bypass : a.wantAtRec a.unit s = none ∨
      ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  change ∃ t, tr _ .empty Γ a _ = .ok ⟨σ,t⟩
  obtain ⟨τ,rfl,room,_,terms⟩ := listValues run frame seen layout children
  change trListAt _ .empty Γ a τ (x::xs) = .ok _ at terms
  rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
  cases seq <;> rcases bypass with eq | ⟨_,eq,off⟩ <;>
    simp only [listShape,Bool.false_eq_true,↓reduceIte,tr, *, Bind.bind,Except.bind] <;>
    exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
