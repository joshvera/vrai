import Pipeline.Surface.Tr.Whole.Records.BodyStmtBraces
import Pipeline.Surface.Tr.Whole.Records.BodyValueTail

/-! F0019, #440. Tuple initializers outside expression roots. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyLimits.Failure (visit charge)
open BodyLayout (CollectionLiteral valueBudget)
open BodyExpr (Items Element tupleWants)
open Front (lay layDepth)

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {d n i : Nat} {e : SExpr}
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

theorem tupleScan (seen : Scanned 1000 (scanCx c) n (.value (.mk (.tuple xs) s))) :
    xs.length < n - charge c s - 1 ∧
    ∀ {d b ws u e w i}, Element d b xs ws (n - charge c s - 1) u e w i →
      Scanned 999 (scanCx c) i (.value e) := by
  let a := CollectionLiteral.values .tuple xs
  unfold Scanned at seen
  have support {q : BodyLimits.ScanCx}
      (ok : visit (999+1) q n (.value (.mk a.kind s)) = .ok ()) :
      xs.length < valueBudget q n s ∧
      ∀ {d b ws u e w i}, Element d b xs ws (valueBudget q n s) u e w i →
        visit 999 q i (.value e) = .ok () := by
    refine ⟨Nat.lt_of_not_ge fun h =>
      (CollectionLiteral.Issue.spent (a := a) h).rejects (d := 999) ok,?_⟩
    intro d b ws u e w i pos
    obtain ⟨j,mem,rfl⟩ := elementIndex pos
    have row : (e,j) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr mem
    exact (CollectionLiteral.Entry.item (shape := .tuple) row).passes (d := 999) ok
  exact support seen

/-- Only expression children at the actual checked position are
recursive. The lexical frame stays at the caller, whereas the translation
retains any conversion marker installed on the tuple itself. -/
def TupleChildren (c : Cx) (Γ : TyEnv) (mark : Option (Nat × Nat × Nat))
    (d : Nat) (b : St) (xs : List SExpr) (ws : List (Option Check.Ty)) (n : Nat) : Prop :=
  ∀ {u e w i v z σ}, Element d b xs ws n u e w i →
    BodyExpr.Frame c.st u Γ c → (Check.exprAt d e w).run u = .ok (v,z) →
    Scanned 999 (scanCx c) i (.value e) → lay c.st layDepth v.ty = some σ →
    ∃ t, tr i .empty Γ { c with met := mark } e = .ok ⟨σ,t⟩

private theorem tupleItems {vs ts}
    (items : Items d b xs ws z vs) (frame : BodyExpr.Frame c.st b Γ c)
    (enough : xs.length < n)
    (seen : ∀ {u e w i}, Element d b xs ws n u e w i → Scanned 999 (scanCx c) i (.value e))
    (children : TupleChildren c Γ mark d b xs ws n)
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
        obtain ⟨t,term⟩ := children .here frame run (seen .here) full
        have next := frame.transport (BodyExpr.exprPreserves run)
        obtain ⟨ts,more,types⟩ := ih next (Nat.lt_of_succ_lt_succ enough)
          (fun pos => seen (.later run pos)) (fun pos => children (.later run pos))
          (Nat.le_of_succ_le le) lay
        refine ⟨⟨σ,t⟩ :: ts,?_,by simp only [List.map_cons,types]⟩
        rw [trList,term,more]
        rfl

theorem rhsTuple (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.tuple xs) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.tuple xs) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : TupleChildren c Γ mark (d-3) b xs (tupleWants xs w) (n - charge c s - 1)) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark } (.mk (.tuple xs) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨enough,sites⟩ := tupleScan seen
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have checked := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at checked; contradiction
  | succ i =>
    obtain ⟨_,items,ty⟩ := BodyExpr.tupleRun checked
    rw [ty,← frame.finalState] at intrinsic
    obtain ⟨ts,lay,rfl⟩ := BodyExpr.tupleLayout intrinsic
    obtain ⟨terms,translated,types⟩ := tupleItems items (by rw [frame.finalState]; exact frame)
      enough (fun pos => sites pos) children (Nat.sub_le _ _) lay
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

/-- The value checker excludes incomplete conditionals and action-only
syntax. A generic path also needs an actual member to produce a value. -/
theorem checkedRhsForm (run : (Check.exprAt d e w).run b = .ok (v,z)) :
    ¬ BodyLayout.NonValue e.k ∧ ¬ ∃ p ts, e.k = .genericPath p ts none := by
  obtain ⟨k,s⟩ := e
  refine ⟨fun bad => BodyLayout.NonValue.impossible bad run,?_⟩
  rintro ⟨p,ts,eq⟩
  change k = .genericPath p ts none at eq
  subst k
  obtain ⟨i,_,_,_,trace⟩ := BodyExpr.traceExpr run
  have checked := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at checked; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k] at checked
    obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun checked
    contradiction

open scoped Classical in
/-- Collections, ranges and unary operations pass the budget after the
conversion and one expression step to their children. -/
def RhsRaw (act : Bool) (n : Nat) (Γ : TyEnv) (c : Cx) (mark : Option (Nat × Nat × Nat))
    (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty) (σ : Ty) : Prop :=
  match e.k with
  | .path p => Paths.ConstantChild c Γ mark (n-2) p e.sp σ
  | .genericPath _ _ (some _) => True
  | .struct p args gs none => Braces.Inputs act Γ { c with met := mark } (n-2) (d-4) b p args gs e.sp w
  | .struct p args gs (some x) =>
    Braces.SpreadInputs act Γ { c with met := mark } (n-2) (d-4) b p args gs x e.sp w σ
  | .tuple xs => TupleChildren c Γ mark (d-3) b xs (tupleWants xs w) (n-1)
  | .set (x::xs) => ListChildren c Γ mark (d-4) b (x::xs) (BodyExpr.setWant w) (n-1)
  | .seq (x::xs) => ListChildren c Γ mark (d-4) b (x::xs) (BodyExpr.seqWant w) (n-1)
  | .map xs => ∀ {κ υ}, σ = .map κ υ →
      RowChildren { c with met := mark } Γ (n-1) (d-3) b xs
        (BodyExpr.mapWants w).1 (BodyExpr.mapWants w).2 κ υ
  | .binary op l r =>
    if BodyExpr.Paired op l then Binary.PairChildren { c with met := mark } Γ (n-2) (d-6) b l r
    else if BodyExpr.Logical op ∨ BodyExpr.Arithmetic op then
      Binary.ChainChildren { c with met := mark } Γ n (d-4) b op l r e.sp σ
    else if Binary.Equality op then
      Binary.EqualityChildren { c with met := mark } Γ (n-2) (d-6) b l r
    else if op = .le then
      Binary.OrderChildren { c with met := mark } Γ (n-2) (d-6) b l r
    else if BodyLayout.Operand.Chain.Typed op then
      Binary.Fold.TypedChildren { c with met := mark } Γ n (d-5) op w b l r e.sp
    else Binary.Member.Inputs { c with met := mark } Γ (n-2) (d-4) b l r
  | .index x key => IndexChildren { c with met := mark } Γ (n-1) (d-3) b x key
  | .field x f => Fields.Inputs { c with met := mark } Γ n (d-3) b x f σ
  | .component x _ _ => EntryChild { c with met := mark } Γ (n-1) (d-3) b x none
  | .unary .not x => EntryChild { c with met := mark } Γ (n-1) (d-3) b x none
  | .unary .neg x => MinusOperand { c with met := mark } Γ (n-1) (d-3) b x
  | .range lo hi _ => Endpoints { c with met := mark } Γ (n-1) (d-3) b lo hi
  | .match_ x arms => MatchRhs.Inputs { c with met := mark } Γ n (d-3) b x arms e.sp w σ
  | .block blk => Nested.Inputs { c with met := mark } Γ (n-1) 998 (d-4) b w blk σ
  | .if_ test yes (some no) =>
    Conditional.Inputs { c with met := mark } Γ n (d-4) b w test yes no e.sp σ
  | _ => ¬ BodyLayout.NonValue e.k → (¬ ∃ p ts, e.k = .genericPath p ts none) →
      ∃ a, tr n .empty Γ { c with met := mark } e = .ok ⟨σ,a⟩

theorem rhsRaw {act : Bool} (tags : MatchRhs.Tags.Valid c.st) (space : EntrySpace c)
    (scope : BodyExpr.MatchScope c) (fresh : c.met = none)
    (bounds : c.unit < c.st.units.size ∧ n+3 ≤ d)
    (skip : c.wantAtRec c.unit e.sp = none ∨ mark = some (c.unit,e.sp.lo,e.sp.hi))
    (run : (Check.exprAt d e w).run b = .ok (v,z)) (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned 1000 (scanCx c) n (.value e)) (layout : lay st layDepth v.ty = some σ)
    (read : BodyExpr.NumericRead c e.sp σ)
    (tables : RhsTables c b z) (indices : RhsIndices b w) (slots : RhsSlots c b z e)
    (sites : Braces.Sites c d b e w z)
    (published : BodyRecords.PublishedRows c.st.types)
    (marker : Braces.Unmarked c mark d b e w v z)
    (reads : Braces.PredicateSources act c d b e w)
    (work : RhsRaw act (n - charge c e.sp) Γ c mark d b e w σ) :
    ∃ t, tr (n - charge c e.sp) .empty Γ { c with met := mark } e = .ok ⟨σ,t⟩ := by
  obtain ⟨k,sp⟩ := e
  unfold RhsRaw at work
  split at work
  · rename_i p h
    change k = .path p at h
    subst k
    exact Paths.plain skip run frame tables seen layout read work
  · rename_i p ts name h
    change k = .genericPath p ts (some name) at h
    subst k
    exact Paths.generic skip run frame tables seen layout
  · rename_i p args gs h
    change k = .struct p args gs none at h
    subst k
    exact Braces.rhsStruct published marker run frame tables indices sites seen read reads work
  · rename_i p args gs x h
    change k = .struct p args gs (some x) at h
    subst k
    exact Braces.rhsSpread published marker run frame tables sites seen layout reads work
  · rename_i xs h
    change k = .tuple xs at h
    subst k
    exact rhsTuple skip run frame seen layout work
  · rename_i x xs h
    change k = .set (x::xs) at h
    subst k
    exact rhsList (seq := false) (x := x) (xs := xs) skip run frame read seen layout work
  · rename_i x xs h
    change k = .seq (x::xs) at h
    subst k
    exact rhsList (seq := true) (x := x) (xs := xs) skip run frame read seen layout work
  · rename_i xs h
    change k = .map xs at h
    subst k
    exact rhsMap space fresh skip run frame read seen layout work
  · rename_i op l r h
    change k = .binary op l r at h
    subst k
    split at work
    · exact Binary.rhsPair (by assumption) fresh skip run frame seen layout work
    · split at work
      · exact Binary.rhsChain (by assumption) (by assumption) fresh skip run frame seen layout work
      · split at work
        · exact Binary.rhsEquality (by assumption) fresh skip run frame seen layout work
        · split at work
          · subst op
            exact Binary.rhsOrder fresh skip run frame seen layout work
          · split at work
            · exact Binary.Fold.rhsTyped (by assumption) fresh skip run frame seen layout work
            · have member : op = .in_ := Binary.Member.onlyRemaining (l := l)
                (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
              subst op
              exact Binary.Member.rhsMember fresh skip run frame seen layout work
  · rename_i x key h
    change k = .index x key at h
    subst k
    exact rhsIndex fresh skip run frame slots seen layout work
  · rename_i x f h
    change k = .field x f at h
    subst k
    exact Fields.rhsField fresh skip run frame tables slots seen layout work
  · rename_i x j js h
    change k = .component x j js at h
    subst k
    exact rhsComponent fresh skip run frame slots seen layout work
  · rename_i x h
    change k = .unary .not x at h
    subst k
    exact rhsNot fresh skip run frame slots seen layout work
  · rename_i x h
    change k = .unary .neg x at h
    subst k
    exact rhsMinus fresh skip run frame slots read seen layout work
  · rename_i lo hi inclusive h
    change k = .range lo hi inclusive at h
    subst k
    exact rhsRange fresh skip run frame seen layout work
  · rename_i x arms h
    change k = .match_ x arms at h
    subst k
    exact MatchRhs.rhsMatch tags fresh scope bounds skip run frame tables indices slots seen read work
  · rename_i blk h
    change k = .block blk at h
    subst k
    exact Nested.rhsBlock fresh skip run frame seen layout work
  · rename_i test yes no h
    change k = .if_ test yes (some no) at h
    subst k
    exact Conditional.rhsIf fresh skip run frame read seen layout work
  · obtain ⟨value,member⟩ := checkedRhsForm run
    exact work value member

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
