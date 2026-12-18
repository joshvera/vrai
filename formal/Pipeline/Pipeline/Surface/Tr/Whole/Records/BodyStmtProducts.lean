import Pipeline.Surface.Tr.Whole.Records.BodyStmtBraces
import Pipeline.Surface.Tr.Whole.Records.BodyValueTail

/-! F0019, #440. Initializer translations by expression form. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyLimits.Failure (charge)
open BodyExpr (tupleWants)
open Front (lay layDepth)

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {d n i : Nat} {e : SExpr}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s : Span} {xs : List SExpr}
  {mark : Option (Nat × Nat × Nat)}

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
def RhsRaw (n : Nat) (Γ : TyEnv) (c : Cx) (mark : Option (Nat × Nat × Nat))
    (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty) (σ : Ty) : Prop :=
  match e.k with
  | .path p => Paths.ConstantChild c Γ mark (n-2) p e.sp σ
  | .genericPath _ _ (some _) => True
  | .struct p args gs none => Braces.Inputs Γ { c with met := mark } (n-2) (d-4) b p args gs e.sp w
  | .struct p args gs (some x) =>
    Braces.SpreadInputs Γ { c with met := mark } (n-2) (d-4) b p args gs x e.sp w σ
  | .tuple xs => TupleChildren 999 c Γ mark (d-3) b xs (tupleWants xs w) (n-1)
  | .set (x::xs) => ListChildren 999 c Γ mark (d-4) b (x::xs) (BodyExpr.setWant w) (n-1)
  | .seq (x::xs) => ListChildren 999 c Γ mark (d-4) b (x::xs) (BodyExpr.seqWant w) (n-1)
  | .map xs => ∀ {κ υ}, σ = .map κ υ →
      RowChildren 999 { c with met := mark } Γ (n-1) (d-3) b xs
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
  | .index x key => IndexChildren 999 { c with met := mark } Γ (n-1) (d-3) b x key
  | .field x f => Fields.Inputs { c with met := mark } Γ n (d-3) b x f σ
  | .component x _ _ => EntryChild { c with met := mark } Γ (n-1) (d-3) b x none
  | .unary .not x => EntryChild { c with met := mark } Γ (n-1) (d-3) b x none
  | .unary .neg x => MinusOperand 999 { c with met := mark } Γ (n-1) (d-3) b x
  | .range lo hi _ => Endpoints 999 { c with met := mark } Γ (n-1) (d-3) b lo hi
  | .match_ x arms => MatchRhs.Inputs { c with met := mark } Γ n (d-3) b x arms e.sp w σ
  | .block blk => Nested.Inputs { c with met := mark } Γ (n-1) 998 (d-4) b w blk σ
  | .if_ test yes (some no) =>
    Conditional.Inputs 999 { c with met := mark } Γ n (d-4) b w test yes no e.sp σ
  | _ => ¬ BodyLayout.NonValue e.k → (¬ ∃ p ts, e.k = .genericPath p ts none) →
      ∃ a, tr n .empty Γ { c with met := mark } e = .ok ⟨σ,a⟩

theorem rhsRaw (tags : MatchRhs.Tags.Valid c.st) (space : EntrySpace c)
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
    (reads : Braces.RowSources c d b e w)
    (work : RhsRaw (n - charge c e.sp) Γ c mark d b e w σ) :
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
    exact Braces.rhsStruct space fresh published marker run frame tables indices sites seen read reads work
  · rename_i p args gs x h
    change k = .struct p args gs (some x) at h
    subst k
    exact Braces.rhsSpread space fresh published marker run frame tables sites seen layout reads work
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
