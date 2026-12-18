import Pipeline.Surface.Tr.Whole.Records.BodyStmtBraces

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

open scoped Classical in
/-- Collections, ranges and unary operations pass the budget after the
conversion and one expression step to their children. -/
def RhsRaw (n : Nat) (Γ : TyEnv) (c : Cx) (mark : Option (Nat × Nat × Nat))
    (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty) (σ : Ty) : Prop :=
  match e.k with
  | .path p => Paths.DefinitionWork 999 c Γ mark (n-2) p e.sp σ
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
  | .binary op l r => Binary.Inputs 999 { c with met := mark } Γ n d b op l r e.sp w σ
  | .index x key => IndexChildren 999 { c with met := mark } Γ (n-1) (d-3) b x key
  | .field x f => Fields.Inputs 999 { c with met := mark } Γ n (d-3) b x f σ
  | .component x _ _ => EntryChild { c with met := mark } Γ (n-1) (d-3) b x none
  | .unary .not x => EntryChild { c with met := mark } Γ (n-1) (d-3) b x none
  | .unary .neg x => MinusOperand 999 { c with met := mark } Γ (n-1) (d-3) b x
  | .range lo hi _ => Endpoints 999 { c with met := mark } Γ (n-1) (d-3) b lo hi
  | .match_ x arms => MatchRhs.Inputs 999 { c with met := mark } Γ n (d-3) b x arms e.sp w σ
      (MatchRhs.SubjectWork 999 c Γ mark (n-1) b x)
  | .quant .all bs block =>
    Quantified.Inputs 999 { c with met := mark } Γ n (d-4) b true bs block e.sp
  | .quant .exists_ bs block =>
    Quantified.Inputs 999 { c with met := mark } Γ n (d-4) b false bs block e.sp
  | .block blk => Nested.Inputs { c with met := mark } Γ (n-1) 998 (d-4) b w blk σ
  | .if_ test yes (some no) =>
    Conditional.Inputs 999 { c with met := mark } Γ n (d-4) b w test yes no e.sp σ
  | _ => ¬ BodyLayout.NonValue e.k → (¬ ∃ p ts, e.k = .genericPath p ts none) →
      ∃ a, tr n .empty Γ { c with met := mark } e = .ok ⟨σ,a⟩

/-- Dispatch at the reached let. A top-level match uses the selected
job's recording intervals in both the marked and unmarked paths. -/
theorem rhsRaw {rs : BodyLimits.RequestRoots st} {act before p ann pos rest tail fuel}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then d+1 else d) before
      (.let_ p ann e pos :: rest) tail fuel Γ c)
    (start : BeforeRhs (p := p) act d before ann e w b)
    (budget : n ≤ fuel)
    (space : EntrySpace c) (ms : MatchSpace c) (support : Quantified.Support c)
    (fresh : c.met = none) (depth : n+5 ≤ d)
    (skip : c.wantAtRec c.unit e.sp = none ∨ mark = some (c.unit,e.sp.lo,e.sp.hi))
    (run : (Check.exprAt d e w).run b = .ok (v,z)) (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned 1000 (scanCx c) n (.value e)) (layout : lay st layDepth v.ty = some σ)
    (read : BodyExpr.NumericRead c e.sp σ)
    (sites : Braces.Sites c d b e w z)
    (published : BodyRecords.PublishedRows c.st.types)
    (marker : Braces.Unmarked c mark d b e w v z)
    (reads : Braces.RowSources c d b e w)
    (work : RhsRaw (n - charge c e.sp) Γ c mark d b e w σ) :
    ∃ t, tr (n - charge c e.sp) .empty Γ { c with met := mark } e = .ok ⟨σ,t⟩ := by
  have tables := here.rhsTables selected start run
  have indices := here.rhsIndices selected start
  have slots := here.rhsSlots selected start run
  obtain ⟨k,sp⟩ := e
  unfold RhsRaw at work
  split at work
  · rename_i p h
    change k = .path p at h
    subst k
    exact Paths.plain skip run frame tables seen layout read (Paths.definitionChild (depth := 999) selected here work)
  · rename_i p ts name h
    change k = .genericPath p ts (some name) at h
    subst k
    exact Paths.generic skip run frame tables seen layout
  · rename_i p args gs h
    change k = .struct p args gs none at h
    subst k
    exact Braces.rhsStruct space fresh ms support depth published marker run frame tables indices sites
      seen read reads work
  · rename_i p args gs x h
    change k = .struct p args gs (some x) at h
    subst k
    exact Braces.rhsSpread space fresh ms support depth published marker run frame tables indices sites
      seen layout reads work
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
    exact Binary.rhsBinary fresh skip run frame seen layout work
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
    obtain ⟨depth',rfl⟩ : ∃ i, d = i+3 := ⟨d-3,by omega⟩
    exact MatchRhs.Inputs.translateLet (scanDepth := 998) (d := depth') work selected here
      start run frame seen (by omega) skip layout
  · rename_i bs block h
    change k = .quant .all bs block at h
    subst k
    cases block
    exact Quantified.rhsBoolean true support fresh skip run frame indices tables slots seen layout work
  · rename_i bs block h
    change k = .quant .exists_ bs block at h
    subst k
    cases block
    exact Quantified.rhsBoolean false support fresh skip run frame indices tables slots seen layout work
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
