import Pipeline.Surface.Tr.Whole.Records.BodyStmtWindowEntry
import Pipeline.Surface.Tr.Whole.Records.BodyStmtProducts

/-! F0019, #440. Combine the callable and lexical cuts for both the
specialized and ordinary destination lookup of a let initializer. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.RecordingFrame
open BodyQuant (wantAddress)

variable {st b z u : St}
  {rs : BodyLimits.RequestRoots st} {e tail : SExpr} {act : Bool} {xs : List SStmt}
  {d n : Nat} {w : Option Check.Ty} {x : V} {s : Span}
  {c : Cx} {Γ : TyEnv}

/-- Expose every successful non-leaf body to the intrinsic walk.
Only children need to be disjoint from the initializer's own address. -/
theorem framed (run : (Check.exprAt d e w).run z = .ok (x,u))
    (nonleaf : ¬ RhsLeaf e) : FramedBody e := by
  obtain ⟨value,member⟩ := checkedRhsForm run
  obtain ⟨kind,sp⟩ := e
  cases kind with
  | bool _ => exact (nonleaf (.inl ⟨_,.boolean⟩)).elim
  | int _ => exact (nonleaf (.inl ⟨_,.integer⟩)).elim
  | selfValue => exact (nonleaf (.inl ⟨_,.receiver⟩)).elim
  | floatLit _ => exact (nonleaf (.inl ⟨_,.floating⟩)).elim
  | charLit _ => exact (nonleaf (.inl ⟨_,.char⟩)).elim
  | strLit _ => exact (nonleaf (.inl ⟨_,.string⟩)).elim
  | bitVec _ => exact (nonleaf (.inr ⟨_,rfl⟩)).elim
  | guardedMatch => exact (nonleaf (.inl ⟨_,.guarded⟩)).elim
  | try_ => exact (nonleaf (.inl ⟨_,.result⟩)).elim
  | hole | any | within | closure | lambda | random => exact (value (by constructor)).elim
  | if_ _ _ alt =>
    cases alt with
    | none => exact (value .if_).elim
    | some => exact .conditional
  | genericPath _ _ name =>
    cases name with
    | none => exact (member ⟨_,_,rfl⟩).elim
    | some => exact .generic
  | tuple xs => exact (.collection (.values .tuple xs))
  | set xs => exact (.collection (.values .set xs))
  | seq xs => exact (.collection (.values .seq xs))
  | map rows => exact (.collection (.pairs rows))
  | quant | block | setOf | seqOf | mapOf => exact (.scope (by constructor))
  | unary | range | field | component | index =>
    exact (.operands (by constructor <;> trivial))
  | binary => exact .binary
  | path => exact .path
  | match_ => exact .match_
  | struct => exact .struct
  | call => exact .call
  | method => exact .method

theorem outside {p : _root_.Surface.Pattern} {ann : Ann}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (start : BeforeRhs (p := p) act d b ann e w z)
    (run : (Check.exprAt d e w).run z = .ok (x,u)) : Outside c d z e w x u := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨witness⟩ := checkedHistory hc
  have site := letWindow selected here start run
  refine ⟨witness.source,?_,?_,?_⟩
  · rw [recordingStartOfStable (w := witness) (resolvedInputStability witness)]; rfl
  · rw [recordingStartOfStable (w := witness) (resolvedInputStability witness)]; rfl
  intro owner own
  obtain ⟨_,pair⟩ := alongPath (r := wantAddress c e.sp owner) witness selected here.path (by split <;> omega) site
    run rfl own.symm
  refine ⟨pair.1,pair.2.1,?_⟩
  intro leaf _ _ i v m depth trace
  exact pair.2.2 (framed run leaf) depth trace.body

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
