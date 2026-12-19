import Pipeline.Surface.Tr.Whole.Records.BodyReplayMatch

/-! F0019, #440. A literal has its own type and optional constructor
resolution. Shorthand has only a path write. Check these at the
committed root without assuming success for any field value. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open BodyLimits (ScanCx Problem)
open RecordVisit (Row)
variable {c : ScanCx} {p : _root_.Surface.Path} {ts : List TypeExpr} {s : Span}
  {rows : List Row} {base : Option Expr} {i n : Nat} {err : Problem}

theorem Replayed.noRecordGap {g m} (twice : Replayed c (.mk (.struct p ts rows base) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (gap : Frontier err i (.job c n (.value (.mk (.struct p ts rows base) s))))
    (bad : Child.run i (.job c n (.value (.mk (.struct p ts rows base) s))) = .error err) :
    False := by
  have root := twice.rootAtFrontier hc gap bad
  generalize eq : ExprKind.struct p ts rows base = kind at gap
  cases gap with
  | record _ _ why => cases eq; exact RecordVisit.noDeclarationGap root (RecordVisit.remaining root why)
  | missing _ _ why => cases why <;> contradiction
  | emptyType =>
    rename_i lit _ _ _
    cases lit with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction
  | path form | compound form | nonValue form => cases form <;> contradiction

theorem CheckedPiece.recordInput {name : Ident} {e : Expr}
    (hit : (name,some e) ∈ RecordVisit.inputs rows base) :
    CheckedPiece (.mk (.struct p ts rows base) s) e := by
  intro d b v w z valid dest body
  obtain ⟨_,_,_,_,_,part,run,good⟩ := RecordVisit.entered body valid dest hit
  exact Piece.full part.slice run good

theorem Replayed.recordPath {g m j leaf} (twice : Replayed c (.mk (.struct p ts rows base) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (bad : Child.run i (.job c n (.value (.mk (.struct p ts rows base) s))) = .error err)
    (path : ChildPath i (.job c n (.value (.mk (.struct p ts rows base) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k fuel y, k < i ∧ Replayed c y ∧ ChildPath k (.job c fuel (.value y)) j leaf := by
  cases path with
  | here => exact False.elim (twice.noRecordGap hc gap bad)
  | down edge rest =>
    obtain ⟨rfl,step⟩ := RecordVisit.edgeOf edge
    obtain ⟨_,_,_,hit,tail⟩ := step.input rest gap
    exact ⟨_,_,_,Nat.lt_succ_self _,twice.child (CheckedPiece.recordInput hit),tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
