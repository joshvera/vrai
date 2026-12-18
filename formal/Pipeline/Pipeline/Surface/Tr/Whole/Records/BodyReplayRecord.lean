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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
