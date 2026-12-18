import Pipeline.Surface.Tr.Whole.Records.BodySlotDeclarations
import Pipeline.Surface.Tr.Whole.Records.BodySlotOrder

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {s t z st : St} {g : Graph} {m : String} {w : History g m st}
  {xs ys : List Visit} {v : Visit} {q : Block} {sp : Span}

def Focus.expect (k : Focus) (w : Option Check.Ty) : Focus := { k with key.expected := w }

variable {k : Focus} {y : Option Check.Ty}

/-- Reindex the protected value only after the expression has finished.
Source disjointness involves the address alone. -/
theorem Tables.expect (h : Tables k s) : Tables (k.expect y) s :=
  ⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,h.specs,h.calls,h.files⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
