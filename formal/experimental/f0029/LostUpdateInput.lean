import SurfaceQuote
import Pipeline.Surface.GenG.LostUpdate

/-! Quote the parsed raw fixture, including spans. Parsing and quotation
locate the input only. Checking, translation and verdicts run in the kernel. -/
namespace F0029.LostUpdate
open Surface

elab "lost_update_input%" : term => quoteGraph Pipeline.Surface.GenG.lostUpdate

def graph : Graph := lost_update_input%

end F0029.LostUpdate
