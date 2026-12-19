import SnapshotPages
import StoreControls

namespace F0029.Stores.Pages
open Machine Pipeline

-- Rollback retaining a written key reaches an invalid state. Both
-- models reject that row, but only the mutant emits it as a successor.
#guard (produce dirty "small").any fun c =>
  let tr := findBad c.model 4
  replayInv c.model tr 0 && c.clean tr &&
  match tr with
  | v :: w :: _ =>
    (checkedKey v).any fun target =>
    (checkedKey w).any fun origin =>
      (expand c.model origin).any (·.contains target) &&
      (expand transactions.model origin).any (!·.contains target) &&
      (expand c.model target).isNone && (expand transactions.model target).isNone &&
      tr.tail.all fun x => (checkedKey x).any fun k => (expand c.model k).isSome
  | _ => false

-- A decoded atom is a valid component but never a complete state.
#guard (unpack "0").isSome && (expand transactions.model "0").isNone

end F0029.Stores.Pages
