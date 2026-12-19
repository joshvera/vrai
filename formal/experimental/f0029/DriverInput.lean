import Induction

/- The inductive setting proposes additional conjuncts. Only the selected
entry model can contribute them. Keep the requested and strengthened
graphs separate, with all other settings and declarations unchanged. -/
namespace F0029.Driver
open Machine Induction Surface

structure Views where
  requested : Graph
  strengthened : Graph
  auxiliary : List Frame.Ref

def hint : ModelEntry → Bool
  | .set key .. => key.text == "inductive"
  | _ => false

def extend (extra : List Expr) : ModelEntry → ModelEntry
  | .set key (.mk (.seq refs) s) span =>
    .set key (.mk (.seq (if key.text == "invariants" then refs ++ extra else refs)) s) span
  | e => e

def views (g : Graph) (name : String) : Option Views := do
  let f :: rest := g.files | none
  guard (f.path == g.entry)
  let [m] := Frame.named f.ast.items name | none
  let hints := m.entries.filter hint
  if hints.isEmpty then return ⟨g,g,[]⟩
  let [.set _ (.mk (.seq extra) _) _] := hints | none
  let aux ← Frame.refs? extra
  guard (!aux.isEmpty)
  let goals := m.entries.filter (!hint ·)
  guard (goals.any fun | .set k (.mk (.seq _) _) _ => k.text == "invariants" | _ => false)
  let replace := fun entries =>
    { g with files := { f with ast := ⟨f.ast.items.map fun
      | .model item => .model (if item.name.text == name then {item with entries} else item)
      | other => other⟩ } :: rest }
  return ⟨replace goals,replace (goals.map (extend extra)),aux⟩

/-- The safety theorem for the strengthened model is useful only after
checking the original model too. Transfer just its observation prefix.
A failed induction proof supplies no counterexample. -/
theorem projectResult (target : Checked g name) (strong : Checked h name)
    (selected : g.models.contains name = true)
    (load : target.source.load = strong.source.load)
    (assumes : target.source.assumptions = strong.source.assumptions)
    (init : target.source.initial = strong.source.initial)
    (step : target.source.successors = strong.source.successors)
    (policy : target.source.frame.header.deadlock = strong.source.frame.header.deadlock)
    (subsetOf : ∀ v, ∃ rest, strong.source.observations v = target.source.observations v ++ rest)
    (verified : Result strong) : Result target := by
  have ready := load.trans verified.loaded.2
  have safe : target.source.safe := by
    have h := verified.source
    unfold Source.safe Source.starts Source.follows
    rw [assumes,init,step,policy]
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    intro v reachable
    obtain ⟨clean,observations,live⟩ := h.2.2.2 v reachable
    obtain ⟨rest,eq⟩ := subsetOf v
    rw [eq] at observations
    exact ⟨clean,fun r hr => observations r (List.mem_append_left _ hr),live⟩
  exact ⟨selected,produce_complete target,target.typed,⟨target.load_eq.trans ready,ready⟩,
    target.safe_iff.mpr safe,safe⟩

run_cmd audit ``projectResult
end F0029.Driver
