import CohortLarge
import DrawSamples

namespace F0029.Cohort
open Machine Pipeline TypedTLA
variable {g : _root_.Surface.Graph} {name : String}

def sample (c : Checked g name) (ds : List Val) (v : Val) : Bool :=
  let r := c.model.evA (Model.env v) c.model.next
  decide (witness c.source.size c.source.entry (fun _ => none) ds = some v) &&
    !r.2 && !r.1.isEmpty && c.model.invs.all (fun e => isTrue (c.model.ev (Model.env v) e))

def Demonstrated (c : Checked g name) (draws : List (List Val × Val)) : Prop :=
  draws ≠ [] ∧ ∀ p ∈ draws, c.source.starts p.2 ∧ c.model.Init p.2 ∧
    c.model.Local p.2 ∧ (c.source.successors p.2).1 ≠ []

theorem demonstrated (c : Checked g name)
    (h : !draws.isEmpty && draws.all (fun p : List Val × Val => sample c p.1 p.2) = true) :
    Demonstrated c draws := by
  have nonempty {α : Type} (xs : List α) : xs.isEmpty = false ↔ xs ≠ [] := by
    cases xs <;> simp
  simp only [Bool.and_eq_true, Bool.not_eq_true', nonempty, List.all_eq_true,
    sample, decide_eq_true_eq,isTrue_iff] at h
  refine ⟨h.1, fun p mem => ?_⟩
  obtain ⟨⟨⟨w,f⟩,n⟩,ok⟩ := h.2 p mem
  have start : c.source.starts p.2 := witness_sound w
  exact ⟨start,by rwa [c.starts],⟨f,ok,fun _ => n⟩,by rwa [← c.successors]⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

theorem grid_draws : Demonstrated grid Draws.grids := demonstrated _ (by decide +kernel)
theorem bakery_draws : Demonstrated tickets Draws.tickets := demonstrated _ (by decide +kernel)

-- A wrong domain, a missed choice and an extra choice cannot witness init.
#guard Draws.grids.all fun (_,v) => !sample grid [.map []] v
#guard Draws.tickets.all fun (ds,v) => !sample tickets ds.tail v && !sample tickets (ds ++ [v]) v

#print axioms witness_sound
#print axioms grid_draws
#print axioms bakery_draws
end F0029.Cohort
