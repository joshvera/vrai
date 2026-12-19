import LifeSafety
import ModelResolveControls
import DrawSamples

namespace F0029.Cohort.Life
open Machine Machine.Controls TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

-- Keep only self.grid[(x,y)] in alive, dropping the guard for off-grid cells.
def unguarded := change game_of_life "alive" fun f =>
  match f.body with
  | .mk [] (.mk (.binary _ _ read) _) s => {f with body := .mk [] read s}
  | _ => f

def broken : Checked unguarded "four_by_four" :=
  (produce unguarded "four_by_four").get (by decide +kernel)

def blank := Draws.gridState fun _ _ => false

theorem off_grid_error :
    produce unguarded "four_by_four" = some broken ∧
    broken.source.initial = grid.source.initial ∧
    broken.source.starts blank ∧ broken.model.Init blank ∧
    broken.source.observations blank = [.ok (.bool true)] ∧
    broken.source.successors blank = ([],true) ∧
    broken.model.evA (Model.env blank) broken.model.next = ([],true) ∧
    ¬ broken.source.safe ∧ ¬ Safe broken.model := by
  have init : broken.source.initial = grid.source.initial := by kernel_rfl
  have start : broken.source.starts blank := by
    rw [Source.starts,init]
    apply starts_iff.mpr
    exact ⟨_,rfl,by decide +kernel,by decide +kernel⟩
  have err : broken.source.successors blank = ([],true) := by decide +kernel
  have bad : ¬ broken.source.safe := by
    intro ok
    have h := (ok.2.2.2 blank (.init start)).1
    rw [err] at h
    contradiction
  exact ⟨produce_complete _,init,start,by rwa [broken.starts],by decide +kernel,err,
    (broken.successors _).trans err,bad,fun ok => bad (broken.safe_iff.mp ok)⟩

-- A three-cell blinker switches axes after one step and returns after two.
def vertical := Draws.gridState fun x y => x == 2 && y ≤ 3
def horizontal := Draws.gridState fun x y => x ≤ 3 && y == 2

theorem blinker :
    grid.source.starts vertical ∧
    grid.source.successors vertical = ([horizontal],false) ∧
    grid.source.successors horizontal = ([vertical],false) := by
  refine ⟨starts_iff.mpr ⟨_,rfl,by decide +kernel,by decide +kernel⟩,?_,?_⟩ <;> decide +kernel

-- Missing keys, duplicate keys and non-Boolean values cannot be initial states.
theorem bad_keys :
    ¬ grid.source.starts (.map []) ∧
    ¬ grid.source.starts (.map (cells.map (fun k => (k,.int 0)))) ∧
    ¬ grid.source.starts (.map (cells.map (fun _ => (atCell 1 1,.bool false)))) := by
  simp only [starts_iff,Board,Val.map.injEq,exists_eq_left']
  decide +kernel

#print axioms off_grid_error
#print axioms blinker
#print axioms bad_keys
end F0029.Cohort.Life
