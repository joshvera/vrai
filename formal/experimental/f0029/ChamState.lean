import ChamInput
import AllResults
import SourceBool

namespace F0029.Cohort.Cham
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

inductive Who where
  | a | b | c | d
  deriving DecidableEq, Repr

def key : Who → Val
  | .a => .int 1
  | .b => .int 2
  | .c => .int 3
  | .d => .int 4

inductive Hue where
  | blue | red | yellow | faded
  deriving DecidableEq, Repr

def hue : Hue → Val
  | .blue => .inl (.bool false)
  | .red => .inr (.inl (.bool false))
  | .yellow => .inr (.inr (.inl (.bool false)))
  | .faded => .inr (.inr (.inr (.bool false)))

structure Cell where
  color : Hue
  met : Int

abbrev Rows := Who → Cell

structure World where
  rows : Rows
  waiting : Option Who
  total : Int

def entry (v : Cell) : Val := .pair (hue v.color) (.int v.met)
def table (r : Rows) := Val.map [
  (.int 1,entry (r .a)), (.int 2,entry (r .b)), (.int 3,entry (r .c)), (.int 4,entry (r .d))]

def place : Option Who → Val
  | none => .inl (.bool false)
  | some j => .inr (key j)

def enc (w : World) := Val.pair (table w.rows) (.pair (place w.waiting) (.int w.total))

def sum (r : Rows) := (r .a).met + ((r .b).met + ((r .c).met + ((r .d).met + 0)))

-- Once a pair is formed it counts twice. A waiting player is
-- possible only before the quota. Colors impose no further condition.
structure Inv (w : World) : Prop where
  quota : 0 ≤ w.total ∧ w.total ≤ 4
  pending : w.waiting ≠ none → w.total < 4
  bound : ∀ i, 0 ≤ (w.rows i).met ∧ (w.rows i).met ≤ w.total
  balance : sum w.rows = 2 * w.total

def Valid (v : Val) := ∃ w, Inv w ∧ v = enc w

def initial (a b c d : Hue) : World :=
  ⟨fun i => ⟨match i with | .a => a | .b => b | .c => c | .d => d, 0⟩,none,0⟩

def initialWorlds : List World :=
  let colors := [Hue.blue,.red,.yellow]
  colors.flatMap fun a => colors.flatMap fun b => colors.flatMap fun c => colors.map (initial a b c)

theorem starts : AllResults Valid game.source.initial ∧ game.source.initial.1 ≠ [] := by
  have init : game.source.initial = (initialWorlds.map enc,false) := by decide +kernel
  rw [init]
  refine ⟨⟨rfl,?_⟩,by decide +kernel⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  refine ⟨w,?_,rfl⟩
  simp only [initialWorlds,List.mem_flatMap,List.mem_map] at hw
  obtain ⟨a,_,b,_,c,_,d,_,rfl⟩ := hw
  exact ⟨by simp [initial],fun h => False.elim (h rfl),fun _ => ⟨Int.le_refl _,Int.le_refl _⟩,rfl⟩

#print axioms starts
end F0029.Cohort.Cham
