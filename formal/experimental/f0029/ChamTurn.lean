import ChamObserve

namespace F0029.Cohort.Cham
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def turn (w : World) (i : Who) :=
  match game.source.plan.next with
  | .over x _ body => body.run game.source.size ((Source.bind (enc w)).extend x (key i))
  | _ => ([],true)

def stop : Outcomes := ([],false)
theorem turns (w : World) : game.source.successors (enc w) =
    together (turn w .a) (together (turn w .b) (together (turn w .c) (together (turn w .d) stop))) :=
  by kernel_rfl

def active (r : Rows) (i : Who) := !decide (hue (r i).color = hue .faded)
def put (r : Rows) (i : Who) (v : Cell) : Rows := fun j => if j = i then v else r j
def fade (r : Rows) (i : Who) := put r i {(r i) with color := .faded}

def first (r : Rows) (n : Int) (i : Who) :=
  let openSpot := B (decide (n < 4))
  together (reqR openSpot ([enc ⟨r,some i,n⟩],false))
    (reqR (notR openSpot) ([enc ⟨fade r i,none,n⟩],false))

theorem vacant (r : Rows) (n : Int) (i : Who) :
    turn ⟨r,none,n⟩ i = reqR (B (active r i)) (together stop (first r n i)) := by
  cases i <;> kernel_rfl

def mix (a b : Hue) : EvalRes :=
  match game.source.plan.functions[1]? with
  | none => .err
  | some f => f.body.eval game.source.size
      ((ValEnv.extend (fun _ => none) "c1" (hue a)).extend "c2" (hue b))

def paint (m : EvalRes) (r : Rows) (i : Who) (v : Val) :=
  updR m (.ok (key i)) (pairR (.ok v) (Raw.literal ((r i).met + 1)))

def meeting (r : Rows) (n : Int) (i j : Who) :=
  reqR (B (!decide (key j = key i))) <|
    bindA (mix (r i).color (r j).color) fun v =>
      let firstUpdate := paint (.ok (table r)) r i v
      retR (pairR (paint firstUpdate r j v)
        (pairR (.ok (place none)) (Raw.literal (n+1))))

theorem occupied (r : Rows) (n : Int) (i j : Who) :
    turn ⟨r,some j,n⟩ i = reqR (B (active r i)) (together (meeting r n i j) stop) := by
  cases i <;> cases j <;> kernel_rfl

#print axioms vacant
#print axioms occupied
end F0029.Cohort.Cham
