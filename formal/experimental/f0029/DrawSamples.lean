import MapWitness

namespace F0029.Draws
open TypedTLA

def gridState (alive : Int → Int → Bool) : Val :=
  let coords := [1,2,3,4]
  .map (sortEntries (coords.flatMap fun x => coords.map fun y =>
    (.pair (.int x) (.int y), .bool (alive x y))))

def pairMap (x y : Val) := Val.map [(.int 1,x),(.int 2,y)]

def bakeryState (first second : Val) : Val :=
  let zero := pairMap (.int 0) (.int 0)
  .pair zero (.pair (pairMap (.bool false) (.bool false))
    (.pair (pairMap (.set []) (.set [])) (.pair zero
      (.pair (pairMap (.int 1) (.int 2)) (pairMap first second)))))

def grids : List (List Val × Val) :=
  [gridState (fun _ _ => false),gridState (fun _ _ => true),gridState (fun x y => x == 2 && y ≤ 3)].map
    fun v => ([v],v)

def tickets : List (List Val × Val) :=
  let ncs := Val.inl (.bool false)
  let e1 := Val.inr ncs
  [(ncs,ncs),(ncs,e1),(e1,e1)].map fun (x,y) =>
    let zeros := pairMap (.int 0) (.int 0)
    let choices := [zeros,pairMap (.bool false) (.bool false),pairMap (.set []) (.set []),
      zeros,pairMap (.int 1) (.int 2),pairMap x y]
    (choices,bakeryState x y)

end F0029.Draws
