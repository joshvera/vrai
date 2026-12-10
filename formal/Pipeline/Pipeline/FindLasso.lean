import Pipeline.RefineVerify
import Pipeline.LiveRefute

/-!
# Finding a fair lasso (untrusted)

The search for the witness of a liveness violation, on the graph of the model's states that
the refinement check's hints use (`View.stateGraph`). Nothing here is proved and nothing needs to
be: `refuteStab`, `refuteLeads` and `refuteRefine` check the lasso that comes out, so a wrong
search only fails to refute.

A `Query` is a graph with the fairness conditions the cycle must satisfy, the states it may
use, the states it must visit one of (`Scc.Graph.recs`), and segments one of which the stem
must end with before it enters those states. `find` answers it:

1. the states that the segments reach;
2. among them, a strongly connected set that is a fair cycle through a `recs` state, by the
   levels of `Scc.level`: a component whose tag is `dead` and that holds a `recs` state is
   one, and under a failing strong condition the search goes on among the states that do not
   enable it (fair-cycle detection for Streett conditions);
3. a closed walk in that set through a `recs` state and, per fairness condition, a step of its
   action or (weak) a state that does not enable it;
4. a stem: a shortest path from an initial state to a segment, the segment, and a shortest
   path from it to the walk.

Every function is structural on fuel or a list, so that the kernel reduces it.
`refuteStabK`, `refuteLeadsK` and `refuteRefineK` are for `decide +kernel`, the `…N` ones for
`native_decide`.
-/

namespace Pipeline

open TypedTLA

namespace FindLasso

/-! ## Paths -/

/-- The unseen `ok` nodes among `ys`, each as a trace (newest first) that extends `tr`. -/
def expand (ok : Nat → Bool) (tr : List Nat) :
    List Nat → Array Bool → List (List Nat) → Array Bool × List (List Nat)
  | [], seen, acc => (seen, acc)
  | y :: ys, seen, acc =>
    if ok y && !seen.getD y true then
      expand ok tr ys (seen.setIfInBounds y true) ((y :: tr) :: acc)
    else expand ok tr ys seen acc

/-- One level of the breadth-first search: the traces that extend the frontier's. -/
def sweep (succ : Nat → List Nat) (ok : Nat → Bool) :
    List (List Nat) → Array Bool → List (List Nat) → Array Bool × List (List Nat)
  | [], seen, nxt => (seen, nxt)
  | tr :: rest, seen, nxt => match tr with
    | [] => sweep succ ok rest seen nxt
    | x :: _ => match expand ok tr (succ x) seen nxt with
      | (seen', nxt') => sweep succ ok rest seen' nxt'

def bfs (succ : Nat → List Nat) (ok dst : Nat → Bool) :
    Nat → List (List Nat) → Array Bool → Option (List Nat) × Array Bool
  | 0, _, seen => (none, seen)
  | fuel + 1, fr, seen =>
    match fr.find? (fun tr => match tr with
        | x :: _ => dst x
        | [] => false) with
    | some tr => (some tr.reverse, seen)
    | none => match fr with
      | [] => (none, seen)
      | _ => match sweep succ ok fr seen [] with
        | (seen', nxt) => bfs succ ok dst fuel nxt seen'

/-- Breadth-first search among the `ok` nodes of `0 .. n-1`: a shortest path from a node of
`srcs` to a `dst` node, oldest first, and the nodes seen (all that `srcs` reach, when there
is no path). -/
def search (n : Nat) (succ : Nat → List Nat) (ok : Nat → Bool) (srcs : List Nat)
    (dst : Nat → Bool) : Option (List Nat) × Array Bool :=
  let srcs := srcs.filter ok
  bfs succ ok dst (n + 1) (srcs.map ([·]))
    (srcs.foldl (fun seen x => seen.setIfInBounds x true) (Array.replicate n false))

/-! ## A fair strongly connected set -/

def succOf (g : Scc.Graph) (x : Nat) : List Nat := (g.edges.getD x []).map (·.1)

/-- A `recs` node and the nodes of its component, for a component of some level that
`Scc.level` tags `dead`: every weak condition has a step inside or a node that does not
enable it, and every strong condition a step inside or no node that enables it. -/
def fairComp (g : Scc.Graph) : Nat → Array Bool → Array (List Nat) → Option (Nat × List Nat)
  | 0, _, _ => none
  | fuel + 1, alive, rk =>
    if alive.toList.any id then
      match Scc.level g alive rk with
      | (alive', rk') =>
        let nodes := List.range alive.size
        let last (x : Nat) : Nat := (rk'.getD x []).getLastD 0
        let isAlive (x : Nat) : Bool := alive.getD x false
        match nodes.find? fun x =>
            isAlive x && g.recs.getD x false && last x % (g.strong.length + 1) == 0 with
        | some r => some (r, nodes.filter fun y => isAlive y && last y == last r)
        | none => fairComp g fuel alive' rk'
    else none

/-- A closed walk from `r` among `members`, as the states before it comes back to `r`: per
fairness condition, through a step of its action if `members` have one, else (weak) through a
node that does not enable it. One node if the walk does not move: a stutter. -/
def tour (g : Scc.Graph) (n r : Nat) (members : List Nat) : List Nat :=
  let inC : Array Bool :=
    members.foldl (fun a x => a.setIfInBounds x true) (Array.replicate n false)
  let ok (x : Nat) : Bool := inC.getD x false
  let inner : List (Nat × Nat × List Nat) := members.flatMap fun x =>
    (g.edges.getD x []).filterMap fun (y, ls) => if ok y then some (x, y, ls) else none
  let way : List Nat := (List.range g.strong.length).flatMap fun i =>
    match inner.find? (fun e => e.2.2.contains i) with
    | some (x, y, _) => [x, y]
    | none =>
      if g.strong.getD i false then []
      else (members.find? fun x => !(g.enabled.getD x []).getD i true).toList
  let walk : List Nat × Nat := (way ++ [r]).foldl (fun acc w =>
    match (search n (succOf g) ok [acc.2] (· == w)).1 with
    | some p => (p.tail.reverse ++ acc.1, w)
    | none => acc) ([r], r)
  match walk.1.tail.reverse with
  | [] => [r]
  | c => c

/-! ## The lasso -/

/-- What to look for, on the indices of the states. -/
structure Query where
  /-- The fairness conditions, the steps the cycle may take, and the states it must visit one
  of. -/
  g : Scc.Graph
  /-- The states the cycle, and the stem after its segment, stay in. -/
  inU : Array Bool
  /-- The stem ends one of these before it goes on in `inU`. -/
  segs : List (List Nat)

/-- A stem and a cycle for `q`, as indices. `succAll` are all moves and `inits` the initial
states. -/
def find (succAll : Nat → List Nat) (inits : List Nat) (q : Query) :
    Option (List Nat × List Nat) :=
  let n := q.inU.size
  let ok (x : Nat) : Bool := q.inU.getD x false
  let starts := q.segs.filterMap (·.getLast?)
  let alive := (search n (succOf q.g) ok starts (fun _ => false)).2
  match fairComp q.g (q.g.strong.length + 1) alive (Array.replicate n []) with
  | none => none
  | some (r, members) =>
    match (search n (succOf q.g) ok starts (· == r)).1 with
    | none => none
    | some toCycle =>
      match q.segs.find? (fun sg => sg.getLast? == toCycle.head?) with
      | none => none
      | some sg =>
        match (search n succAll (fun _ => true) inits (fun x => sg.head? == some x)).1 with
        | none => none
        | some toSeg => some ((toSeg ++ sg.tail ++ toCycle.tail).dropLast, tour q.g n r members)

/-- The lasso of the states with these indices. -/
def lassoOf (S : Array Val) (p : List Nat × List Nat) : Option (Lasso Val) :=
  match p.2.map (S.getD · default) with
  | [] => none
  | h :: t => some ⟨p.1.map (S.getD · default), h, t⟩

/-- `find` on a model's states. -/
def findOn (M : Model) (sg : StateGraph Val Val) (S : List Val) (q : Query) : Option (Lasso Val) :=
  (find (fun x => match sg.infos[x]? with
      | some i => i.edges.map (·.1)
      | none => [])
    ((M.evA (fun _ => none) M.init).1.map sg.ix) q).bind (lassoOf S.toArray)

/-- The model with `WF(next)` first among its fairness conditions: what the cycle of a
violation of `Stab` or `LeadsTo` satisfies. -/
def withNextFair (M : Model) : Model := { M with fairness := M.nextFair :: M.fairness }

/-- The graph of a model's states `S` for `Stab` and `LeadsTo`: no spec, the identity mapping. -/
def liveGraph (M : Model) (S : List Val) : StateGraph Val Val :=
  (withNextFair M).view.stateGraph ({ M with fairness := [] } : Model).view some S

/-- Each node of `xs` as a segment. -/
def single (xs : List Nat) : List (List Nat) := xs.map ([·])

/-- A fair lasso whose cycle holds a state where `P` is not `true`. -/
def stab (M : Model) (P : Expr) (S : List Val) : Option (Lasso Val) :=
  let sg := liveGraph M S
  let all := Array.replicate S.length true
  findOn M sg S
    { g := graphOf (withNextFair M).view.strongs sg.infos all (S.map (!holdsB M P ·)).toArray
        (fun _ => true)
      inU := all
      segs := single ((M.evA (fun _ => none) M.init).1.map sg.ix) }

/-- A fair lasso through a state where `P` is `true` and `Q` is not, among states where `Q`
is not `true` from there on. -/
def leads (M : Model) (P Q : Expr) (S : List Val) : Option (Lasso Val) :=
  let sg := liveGraph M S
  let notQ := (S.map (!holdsB M Q ·)).toArray
  findOn M sg S
    { g := graphOf (withNextFair M).view.strongs sg.infos notQ (Array.replicate S.length true)
        (fun _ => true)
      inU := notQ
      segs := single ((S.zipIdx.filter fun (s, _) => holdsB M P s && !holdsB M Q s).map (·.2)) }

/-- Candidates for a violated refinement. The first is a fair lasso through a state or a step
that the spec does not have: an initial state whose image is not initial, a state where the
mapping errs, a step whose image is neither a step of the spec nor a stutter. Then one per
fairness condition of the spec: a fair lasso on whose cycle the image violates it
(`obGraph`). -/
def refine (M A : Model) (f : Expr) (S : List Val) : List (Lasso Val) :=
  let sg := M.view.stateGraph A.view (mapOf M f) S
  let all := Array.replicate S.length true
  let ai := (A.evA (fun _ => none) A.init).1
  let bad : List (List Nat) :=
    single (((M.evA (fun _ => none) M.init).1.filter fun s => !memB (mapAt M f s) ai).map sg.ix) ++
    S.flatMap fun s =>
      let u := mapAt M f s
      let an := succs A A.next u
      (if (mapOf M f s).isSome then [] else [[sg.ix s]]) ++
      ((succs M M.next s).filter fun s' =>
        let u' := mapAt M f s'
        !(StateEq.eq u' u || memB u' an)).map fun s' => [sg.ix s, sg.ix s']
  let qs : List Query :=
    { g := graphOf M.view.strongs sg.infos all all (fun _ => true), inU := all, segs := bad } ::
    A.fairness.zipIdx.map fun (b, j) =>
      match obGraph M.view.strongs sg.infos b.strong j with
      | (g, inU) =>
        { g, inU, segs := single ((List.range S.length).filter (inU.getD · false)) }
  qs.filterMap (findOn M sg S)

end FindLasso

/-! ## Search and check in one closed term -/

/-- The states the kernel's search finds, in `Val.cmp` order. -/
def statesK (M : Model) (fuel : Nat) : List Val := (SearchK.search M fuel).toList

/-- The states the compiler's search finds, in `Val.cmp` order; none if it stops. -/
def statesN (M : Model) : List Val :=
  match searchSorted M with
  | .ok S => S
  | .error _ => []

/-- `refuteStab` on the lasso the search finds among the states `S`. -/
def refuteStabOn (M : Model) (P : Expr) (S : List Val) : Bool :=
  (FindLasso.stab M P S).any (refuteStab M P)

/-- `refuteLeads` on the lasso the search finds among the states `S`. -/
def refuteLeadsOn (M : Model) (P Q : Expr) (S : List Val) : Bool :=
  (FindLasso.leads M P Q S).any (refuteLeads M P Q)

/-- `refuteRefine` on some lasso the search finds among the states `S`. -/
def refuteRefineOn (M A : Model) (f : Expr) (S : List Val) : Bool :=
  (FindLasso.refine M A f S).any (refuteRefine M A f)

theorem refuteStabOn_sound {M : Model} {P : Expr} {S : List Val}
    (h : refuteStabOn M P S = true) : ¬ Stab M P := by
  obtain ⟨l, -, hl⟩ := (Option.any_eq_true _ _).1 h
  exact refuteStab_sound hl

theorem refuteLeadsOn_sound {M : Model} {P Q : Expr} {S : List Val}
    (h : refuteLeadsOn M P Q S = true) : ¬ LeadsTo M P Q := by
  obtain ⟨l, -, hl⟩ := (Option.any_eq_true _ _).1 h
  exact refuteLeads_sound hl

theorem refuteRefineOn_sound {M A : Model} {f : Expr} {S : List Val}
    (h : refuteRefineOn M A f S = true) : ¬ Refines M A f := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.1 h
  exact refuteRefine_sound hl

/-- `¬ ◇□P` for the kernel. `fuel` bounds the search's depth. -/
def refuteStabK (M : Model) (P : Expr) (fuel : Nat := 1000) : Bool :=
  refuteStabOn M P (statesK M fuel)

/-- `¬ ◇□P` for the compiler. -/
def refuteStabN (M : Model) (P : Expr) : Bool := refuteStabOn M P (statesN M)

/-- `¬ (P ~> Q)` for the kernel. -/
def refuteLeadsK (M : Model) (P Q : Expr) (fuel : Nat := 1000) : Bool :=
  refuteLeadsOn M P Q (statesK M fuel)

/-- `¬ (P ~> Q)` for the compiler. -/
def refuteLeadsN (M : Model) (P Q : Expr) : Bool := refuteLeadsOn M P Q (statesN M)

/-- A violated refinement for the kernel. -/
def refuteRefineK (M A : Model) (f : Expr) (fuel : Nat := 1000) : Bool :=
  refuteRefineOn M A f (statesK M fuel)

/-- A violated refinement for the compiler. -/
def refuteRefineN (M A : Model) (f : Expr) : Bool := refuteRefineOn M A f (statesN M)

theorem refuteStabK_sound {M : Model} {P : Expr} {fuel : Nat}
    (h : refuteStabK M P fuel = true) : ¬ Stab M P := refuteStabOn_sound h

theorem refuteStabN_sound {M : Model} {P : Expr} (h : refuteStabN M P = true) : ¬ Stab M P :=
  refuteStabOn_sound h

theorem refuteLeadsK_sound {M : Model} {P Q : Expr} {fuel : Nat}
    (h : refuteLeadsK M P Q fuel = true) : ¬ LeadsTo M P Q := refuteLeadsOn_sound h

theorem refuteLeadsN_sound {M : Model} {P Q : Expr} (h : refuteLeadsN M P Q = true) :
    ¬ LeadsTo M P Q := refuteLeadsOn_sound h

theorem refuteRefineK_sound {M A : Model} {f : Expr} {fuel : Nat}
    (h : refuteRefineK M A f fuel = true) : ¬ Refines M A f := refuteRefineOn_sound h

theorem refuteRefineN_sound {M A : Model} {f : Expr} (h : refuteRefineN M A f = true) :
    ¬ Refines M A f := refuteRefineOn_sound h

end Pipeline

#print axioms Pipeline.refuteStabK_sound
#print axioms Pipeline.refuteLeadsK_sound
#print axioms Pipeline.refuteRefineK_sound
