import Pipeline.Surface.Tr.Preservation.ReplayJoin

/-! # Experimental F0019 / #249, finite chains of independently certified replay segments -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open TypedTLA Reuse FiniteEdits GuardedRegroup ReplayJoin

namespace ReplaySegments

/-- Each nonempty segment contributes only its new edits. Its endpoint
is the next certificate's exact start, without another insertion.
An empty replacement is an edit. Only nil contributes no edits. -/
inductive Chain (D : Nat) : Stage → List Site → Prop where
  | nil {start} : Chain D start []
  | cons {start last zs} (flat : Site) (us : List Stage)
      (groups : ∀ u ∈ start :: (us ++ [last]), Grouped u.1 flat u.2)
      (room : maxDepth (start :: (us ++ [last])) ≤ D)
      (tail : Chain D last zs) :
      Chain D start (us.map Prod.snd ++ last.2 :: zs)

/-- The induction keeps the entire intermediate edit list. Each step
extends a stable prefix ending at the next certified start. -/
theorem Chain.extend {D start zs} (c : Chain D start zs) (s : Schema) (cfg : Cfg) (n : Int)
    {base : Site} {front : List Site}
    (prior : FiniteEdits.Stable (observe s cfg D n) base (front ++ [start.2])) :
    FiniteEdits.Stable (observe s cfg D n) base (front ++ start.2 :: zs) := by
  induction c generalizing front with
  | nil => exact prior
  | @cons start last zs flat us groups room tail ih =>
    have cert := at_budget groups room
    simp only [List.map_cons,List.map_append,List.map_nil] at cert
    have more := join_stable prior (stable cert s cfg n)
    have next := ih (front := front ++ start.2 :: us.map Prod.snd)
      (by simpa only [List.append_assoc,List.cons_append] using more)
    simpa only [List.append_assoc,List.cons_append] using next

/-- Use the original two-segment result on the first split, then
extend its prefix across the remaining independent certificates. -/
theorem Chain.compose {D d base zs} (c : Chain D (d,base) zs) (s : Schema) (cfg : Cfg) (n : Int)
    (pair : ∀ (left right : Site) (us : List Stage) (mid : Stage) (vs : List Stage),
      (∀ u ∈ (d,base) :: (us ++ [mid]), Grouped u.1 left u.2) →
      maxDepth ((d,base) :: (us ++ [mid])) ≤ D →
      (∀ u ∈ mid :: vs, Grouped u.1 right u.2) → maxDepth (mid :: vs) ≤ D →
      FiniteEdits.Stable (observe s cfg D n) base (us.map Prod.snd ++ mid.2 :: vs.map Prod.snd)) :
    FiniteEdits.Stable (observe s cfg D n) base zs := by
  cases c with
  | nil => exact True.intro
  | @cons _ mid _ left us a fit tail =>
    cases tail with
    | nil =>
      have cert := at_budget a fit
      simp only [List.map_cons,List.map_append,List.map_nil] at cert
      exact stable cert s cfg n
    | @cons _ last _ right vs b room rest =>
      have first := pair left right us mid (vs ++ [last]) a fit b room
      have next := rest.extend s cfg n (base := base)
        (front := us.map Prod.snd ++ mid.2 :: vs.map Prod.snd)
        (by simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
          List.cons_append] using first)
      simpa only [List.append_assoc,List.cons_append] using next

/-- Any cut may resume through any following block. The prefix,
block and complete trace each contain the shared occurrence once.
The remaining suffix is not needed to replay the block. -/
def Restarts (path : List Nat) (k i j l : Nat) (state : Site) (put : Site → Site)
    (zs : List Site) : Prop :=
  ∀ front mid block rest, zs = front ++ mid :: (block ++ rest) →
    let prior := state :: front.map put
    let bridge := put mid
    replay path k i j l state (front ++ [mid]) = some (prior ++ [bridge]) ∧
    replay path k k mid.1.length mid.2.length bridge block = some (bridge :: block.map put) ∧
    replay path k i j l state zs = some (prior ++ bridge :: (block.map put ++ rest.map put))

theorem restarts {path k i j l state put}
    (run : ∀ zs, replay path k i j l state zs = some (state :: zs.map put))
    (zs : List Site) : Restarts path k i j l state put zs := by
  intro front mid block rest eq
  subst zs
  let prior := state :: front.map put
  have early : replay path k i j l state (front ++ [mid]) = some (prior ++ [put mid]) := by
    simpa only [prior,List.map_append,List.map_cons,List.map_nil,List.cons_append]
      using run (front ++ [mid])
  have partialRun := run (front ++ mid :: block)
  rw [List.map_append,List.map_cons] at partialRun
  have resumed := (ReplayJoin.split early block).symm.trans partialRun
  obtain ⟨tail,got,joined⟩ := Option.map_eq_some_iff.mp resumed
  have endEq : tail = put mid :: block.map put := List.append_cancel_left (as := prior) joined
  subst tail
  refine ⟨early,got,?_⟩
  simpa only [List.map_append,List.map_cons,List.cons_append] using
    run (front ++ mid :: (block ++ rest))


/-- Store each nonempty block as its preceding edits and final edit.
The next block starts from the last state returned by replay. -/
abbrev Block := List Site × Site

def edits : List Block → List Site
  | [] => []
  | (front,mid) :: more => front ++ mid :: edits more

def segmented (path : List Nat) (k : Nat) :
    Nat → Nat → Nat → Site → List Block → Option (List Site)
  | _,_,_,state,[] => some [state]
  | i,j,l,state,(front,mid) :: more => do
    let trace ← replay path k i j l state (front ++ [mid])
    let bridge ← trace.getLast?
    let tail ← segmented path k k mid.1.length mid.2.length bridge more
    return trace.dropLast ++ tail

/-- Each recursive call uses its own two current widths. Remove only the
final occurrence from the preceding trace, even if the same state occurs
earlier. This works for every partition of the same ordered edits. -/
theorem segmented_eq {path k i j l state put}
    (run : ∀ zs, replay path k i j l state zs = some (state :: zs.map put))
    (blocks : List Block) :
    segmented path k i j l state blocks = some (state :: (edits blocks).map put) := by
  induction blocks generalizing i j l state with
  | nil => rfl
  | cons block more ih =>
    obtain ⟨front,mid⟩ := block
    let prior := state :: front.map put
    have early : replay path k i j l state (front ++ [mid]) = some (prior ++ [put mid]) :=
      (restarts run _ front mid [] [] rfl).1
    have next : ∀ tail, replay path k k mid.1.length mid.2.length (put mid) tail =
        some (put mid :: tail.map put) := by
      intro tail
      exact (restarts run _ front mid tail [] rfl).2.1
    rw [segmented,early]
    have peel (xs : List Site) :
        (xs ++ [put mid]).getLast? = some (put mid) ∧ (xs ++ [put mid]).dropLast = xs := by
      induction xs with
      | nil => exact ⟨rfl,rfl⟩
      | cons x xs tail =>
        cases xs with
        | nil => exact ⟨rfl,rfl⟩
        | cons y ys => exact ⟨tail.1,congrArg (x :: ·) tail.2⟩
    simp [(peel prior).1,(peel prior).2,ih next,edits]
    rfl

variable {w : Nat → Nat} {ps : TypeWrites} {f : Labels} {src : Source}
  {es : List SExpr} {path : List Nat} {pick : Nat → Nat → List SExpr}

/-- All certificates use the residual budget of the original path.
Only the shared stages must coincide. The forests may differ per segment. -/
theorem repeated_step {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (sel : GuardPath es path pick) :
    ∃ t as out, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 es as path pick out ∧
      ∀ i j, ∃ depth k xs ys putS putT,
        locate sourceFrame i j es path = some (xs,putS) ∧
        locate targetFrame i j as path = some (ys,putT) ∧
        depth + path.length * 2 = 15 ∧ k ≤ i ∧ (xs ≠ [] → k = i) ∧
        ∀ d zs, Chain depth (d,(xs,ys)) zs →
          let put := rebuild putS putT
          let states := (es,as) :: zs.map put
          replay path k i j j (es,as) zs = some states ∧
          Restarts path k i j j (es,as) put zs ∧
          (∀ blocks, edits blocks = zs → segmented path k i j j (es,as) blocks = some states) ∧
          ∀ n, let see := observe src.layout t.model.M.cfg depth n
            FiniteEdits.Stable see (xs,ys) zs ∧
            (∀ z ∈ zs, see z = see (xs,ys) ∧ Same "n" (see z).1 (see z).2) ∧
            ∀ state ∈ states, Preserved src t n state := by
  obtain ⟨t,as,out,corr,next,h,cuts⟩ := finite_step shape v sel
  obtain ⟨u,bs,_,other,ret,_,two⟩ := split_step shape v sel
  obtain ⟨_,_,_,_,_,_,_,got,_⟩ := other
  have accepted := corr
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := accepted
  have unique := Except.ok.inj (got.symm.trans ok)
  subst u
  have arms := TypedTLA.Action.any.inj (ret.symm.trans next)
  subst bs
  refine ⟨t,as,out,corr,next,h,fun i j => ?_⟩
  obtain ⟨D,k,xs,ys,p,q,l,r,fuel,le,start,many⟩ := cuts i j
  obtain ⟨E,_,xs',ys',p',q',l',r',fuel',_,_,pair⟩ := two i j
  obtain ⟨ex,ep⟩ := Prod.mk.inj (Option.some.inj (l'.symm.trans l))
  obtain ⟨ey,eq⟩ := Prod.mk.inj (Option.some.inj (r'.symm.trans r))
  have dep : E = D := Nat.add_right_cancel (fuel'.trans fuel.symm)
  subst E xs' ys' p' q'
  refine ⟨D,k,xs,ys,p,q,l,r,fuel,le,start,fun d zs c => ?_⟩
  refine ⟨(many zs).1,restarts (fun edits => (many edits).1) zs,?_,fun n => ?_⟩
  · intro blocks eq
    rw [segmented_eq (fun edits => (many edits).1) blocks,eq]
  have stableAll := c.compose src.layout t.model.M.cfg n (fun left right us mid vs a fit b room =>
    ((pair left right d us mid vs a fit b room).2.2.2 n).1)
  exact ⟨stableAll,(many zs).2 n |>.2 stableAll⟩

end ReplaySegments

namespace SliceExample
open ReplaySegments
open SpockIR (i64min)

/-- Three independently bounded segments. The first contains two
edits. The final segment deliberately returns to the first boundary. -/
theorem repeated_mixed :
    ∃ src t as, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧
      let ys := (as.drop 2).take 4
      let a := firstEdit ys
      let m := sharedEdit ys
      let b := lastEdit ys
      let put := rebuild (splice steps 2 4) (splice as 2 4)
      let start := (steps,as)
      let states := [start,put a,put m,put b,put m]
      (a.1.length,a.2.length) = (1,4) ∧ (m.1.length,m.2.length) = (4,1) ∧
      replay [] 2 2 4 4 start [a,m] = some [start,put a,put m] ∧
      replay [] 2 2 4 1 (put m) [b] = some [put m,put b] ∧
      replay [] 2 2 1 1 (put b) [m] = some [put b,put m] ∧
      replay [] 2 2 4 4 start [a,m,b,m] = some states ∧
      segmented [] 2 2 4 4 start [([a],m),([],b),([],m)] = some states ∧
      (∀ n, ∀ state ∈ states, Preserved src t n state) ∧
      ∀ z ∈ [a,m,b,m], observe src.layout t.model.M.cfg 15 i64min z =
        (([7,2,7].map (row "n"),true),([.int 7,.int 2,.int 7],true)) := by
  obtain ⟨src,t,as,v,ok,next,arms,_,_,seen,_⟩ := control
  have shape := CheckedBranches.leaf (w := fun _ => 1) (.shift 115 (-1))
    (.guard 135 173 (.direct 0) (.leaf (.shift 151 (-1)) .nil)
      (.leaf (.lit 174 7) (.leaf (.lit 184 2) (.leaf (.lit 194 7) (.leaf (.shift 204 (-1)) .nil)))))
  obtain ⟨u,bs,_,corr,ret,_,allCuts⟩ := repeated_step (es := steps) shape v .here
  obtain ⟨_,_,_,_,_,_,_,got,_⟩ := corr
  have unique := Except.ok.inj (got.symm.trans ok)
  subst u
  have arms := TypedTLA.Action.any.inj (ret.symm.trans next)
  subst bs
  obtain ⟨d,k,xs,ys,p,q,l,r,fuel,_,atStart,many⟩ := allCuts 2 4
  have found : locate sourceFrame 2 4 steps [] = some (mixedArms,splice steps 2 4) := rfl
  have target : locate targetFrame 2 4 as [] = some ((as.drop 2).take 4,splice as 2 4) := rfl
  obtain ⟨ex,ep⟩ := Prod.mk.inj (Option.some.inj (l.symm.trans found))
  obtain ⟨ey,eq⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans target))
  subst xs p ys q
  have pos := atStart (by simp [mixedArms])
  have depth : d = 15 := fuel
  subst k d
  let ys := (as.drop 2).take 4
  have len : as.length = 6 := arms.cuts.1
  have width : ys.length = 4 := by simp [ys,len]
  have raw : GuardedRegroup.Forest 4 mixedArms mixedArms :=
    .leaf (Regroup.literal 174 7 (by decide)) (.leaf (Regroup.literal 184 2 (by decide))
      (.leaf (Regroup.literal 194 7 (by decide)) (.leaf (Regroup.shift 204 1 (-1) (by decide)) .nil)))
  have a : ∀ z ∈ ([(4,(mixedArms,ys)),(5,firstEdit ys),(4,sharedEdit ys)] : List Stage),
      Grouped z.1 (mixedArms,ys) z.2 := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨raw,GuardedRegroup.Target.refl _⟩
    · exact ⟨raw.wrap,GuardedRegroup.Target.refl _⟩
    · exact ⟨raw,(GuardedRegroup.Target.refl _).wrap⟩
  have b : ∀ z ∈ ([(4,sharedEdit ys),(5,lastEdit ys)] : List Stage),
      Grouped z.1 (sharedEdit ys) z.2 := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨raw,GuardedRegroup.Target.refl _⟩
    · exact ⟨raw.wrap,(GuardedRegroup.Target.refl _).wrap⟩
  have rev : ∀ z ∈ ([(5,lastEdit ys),(4,sharedEdit ys)] : List Stage),
      Grouped z.1 (sharedEdit ys) z.2 := by
    intro z hz
    apply b z
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    exact hz.symm
  have tail := Chain.cons (D := 15) (start := (5,lastEdit ys)) (last := (4,sharedEdit ys))
    (sharedEdit ys) [] rev (by change 5 ≤ 15; decide) .nil
  have middle := Chain.cons (start := (4,sharedEdit ys)) (last := (5,lastEdit ys))
    (sharedEdit ys) [] b (by change 5 ≤ 15; decide) tail
  have cert := Chain.cons (start := (4,(mixedArms,ys))) (last := (4,sharedEdit ys))
    (mixedArms,ys) [(5,firstEdit ys)] a (by change 5 ≤ 15; decide) middle
  obtain ⟨whole,cuts,parts,each⟩ := many 4 _ cert
  have first := cuts [firstEdit ys] (sharedEdit ys) [lastEdit ys] [sharedEdit ys] rfl
  have second := cuts [firstEdit ys,sharedEdit ys] (lastEdit ys) [sharedEdit ys] [] rfl
  refine ⟨src,t,as,v,ok,next,Prod.ext rfl width,rfl,first.1,first.2.1,second.2.1,whole,
    parts [([firstEdit ys],sharedEdit ys),([],lastEdit ys),([],sharedEdit ys)] rfl,
    fun n => (each n).2.2,fun z hz => ?_⟩
  exact ((each i64min).2.1 z hz).1.trans (Prod.ext seen.1 seen.2)

/-- Erasing the intermediate insertion sets both widths to zero. The three occurrences of the initial state all survive.
Reusing the padding widths would delete a row and two typed siblings. -/
theorem repeated_empty :
    ∃ src t as, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧
      let start : Site := (steps,as)
      let pad : Site := (choice [] :: steps,.any [] :: .any [] :: as)
      let last : Site := (steps,.any [] :: as)
      let stale : Site := (steps.drop 1,.any [] :: as.drop 2)
      replay [] 0 0 0 0 start [padding,erase] = some [start,pad,start] ∧
      replay [] 0 0 0 0 start [typedOnly] = some [start,last] ∧
      replay [] 0 0 0 1 last [erase] = some [last,start] ∧
      replay [] 0 0 0 0 start [padding,erase,typedOnly,erase] = some [start,pad,start,last,start] ∧
      segmented [] 0 0 0 0 start [([padding],erase),([],typedOnly),([],erase)] =
        some [start,pad,start,last,start] ∧
      (∀ n, ∀ state ∈ [start,pad,start,last,start], Preserved src t n state) ∧
      replay [] 0 0 1 2 start [typedOnly] = some [start,stale] ∧
      replay [] 0 0 1 2 start [typedOnly] ≠ some [start,last] ∧
      stale.2.length = 5 ∧ last.2.length = 7 ∧
      segment src.layout 0 last.1 = ([-1,7,2,7,-1].map (row "n"),false) ∧
      segment src.layout 0 stale.1 = ([7,2,7,-1].map (row "n"),false) := by
  obtain ⟨src,t,as,v,ok,next,_,_,_,_,stale,wrong,small,big,good,bad⟩ := empty_split
  have shape := CheckedBranches.leaf (w := fun _ => 1) (.shift 115 (-1))
    (.guard 135 173 (.direct 0) (.leaf (.shift 151 (-1)) .nil)
      (.leaf (.lit 174 7) (.leaf (.lit 184 2) (.leaf (.lit 194 7) (.leaf (.shift 204 (-1)) .nil)))))
  obtain ⟨u,bs,_,corr,ret,_,allCuts⟩ := repeated_step (es := steps) shape v .here
  obtain ⟨_,_,_,_,_,_,_,got,_⟩ := corr
  have unique := Except.ok.inj (got.symm.trans ok)
  subst u
  have arms := TypedTLA.Action.any.inj (ret.symm.trans next)
  subst bs
  obtain ⟨d,k,xs,ys,p,q,l,r,fuel,le,_,many⟩ := allCuts 0 0
  have found : locate sourceFrame 0 0 steps [] = some ([],splice steps 0 0) := rfl
  have target : locate targetFrame 0 0 as [] = some ([],splice as 0 0) := rfl
  obtain ⟨ex,ep⟩ := Prod.mk.inj (Option.some.inj (l.symm.trans found))
  obtain ⟨ey,eq⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans target))
  subst xs p ys q
  have pos : k = 0 := by omega
  have depth : d = 15 := fuel
  subst k d
  have blank : Grouped 0 erase erase := ⟨.nil,.nil⟩
  have left : ∀ z ∈ ([(0,erase),(1,padding),(0,erase)] : List Stage),
      Grouped z.1 erase z.2 := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact blank
    · exact ⟨blank.1.wrap,GuardedRegroup.Target.group (xs := []) .nil blank.2.wrap⟩
    · exact blank
  have right : ∀ z ∈ ([(0,erase),(0,typedOnly)] : List Stage), Grouped z.1 erase z.2 := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact blank
    · exact ⟨.nil,blank.2.wrap⟩
  have reverse : ∀ z ∈ ([(0,typedOnly),(0,erase)] : List Stage), Grouped z.1 erase z.2 := by
    intro z hz
    apply right z
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    exact hz.symm
  have tail := Chain.cons (D := 15) (start := (0,typedOnly)) (last := (0,erase))
    erase [] reverse (by decide) .nil
  have middle := Chain.cons (start := (0,erase)) (last := (0,typedOnly))
    erase [] right (by decide) tail
  have cert := Chain.cons (start := (0,erase)) (last := (0,erase))
    erase [(1,padding)] left (by decide) middle
  obtain ⟨whole,cuts,parts,each⟩ := many 0 _ cert
  have first := cuts [padding] erase [typedOnly] [erase] rfl
  have second := cuts [padding,erase] typedOnly [erase] [] rfl
  exact ⟨src,t,as,v,ok,next,first.1,first.2.1,second.2.1,whole,
    parts [([padding],erase),([],typedOnly),([],erase)] rfl,fun n => (each n).2.2,
    stale,wrong,small,big,good,bad⟩

end SliceExample
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
