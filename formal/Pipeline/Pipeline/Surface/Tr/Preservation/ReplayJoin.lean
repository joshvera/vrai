import Pipeline.Surface.Tr.Preservation.GuardedHistory

/-! # Experimental F0019 / #249, join two histories at an exact shared edit -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open TypedTLA Reuse FiniteEdits GuardedRegroup

namespace ReplayJoin

/-- A successful prefix fixes the state at which to resume. Use the
last insertion's two widths, and keep every earlier state, even repeats.
Failure in the resumed part propagates to the combined replay. -/
theorem split {path : List Nat} {k i j l : Nat} {state mid bridge : Site}
    {front prior : List Site}
    (hit : replay path k i j l state (front ++ [mid]) = some (prior ++ [bridge]))
    (back : List Site) :
    replay path k i j l state (front ++ mid :: back) =
      (replay path k k mid.1.length mid.2.length bridge back).map (prior ++ ·) := by
  induction front generalizing i j l state prior with
  | nil =>
    simp only [List.nil_append,replay] at hit ⊢
    cases hs : edit sourceFrame i j state.1 path mid.1 with
    | none => simp [hs] at hit
    | some xs =>
      cases ht : edit targetFrame i l state.2 path mid.2 with
      | none => simp [hs,ht] at hit
      | some ys =>
        simp only [hs,ht,Option.bind,Option.map_some,Option.some.injEq] at hit
        cases prior with
        | nil => simp at hit
        | cons a rest =>
          have len := congrArg List.length hit
          simp at len
          subst rest
          simp only [List.cons_append,List.nil_append,List.cons.injEq] at hit
          obtain ⟨rfl,rfl,_⟩ := hit
          rfl
  | cons z zs ih =>
    rw [List.cons_append,replay] at hit ⊢
    cases hs : edit sourceFrame i j state.1 path z.1 with
    | none => simp [hs] at hit
    | some xs =>
      cases ht : edit targetFrame i l state.2 path z.2 with
      | none => simp [hs,ht] at hit
      | some ys =>
        simp only [hs,ht,Option.bind] at hit
        cases prior with
        | nil =>
          obtain ⟨tail,hr,eq⟩ := Option.map_eq_some_iff.mp hit
          simp at eq
          have impossible := eq.2
          rw [impossible] at hr
          generalize zs ++ [mid] = more at hr
          cases more with
          | nil => simp [replay] at hr
          | cons m ms =>
            rw [replay] at hr
            cases raw : edit sourceFrame k z.1.length xs path m.1 <;>
              cases typed : edit targetFrame k z.2.length ys path m.2 <;>
              simp [raw,typed,Option.bind,Option.map_eq_some_iff] at hr
        | cons a rest =>
          obtain ⟨tail,hr,eq⟩ := Option.map_eq_some_iff.mp hit
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          simp only [Option.bind,ih hr,Option.map_map,List.cons_append,Function.comp_def]

/-- Only the exact last site of the left history starts the right one. -/
theorem join_stable {α : Type} {see : Site → α} {start mid : Site} {front back : List Site}
    (a : FiniteEdits.Stable see start (front ++ [mid]))
    (b : FiniteEdits.Stable see mid back) :
    FiniteEdits.Stable see start (front ++ mid :: back) := by
  induction front generalizing start with
  | nil => exact ⟨a.1,b⟩
  | cons _ _ ih => exact ⟨a.1,ih a.2⟩

variable {w : Nat → Nat} {ps : TypeWrites} {f : Labels} {src : Source}
  {es : List SExpr} {path : List Nat} {pick : Nat → Nat → List SExpr}

/-- Each half has its own forest and bound. The shared stage fixes
the replacement on both sides. Reopen that insertion in its original
frames, with the original residual depth, and count the bridge once. -/
theorem split_step {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (sel : GuardPath es path pick) :
    ∃ t as out, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 es as path pick out ∧
      ∀ i j, ∃ depth k xs ys putS putT,
        locate sourceFrame i j es path = some (xs,putS) ∧
        locate targetFrame i j as path = some (ys,putT) ∧
        depth + path.length * 2 = 15 ∧ k ≤ i ∧ (xs ≠ [] → k = i) ∧
        ∀ (left right : Site) (d : Nat) (us : List Stage) (mid : Stage) (vs : List Stage),
          let first := (d,(xs,ys)) :: (us ++ [mid])
          let second := mid :: vs
          (∀ z ∈ first, Grouped z.1 left z.2) → maxDepth first ≤ depth →
          (∀ z ∈ second, Grouped z.1 right z.2) → maxDepth second ≤ depth →
          let front := us.map Prod.snd
          let back := vs.map Prod.snd
          let put := rebuild putS putT
          let prior := (es,as) :: front.map put
          let bridge := put mid.2
          let rest := back.map put
          let edits := front ++ mid.2 :: back
          replay path k i j j (es,as) (front ++ [mid.2]) = some (prior ++ [bridge]) ∧
          replay path k k mid.2.1.length mid.2.2.length bridge back = some (bridge :: rest) ∧
          replay path k i j j (es,as) edits = some (prior ++ bridge :: rest) ∧
          ∀ n, let see := observe src.layout t.model.M.cfg depth n
            FiniteEdits.Stable see (xs,ys) edits ∧
            (∀ z ∈ edits, see z = see (xs,ys) ∧ Same "n" (see z).1 (see z).2) ∧
            ∀ state ∈ prior ++ bridge :: rest, Preserved src t n state := by
  obtain ⟨t,as,out,corr,next,h,cuts⟩ := finite_step shape v sel
  refine ⟨t,as,out,corr,next,h,fun i j => ?_⟩
  obtain ⟨D,k,xs,ys,p,q,l,r,fuel,le,start,many⟩ := cuts i j
  refine ⟨D,k,xs,ys,p,q,l,r,fuel,le,start,fun left right d us mid vs a fit b room => ?_⟩
  let front := us.map Prod.snd
  let back := vs.map Prod.snd
  let put := rebuild p q
  let prior := (es,as) :: front.map put
  let bridge := put mid.2
  have early : replay path k i j j (es,as) (front ++ [mid.2]) = some (prior ++ [bridge]) := by
    simpa only [prior,bridge,put,List.map_append,List.map_cons,List.map_nil,List.cons_append]
      using (many (front ++ [mid.2])).1
  obtain ⟨whole,each⟩ := many (front ++ mid.2 :: back)
  rw [List.map_append,List.map_cons] at whole each
  have resumed := (split early back).symm.trans whole
  obtain ⟨suffix,got,eq⟩ := Option.map_eq_some_iff.mp resumed
  have tail : suffix = bridge :: back.map put := List.append_cancel_left (as := prior) eq
  subst suffix
  refine ⟨early,got,whole,fun n => ?_⟩
  have lhs := at_budget a fit
  simp only [List.map_cons,List.map_append,List.map_nil] at lhs
  have ok := join_stable (stable lhs src.layout t.model.M.cfg n)
    (stable (at_budget b room) src.layout t.model.M.cfg n)
  exact ⟨ok,(each n).2 ok⟩

end ReplayJoin

namespace SliceExample
open ReplayJoin
open SpockIR (i64min)

def firstEdit (ys : List TypedTLA.Action) : Site := ([choice mixedArms],ys)
def sharedEdit (ys : List TypedTLA.Action) : Site := (mixedArms,[.any ys])
def lastEdit (ys : List TypedTLA.Action) : Site := ([choice mixedArms],[.any [.any ys]])

/-- The two certificates even use different typed forests. At the
join, restart with widths (4,1) after (1,4). Keep the earlier edit. -/
theorem mixed_split :
    ∃ src t as, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧
      let ys := (as.drop 2).take 4
      let a := firstEdit ys
      let m := sharedEdit ys
      let b := lastEdit ys
      let put := rebuild (splice steps 2 4) (splice as 2 4)
      let start := (steps,as)
      let states := [start,put a,put m,put b]
      (a.1.length,a.2.length) = (1,4) ∧ (m.1.length,m.2.length) = (4,1) ∧
      replay [] 2 2 4 4 start [a,m] = some [start,put a,put m] ∧
      replay [] 2 2 4 1 (put m) [b] = some [put m,put b] ∧
      replay [] 2 2 4 4 start [a,m,b] = some states ∧
      (∀ n, ∀ state ∈ states, Preserved src t n state) ∧
      ∀ z ∈ [a,m,b], observe src.layout t.model.M.cfg 15 i64min z =
        (([7,2,7].map (row "n"),true),([.int 7,.int 2,.int 7],true)) := by
  obtain ⟨src,t,as,v,ok,next,arms,_,_,seen,_⟩ := control
  have shape := CheckedBranches.leaf (w := fun _ => 1) (.shift 115 (-1))
    (.guard 135 173 (.direct 0) (.leaf (.shift 151 (-1)) .nil)
      (.leaf (.lit 174 7) (.leaf (.lit 184 2) (.leaf (.lit 194 7) (.leaf (.shift 204 (-1)) .nil)))))
  obtain ⟨u,bs,_,corr,ret,_,allCuts⟩ := split_step (es := steps) shape v .here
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
  obtain ⟨early,resumed,whole,each⟩ := many (mixedArms,ys) (sharedEdit ys) 4
    [(5,firstEdit ys)] (4,sharedEdit ys) [(5,lastEdit ys)] a (by change 5 ≤ 15; decide)
    b (by change 5 ≤ 15; decide)
  refine ⟨src,t,as,v,ok,next,Prod.ext rfl width,rfl,early,resumed,whole,
    fun n => (each n).2.2,fun z hz => ?_⟩
  exact ((each i64min).2.1 z hz).1.trans (Prod.ext seen.1 seen.2)

def padding : Site := ([choice []],[.any [],.any []])
def erase : Site := ([],[])
def typedOnly : Site := ([],[.any []])

/-- Erasure restores the initial state, but does not erase the prefix
of the trace. Stale widths (1,2) instead of (0,0) delete real siblings.
At zero this drops the first -1 while the other -1 survives. -/
theorem empty_split :
    ∃ src t as, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧
      let start : Site := (steps,as)
      let pad : Site := (choice [] :: steps,.any [] :: .any [] :: as)
      let last : Site := (steps,.any [] :: as)
      let stale : Site := (steps.drop 1,.any [] :: as.drop 2)
      replay [] 0 0 0 0 start [padding,erase] = some [start,pad,start] ∧
      replay [] 0 0 0 0 start [typedOnly] = some [start,last] ∧
      replay [] 0 0 0 0 start [padding,erase,typedOnly] = some [start,pad,start,last] ∧
      (∀ n, ∀ state ∈ [start,pad,start,last], Preserved src t n state) ∧
      replay [] 0 0 1 2 start [typedOnly] = some [start,stale] ∧
      replay [] 0 0 1 2 start [typedOnly] ≠ some [start,last] ∧
      stale.2.length = 5 ∧ last.2.length = 7 ∧
      segment src.layout 0 last.1 = ([-1,7,2,7,-1].map (row "n"),false) ∧
      segment src.layout 0 stale.1 = ([7,2,7,-1].map (row "n"),false) := by
  obtain ⟨src,t,as,v,ok,next,aligned,_⟩ := control
  have shape := CheckedBranches.leaf (w := fun _ => 1) (.shift 115 (-1))
    (.guard 135 173 (.direct 0) (.leaf (.shift 151 (-1)) .nil)
      (.leaf (.lit 174 7) (.leaf (.lit 184 2) (.leaf (.lit 194 7) (.leaf (.shift 204 (-1)) .nil)))))
  obtain ⟨u,bs,_,corr,ret,_,allCuts⟩ := split_step (es := steps) shape v .here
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
  obtain ⟨early,resumed,whole,each⟩ := many erase erase 0 [(1,padding)] (0,erase)
    [(0,typedOnly)] left (by decide) right (by decide)
  have len : as.length = 6 := aligned.cuts.1
  have values : (bounded request "demo").map (fun s =>
      [segment s.layout 0 steps,segment s.layout 0 (steps.drop 1)]) =
      some [([-1,7,2,7,-1].map (row "n"),false),([7,2,7,-1].map (row "n"),false)] := by
    decide +kernel
  rw [bounded_iff.mpr v,Option.map_some] at values
  simp only [Option.some.injEq,List.cons.injEq] at values
  refine ⟨src,t,as,v,ok,next,early,resumed,whole,fun n => (each n).2.2,rfl,?_,?_,?_,
    values.1,values.2.1⟩
  · intro h
    have sizes := congrArg (Option.map (List.map fun z : Site => z.1.length)) h
    exact (by decide : (some [6,5] : Option (List Nat)) ≠ some [6,6]) sizes
  · simp [len]
  · simp [len]

end SliceExample
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
