import Pipeline.Surface.Tr.Preservation.Successive

/-! # Experimental F0019 / #249, finite edit histories at one retained guard path -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open TypedTLA Reuse

namespace FiniteEdits

abbrev Site := List SExpr × List TypedTLA.Action

/-- Include the initial state. Revisit the actual insertion point after the
first edit and consume exactly the last insertion on each side. -/
def replay (path : List Nat) (k : Nat) : Nat → Nat → Nat → Site → List Site → Option (List Site)
  | _, _, _, state, [] => some [state]
  | i, j, l, state, z :: zs =>
    (edit sourceFrame i j state.1 path z.1).bind fun es =>
    (edit targetFrame i l state.2 path z.2).bind fun as =>
    (replay path k k z.1.length z.2.length (es,as) zs).map (state :: ·)

def observe (s : Schema) (cfg : Cfg) (depth : Nat) (n : Int) (z : Site) :=
  (segment s n z.1 depth, evalActionsM cfg (targetEnv n) z.2)

/-- Compare adjacent local results before any enclosing guard or sibling
can hide a changed error. The two component lists need not have equal widths. -/
def Stable {α : Type} (see : Site → α) : Site → List Site → Prop
  | _, [] => True
  | prev, z :: zs => see z = see prev ∧ Stable see z zs

theorem Stable.at_stage {α : Type} {see : Site → α} {prev z : Site} {zs : List Site}
    (h : Stable see prev zs) (mem : z ∈ zs) : see z = see prev := by
  induction zs generalizing prev with
  | nil => cases mem
  | cons y ys ih =>
    obtain ⟨step,rest⟩ := h
    rcases List.mem_cons.mp mem with rfl | tail
    · exact step
    · exact (ih rest tail).trans step

def rebuild (putS : List SExpr → List SExpr)
    (putT : List TypedTLA.Action → List TypedTLA.Action) (z : Site) : Site :=
  (putS z.1,putT z.2)

/-- Each lookup runs on the preceding result. The insertion functions
retain all surrounding guards and siblings throughout the history. -/
theorem replay_eq {path : List Nat} {i j l k : Nat} {state prev : Site}
    {putS : List SExpr → List SExpr} {putT : List TypedTLA.Action → List TypedTLA.Action}
    (left : locate sourceFrame i j state.1 path = some (prev.1,putS))
    (right : locate targetFrame i l state.2 path = some (prev.2,putT))
    (raw : ∀ xs, locate sourceFrame k xs.length (putS xs) path = some (xs,putS))
    (typed : ∀ ys, locate targetFrame k ys.length (putT ys) path = some (ys,putT))
    (zs : List Site) :
    replay path k i j l state zs = some (state :: zs.map (rebuild putS putT)) := by
  induction zs generalizing i j l state prev with
  | nil => rfl
  | cons z zs ih =>
    have rest := ih (i := k) (j := z.1.length) (l := z.2.length)
      (state := rebuild putS putT z) (prev := z) (raw z.1) (typed z.2)
    simp only [replay,edit,left,right,Option.map_some,Option.bind]
    unfold rebuild at rest
    rw [rest]
    rfl

def Preserved (src : Source) (t : TFull) (n : Int) (state : Site) : Prop :=
  let raw := segment src.layout n state.1
  let run := evalActionsM t.model.M.cfg (targetEnv n) state.2
  raw = successors src (row "n" n) ∧
    run = t.model.M.evA (targetEnv n) t.model.M.next ∧ Same "n" raw run

variable {w : Nat → Nat} {ps : TypeWrites} {f : Labels} {src : Source}
  {es : List SExpr} {path : List Nat} {pick : Nat → Nat → List SExpr}

/-- Only the original program needs shape, validity and a retained path.
For any input, exact local results at each transition suffice for every
state, including the initial state when there are no edits. -/
theorem finite_step {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (sel : GuardPath es path pick) :
    ∃ t as out, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 es as path pick out ∧
      ∀ i j, ∃ depth k xs ys putS putT,
        locate sourceFrame i j es path = some (xs,putS) ∧
        locate targetFrame i j as path = some (ys,putT) ∧
        depth + path.length * 2 = 15 ∧ k ≤ i ∧ (xs ≠ [] → k = i) ∧
        ∀ zs : List Site, let states := (es,as) :: zs.map (rebuild putS putT)
          replay path k i j j (es,as) zs = some states ∧
          ∀ n, let see := observe src.layout t.model.M.cfg depth n
            Same "n" (see (xs,ys)).1 (see (xs,ys)).2 ∧
            (Stable see (xs,ys) zs →
              (∀ z ∈ zs, see z = see (xs,ys) ∧ Same "n" (see z).1 (see z).2) ∧
              ∀ state ∈ states, Preserved src t n state) := by
  obtain ⟨t,as,out,corr,next,h,once⟩ := replacement_step shape v sel
  refine ⟨t,as,out,corr,next,h,fun i j => ?_⟩
  obtain ⟨depth,xs,ys,putS,putT,l,r,fuel,applyOnce⟩ := once i j
  obtain ⟨k,xs',ys',putS',putT',l',r',le,atStart,raw,typed⟩ := h.reopen i j
  obtain ⟨ex,ep⟩ := Prod.mk.inj (Option.some.inj (l'.symm.trans l))
  subst xs' putS'
  obtain ⟨ey,eq⟩ := Prod.mk.inj (Option.some.inj (r'.symm.trans r))
  subst ys' putT'
  refine ⟨depth,k,xs,ys,putS,putT,l,r,fuel,le,atStart,fun zs =>
    ⟨replay_eq (state := (es,as)) (prev := (xs,ys)) l r raw typed zs,fun n => ?_⟩⟩
  refine ⟨(applyOnce n).1,fun stable => ⟨?_,?_⟩⟩
  · intro z mem
    have same := stable.at_stage mem
    exact ⟨same,by rw [same]; exact (applyOnce n).1⟩
  · intro state mem
    rcases List.mem_cons.mp mem with initial | edited
    · subst state
      refine ⟨?_,?_,(h.reconstruct n i j).2.2⟩
      · rw [selected_execute (ss := []) (e := choice es) v]
        rfl
      · rw [next]
        rfl
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp edited
      obtain ⟨s,u⟩ := Prod.mk.inj (stable.at_stage hz)
      exact (applyOnce n).2 z.1 z.2 s u

end FiniteEdits

namespace RebuildExample
open FiniteEdits

/-- Three edits below two guards. The widths are 3 → 1 → 2 → 3 on the
source and 3 → 2 → 1 → 3 on the target. -/
def roundTrip (ys : List TypedTLA.Action) : List Site :=
  [([choice leaves],splitActions ys),(pairs,[.any ys]),(leaves,ys)]

theorem finite_round_trip :
    ∃ src t as ys put, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧
      locate targetFrame 0 3 as [1,1] = some (ys,put) ∧ ys.length = 3 ∧
      replay [1,1] 0 0 3 3 (steps,as) [] = some [(steps,as)] ∧
      let states := (steps,as) :: (roundTrip ys).map (rebuild withLeaves put)
      replay [1,1] 0 0 3 3 (steps,as) (roundTrip ys) = some states ∧
      ∀ n, let see := observe src.layout t.model.M.cfg 11 n
        FiniteEdits.Stable see (leaves,ys) (roundTrip ys) ∧
        (∀ z ∈ roundTrip ys, see z =
          (([7,2,7].map (row "n"),false),([.int 7,.int 2,.int 7],false))) ∧
        ∀ state ∈ states, Preserved src t n state := by
  obtain ⟨src,t,as,ys,put,v,ok,next,r,len,_,_,prior⟩ := staggered
  have found : locate sourceFrame 0 3 steps [1,1] = some (leaves,withLeaves) := rfl
  have shape := CheckedBranches.leaf (w := fun _ => 0) (.lit 115 4)
    (.guard 125 216 (.direct 2) (.leaf (.lit 141 5)
      (.guard 151 201 (.direct 1) (.leaf (.lit 167 7) (.leaf (.lit 177 2) (.leaf (.lit 187 7) .nil)))
        (.leaf (.lit 202 6) .nil))) (.leaf (.lit 217 8) .nil))
  have sel : GuardPath steps [1,1] pick :=
    .step (p := 125) (r := 216) (b := .direct 2) (cs := kids) rfl
      (.step (p := 151) (r := 201) (b := .direct 1) (cs := leaves) rfl .here)
  obtain ⟨u,bs,_,corr,ret,_,many⟩ := finite_step (es := steps) shape v sel
  obtain ⟨_,_,_,_,_,_,_,got,_⟩ := corr
  have sameModel := Except.ok.inj (got.symm.trans ok)
  subst u
  have sameArms := TypedTLA.Action.any.inj (ret.symm.trans next)
  subst bs
  obtain ⟨depth,k,xs,us,p,q,l,tloc,fuel,le,_,both⟩ := many 0 3
  obtain ⟨ex,ep⟩ := Prod.mk.inj (Option.some.inj (l.symm.trans found))
  obtain ⟨eu,eq⟩ := Prod.mk.inj (Option.some.inj (tloc.symm.trans r))
  subst xs p us q
  change depth + 4 = 15 at fuel
  have dep : depth = 11 := by omega
  have start : k = 0 := by omega
  subst depth k
  obtain ⟨trace,each⟩ := both (roundTrip ys)
  refine ⟨src,t,as,ys,put,v,ok,next,r,len,(both []).1,trace,fun n => ?_⟩
  obtain ⟨initial,keep⟩ := each n
  obtain ⟨first,second⟩ := prior n
  let see := observe src.layout t.model.M.cfg 11 n
  let goal : Raw × (List Val × Bool) :=
    (([7,2,7].map (row "n"),false),([.int 7,.int 2,.int 7],false))
  have a : see ([choice leaves],splitActions ys) = goal := Prod.ext first.1 first.2.1
  have b : see (pairs,[.any ys]) = goal := Prod.ext second.1 second.2.1
  have typed : evalActionsM t.model.M.cfg (targetEnv n) ys =
      ([7,2,7].map Val.int,false) := by
    have eq := second.2.1
    open Pipeline.SymEval in
      simp only [evalActionsM_cons,evalActionsM_nil,evalActionM_any,List.append_nil,
        Bool.or_false] at eq
    exact eq
  have c : see (leaves,ys) = goal := by
    obtain ⟨ns,rows,vals,flag⟩ := initial
    change (evalActionsM t.model.M.cfg (targetEnv n) ys).1 = ns.map Val.int at vals
    change (segment src.layout n leaves 11).2 =
      (evalActionsM t.model.M.cfg (targetEnv n) ys).2 at flag
    rw [typed] at vals flag
    have eq : [7,2,7] = ns :=
      (List.map_inj_right (f := Val.int) (by intro x y h; exact Val.int.inj h)).mp vals
    subst ns
    exact Prod.ext (Prod.ext rows flag) typed
  have stable : FiniteEdits.Stable see (leaves,ys) (roundTrip ys) :=
    ⟨a.trans c.symm,b.trans a.symm,c.trans b.symm,True.intro⟩
  obtain ⟨localResults,preserved⟩ := keep stable
  exact ⟨stable,fun z hz => (localResults z hz).1.trans c,preserved⟩

end RebuildExample

namespace FiniteEdits

/-- On the third edit, using the initial width leaves extra arms on both
sides. Using the other side's width even consumes a typed sibling. -/
theorem stale_widths :
    let x := result 167 7
    let a := TypedTLA.Action.any []
    let start : Site := ([x,x,x],[a,a,a])
    let first : Site := ([x,x],[a,a,a])
    let second : Site := ([x,x,x],[a,a])
    let s₁ : Site := ([x,x,x,x],[a,a,a,a,a])
    let s₂ : Site := ([x,x,x,x,x],[a,a,a,a])
    let erase : Site := ([],[])
    let last : Site := ([x,x],[a,a])
    replay [] 1 1 1 1 start [first,second,erase] = some [start,s₁,s₂,last] ∧
    replay [] 1 1 3 2 s₂ [erase] = some [s₂,last] ∧
    replay [] 1 1 1 1 s₂ [erase] = some [s₂,([x,x,x,x],[a,a,a])] ∧
    replay [] 1 1 2 3 s₂ [erase] = some [s₂,([x,x,x],[a])] ∧
    replay [] 1 1 1 1 s₂ [erase] ≠ some [s₂,last] ∧
    replay [] 1 1 2 3 s₂ [erase] ≠ some [s₂,last] := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro h
    have lengths := congrArg (Option.map (List.map fun z : Site => z.1.length)) h
    exact (by decide : (some [5,4] : Option (List Nat)) ≠ some [5,2]) lengths
  · intro h
    have lengths := congrArg (Option.map (List.map fun z : Site => z.2.length)) h
    exact (by decide : (some [4,1] : Option (List Nat)) ≠ some [4,2]) lengths

end FiniteEdits

namespace PathExample
open FiniteEdits
open SpockIR (i64min)

/-- Both intermediate local errors disappear. The surrounding source
still fails, and the final edit restores both local results and the
accepted step. Checking just the final state would miss this change. -/
theorem masked_history :
    ∃ src t as ys put, Valid (request (.direct 0) shifts) "demo" src ∧
      accept (request (.direct 0) shifts) "demo" = .ok t ∧
      t.model.M.next = .any as ∧ locate targetFrame 1 1 as [0,1] = some (ys,put) ∧
      let start : Site := (steps (.direct 0) shifts,as)
      let bad : Site := ([choice []],[.any []])
      let last : Site := (twice,[.any ys,.any ys])
      let wrap := rebuild withMiddle put
      let see := observe src.layout t.model.M.cfg 11 i64min
      replay [0,1] 1 1 1 1 start [bad,last] = some [start,wrap bad,wrap last] ∧
      see (middle,ys) = (([],true),([],true)) ∧
      see bad = (([],false),([],false)) ∧
      see last = see (middle,ys) ∧
      ¬ FiniteEdits.Stable see (middle,ys) [bad,last] ∧
      segment src.layout i64min (wrap bad).1 = ([row "n" 6],true) ∧
      segment src.layout i64min (wrap bad).1 = segment src.layout i64min start.1 ∧
      Preserved src t i64min (wrap last) := by
  obtain ⟨src,t,as,ys,put,v,ok,next,l,r,_,old,two,one,doubled,finS,finT⟩ := repeat_failure
  obtain ⟨s,u,bs,_,vs,got,ret,h,_⟩ := dropped_error
  have srcEq := Option.some.inj ((bounded_iff.mpr vs).symm.trans (bounded_iff.mpr v))
  have modelEq := Except.ok.inj (got.symm.trans ok)
  subst s u
  have armsEq := TypedTLA.Action.any.inj (ret.symm.trans next)
  subst bs
  obtain ⟨k,xs,us,p,q,left,right,_,atStart,raw,typed⟩ := h.reopen 1 1
  obtain ⟨ex,ep⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans l))
  obtain ⟨eu,eq⟩ := Prod.mk.inj (Option.some.inj (right.symm.trans r))
  subst xs p us q
  have atOne := atStart (by simp [middle])
  subst k
  have parts : (bounded (request (.direct 0) shifts) "demo").map (fun s =>
      [segment s.layout i64min (withMiddle [choice []]),
       segment s.layout i64min (steps (.direct 0) shifts)]) =
      some [([row "n" 6],true),([row "n" 6],true)] := by decide +kernel
  rw [bounded_iff.mpr v] at parts
  simp only [Option.map_some,Option.some.injEq,List.cons.injEq] at parts
  obtain ⟨masked,initial,_⟩ := parts
  let see := observe src.layout t.model.M.cfg 11 i64min
  have before : see (middle,ys) = (([],true),([],true)) := Prod.ext old one
  have clean : see ([choice []],[.any []]) = (([],false),([],false)) := by
    have empty : evalActionsM t.model.M.cfg (targetEnv i64min) [.any []] = ([],false) := by
      open Pipeline.SymEval in
        simp only [evalActionsM_cons,evalActionsM_nil,evalActionM_any,List.append_nil,Bool.or_false]
    exact Prod.ext rfl empty
  refine ⟨src,t,as,ys,put,v,ok,next,r,
    replay_eq (state := (steps (.direct 0) shifts,as)) (prev := (middle,ys)) l r raw typed _,
    before,clean,Prod.ext (two.trans old.symm) (doubled.trans one.symm),?_,
    masked,masked.trans initial.symm,finS,finT,?_⟩
  · intro stable
    have clash := clean.symm.trans (stable.1.trans before)
    cases clash
  · change Same "n" (segment src.layout i64min (withMiddle twice))
      (evalActionsM t.model.M.cfg (targetEnv i64min) (put [.any ys,.any ys]))
    rw [finS,finT,selected_execute (ss := []) (e := choice (steps (.direct 0) shifts)) v,next]
    exact (h.reconstruct i64min 1 1).2.2

end PathExample
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
