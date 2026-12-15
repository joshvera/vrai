import Pipeline.Surface.Tr.Preservation.Reuse

/- The four helper proofs below are private in Reuse. Keep them local here
so the successive edits use only the public interface of the imported module. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open TypedTLA Reuse
variable {w : Nat → Nat} {ps : TypeWrites} {f : Labels} {src : Source}
private theorem raw_append (s : Schema) (n : Int) (d : Nat) (xs ys : List SExpr) :
    segment s n (xs ++ ys) d = combine (segment s n xs d) (segment s n ys d) := by
  induction xs with
  | nil => simp [segment,combine]
  | cons e es ih =>
    change combine _ (segment s n (es ++ ys) d) = combine (combine _ (segment s n es d)) _
    rw [ih]
    simp [combine,List.append_assoc,Bool.or_assoc]

private theorem typed_append (cfg : Cfg) (n : Int) (xs ys : List TypedTLA.Action) :
    let run := evalActionsM cfg (targetEnv n)
    run (xs ++ ys) = ((run xs).1 ++ (run ys).1,(run xs).2 || (run ys).2) := by
  open Pipeline.SymEval in
    induction xs with
    | nil => simp [evalActionsM_nil]
    | cons a as ih =>
      dsimp only at ih ⊢
      simp only [List.cons_append,evalActionsM_cons,ih,List.append_assoc,Bool.or_assoc]

section
variable {path : List Nat}
private theorem locate_step {α : Type} {unpack : α → Option (List α × (List α → α))}
    {xs cs zs : List α} {i j k : Nat} {a : α} {wrap : List α → α} {put : List α → List α}
    (pos : xs[k]? = some a) (frame : unpack a = some (cs,wrap))
    (hit : locate unpack i j cs path = some (zs,put)) :
    locate unpack i j xs (k :: path) =
      some (zs,fun ws => splice xs k 1 [wrap (put ws)]) := by
  rw [locate,pos]
  simp only [Option.bind,frame,hit,Option.map]

end
namespace RebuildExample
private theorem literals {req : InputFile} (v : Valid (graphAt req [] (choice steps)) req.key src) (n : Int) (d : Nat) :
    segment src.layout n leaves (d+2) = ([7,2,7].map (row "n"),false) := by
  have fields := (Witness.select_methods (i := implementation [] (choice steps)) (template v)).fields
  have lit (p : Nat) (z : Int) (ok : i64 z = true) :
      action src.layout true (d+2) (receiver "n" n) (result p z) = ([row "n" z],false) := by
    change (match buildRecord src.layout (value src.layout true (d+1)) (receiver "n" n)
        [(Witness.ident "n" (p+4),some (.mk (.int z) ⟨p+7,p+8⟩))] with
      | some (.state r) => ([r],false)
      | _ => ([],true)) = _
    have run : value src.layout true (d+1) (receiver "n" n) (some .int)
        (.mk (.int z) ⟨p+7,p+8⟩) = checked z := rfl
    simp only [buildRecord,fields,Witness.ident,List.mapM_cons,List.mapM_nil,
      List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure]
    rw [run]
    unfold checked
    rw [ok]
    rfl
  simp only [segment,leaves,List.foldr_cons,List.foldr_nil,lit 167 7 rfl,lit 177 2 rfl,lit 187 7 rfl]
  rfl

end RebuildExample

section Successive
variable {s : Schema} {cfg : Cfg} {es : List SExpr} {as : List TypedTLA.Action}
  {path : List Nat} {pick : Nat → Nat → List SExpr} {out : Nat → Nat → List TypedTLA.Action}

/-- Perform one edit by looking up the site in the supplied list. -/
def edit {α : Type} (unpack : α → Option (List α × (List α → α))) (i j : Nat)
    (xs : List α) (path : List Nat) (zs : List α) : Option (List α) :=
  (locate unpack i j xs path).map fun site => site.2 zs

private theorem reopen_middle {α : Type} (l m r : List α) :
    ((l ++ (m ++ r)).drop l.length).take m.length = m ∧
    splice (l ++ (m ++ r)) l.length m.length = (fun zs => l ++ (zs ++ r)) := by
  constructor
  · rw [List.drop_append_length,List.take_append_length]
  · funext zs
    unfold splice
    rw [List.take_append_length,← List.drop_drop,List.drop_append_length,List.drop_append_length]

private theorem reopen_here {α : Type} (unpack : α → Option (List α × (List α → α)))
    (xs : List α) (i j : Nat) (zs : List α) :
    locate unpack (xs.take i).length zs.length (splice xs i j zs) [] =
      some (zs,splice xs i j) := by
  obtain ⟨part,put⟩ := reopen_middle (xs.take i) zs (xs.drop (i+j))
  rw [locate]
  change some ((((xs.take i) ++ (zs ++ xs.drop (i+j))).drop (xs.take i).length).take zs.length,
    splice (xs.take i ++ (zs ++ xs.drop (i+j))) (xs.take i).length zs.length) = _
  rw [part,put] <;> rfl

private theorem reopen_guard {α : Type} {unpack : α → Option (List α × (List α → α))}
    {xs cs zs : List α} {i j k : Nat} {a : α} {wrap : List α → α} {put : List α → List α}
    (pos : xs[k]? = some a) (frame : unpack (wrap cs) = some (cs,wrap))
    (hit : locate unpack i j cs path = some (zs,put)) :
    locate unpack i j (splice xs k 1 [wrap cs]) (k :: path) =
      some (zs,fun ws => splice xs k 1 [wrap (put ws)]) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp pos
  have len : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt lt)
  have slot : (splice xs k 1 [wrap cs])[k]? = some (wrap cs) := by
    unfold splice
    rw [List.getElem?_append_right (Nat.le_of_eq len),len,Nat.sub_self] <;> rfl
  have keep : splice (splice xs k 1 [wrap cs]) k 1 = splice xs k 1 := by
    have eq := (reopen_middle (xs.take k) [wrap cs] (xs.drop (k+1))).2
    rw [len] at eq
    exact eq
  have found := locate_step slot frame hit
  rw [keep] at found
  exact found

/-- A new lookup through every old guard finds exactly the inserted
alternatives and the original insertion function. A start beyond the
terminal list is clamped to its end. Each side uses its own new width. -/
theorem Along.reopen {d} (h : Along s cfg d es as path pick out) (i j : Nat) :
    ∃ k xs ys putS putT,
      locate sourceFrame i j es path = some (xs,putS) ∧
      locate targetFrame i j as path = some (ys,putT) ∧
      k ≤ i ∧ (xs ≠ [] → k = i) ∧
      (∀ zs : List SExpr, locate sourceFrame k zs.length (putS zs) path = some (zs,putS)) ∧
      (∀ ts : List TypedTLA.Action, locate targetFrame k ts.length (putT ts) path = some (ts,putT)) := by
  induction h with
  | @here d es as arms =>
    have len : (as.take i).length = (es.take i).length := by
      simp only [List.length_take,arms.cuts.1]
    refine ⟨(es.take i).length,(es.drop i).take j,(as.drop i).take j,splice es i j,
      splice as i j,rfl,rfl,List.length_take_le i es,?_,reopen_here sourceFrame es i j,?_⟩
    · intro nonempty
      by_cases fits : i ≤ es.length
      · exact List.length_take_of_le fits
      · exact False.elim (nonempty (by rw [List.drop_of_length_le (by omega),List.take_nil]))
    · intro ts
      rw [← len]
      exact reopen_here targetFrame as i j ts
  | @step d es as a p r b cs test bs path pick out pos slot _ _ _ ih =>
    obtain ⟨k,xs,ys,putS,putT,left,right,le,atStart,raw,typed⟩ := ih
    have l := locate_step (unpack := sourceFrame) (cs := cs) (wrap := guardedAt p r b) pos rfl left
    have t := locate_step (unpack := targetFrame) (cs := bs)
      (wrap := fun zs => TypedTLA.Action.req test (.any zs)) slot rfl right
    refine ⟨k,xs,ys,_,_,l,t,le,atStart,fun zs => ?_,fun ts => ?_⟩
    · exact reopen_guard (unpack := sourceFrame) (cs := putS zs)
        (wrap := guardedAt p r b) pos rfl (raw zs)
    · exact reopen_guard (unpack := targetFrame) (cs := putT ts)
        (wrap := fun us => TypedTLA.Action.req test (.any us)) slot rfl (typed ts)

/-- The second edit runs on the first result, without requiring a fresh
translation or alignment of the inserted arms. Check the two local transitions
separately at the same input and residual depth, even under disabled guards. -/
theorem successive_step {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (sel : GuardPath es path pick) :
    ∃ t as out, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 es as path pick out ∧
      ∀ i j, ∃ depth k xs ys putS putT,
        locate sourceFrame i j es path = some (xs,putS) ∧
        locate targetFrame i j as path = some (ys,putT) ∧
        depth + path.length * 2 = 15 ∧ k ≤ i ∧ (xs ≠ [] → k = i) ∧
        ∀ (a c : List SExpr) (b e : List TypedTLA.Action),
          (edit sourceFrame i j es path a).bind
            (fun mid => edit sourceFrame k a.length mid path c) = some (putS c) ∧
          (edit targetFrame i j as path b).bind
            (fun mid => edit targetFrame k b.length mid path e) = some (putT e) ∧
          ∀ n, let raw := fun us => segment src.layout n us depth
               let run := evalActionsM t.model.M.cfg (targetEnv n)
               let kept := fun us vs =>
                 Same "n" (raw us) (run vs) ∧
                 segment src.layout n (putS us) = successors src (row "n" n) ∧
                 run (putT vs) = t.model.M.evA (targetEnv n) t.model.M.next ∧
                 Same "n" (segment src.layout n (putS us)) (run (putT vs))
               raw a = raw xs → run b = run ys → raw c = raw a → run e = run b →
                 kept a b ∧ kept c e := by
  obtain ⟨t,as,out,corr,next,h,once⟩ := replacement_step shape v sel
  refine ⟨t,as,out,corr,next,h,fun i j => ?_⟩
  obtain ⟨depth,xs,ys,putS,putT,l,r,fuel,applyOnce⟩ := once i j
  obtain ⟨k,xs',ys',putS',putT',l',r',le,atStart,raw,typed⟩ := h.reopen i j
  obtain ⟨ex,ep⟩ := Prod.mk.inj (Option.some.inj (l'.symm.trans l))
  subst xs' putS'
  obtain ⟨ey,eq⟩ := Prod.mk.inj (Option.some.inj (r'.symm.trans r))
  subst ys' putT'
  refine ⟨depth,k,xs,ys,putS,putT,l,r,fuel,le,atStart,fun a c b e => ⟨?_,?_,?_⟩⟩
  · simp only [edit,l,Option.map_some,Option.bind,raw a]
  · simp only [edit,r,Option.map_some,Option.bind,typed b]
  · intro n
    dsimp only
    intro sa tb sc te
    have first := (applyOnce n).2 a b sa tb
    have last := (applyOnce n).2 c e (sc.trans sa) (te.trans tb)
    refine ⟨⟨?_,first⟩,⟨?_,last⟩⟩
    · rw [sa,tb]
      exact (applyOnce n).1
    · rw [sc,te,sa,tb]
      exact (applyOnce n).1

end Successive

namespace RebuildExample

def pairs : List SExpr :=
  [choice [result 167 7,result 177 2],choice [result 187 7]]

def splitActions (ys : List TypedTLA.Action) : List TypedTLA.Action :=
  [.any (ys.take 2),.any (ys.drop 2)]

/-- The source goes from three slots to one to two. The target goes
from three to two to one. Both evaluations retain the duplicate at
every input, including when an outer guard hides the terminal list. -/
theorem staggered :
    ∃ src t as ys put, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧
      locate targetFrame 0 3 as [1,1] = some (ys,put) ∧ ys.length = 3 ∧
      (edit sourceFrame 0 3 steps [1,1] [choice leaves]).bind
        (fun mid => edit sourceFrame 0 1 mid [1,1] pairs) = some (withLeaves pairs) ∧
      (edit targetFrame 0 3 as [1,1] (splitActions ys)).bind
        (fun mid => edit targetFrame 0 2 mid [1,1] [.any ys]) = some (put [.any ys]) ∧
      ∀ n, let run := evalActionsM t.model.M.cfg (targetEnv n)
           let keeps := fun zs ts =>
             segment src.layout n zs 11 = ([7,2,7].map (row "n"),false) ∧
             run ts = ([.int 7,.int 2,.int 7],false) ∧
             segment src.layout n (withLeaves zs) = successors src (row "n" n) ∧
             run (put ts) = t.model.M.evA (targetEnv n) t.model.M.next ∧
             Same "n" (segment src.layout n (withLeaves zs)) (run (put ts))
           keeps [choice leaves] (splitActions ys) ∧ keeps pairs [.any ys] := by
  obtain ⟨src,t,as,ys,put,v,ok,next,found,r,len,prior⟩ := regroup
  have shape := CheckedBranches.leaf (w := fun _ => 0) (.lit 115 4)
    (.guard 125 216 (.direct 2) (.leaf (.lit 141 5)
      (.guard 151 201 (.direct 1) (.leaf (.lit 167 7) (.leaf (.lit 177 2) (.leaf (.lit 187 7) .nil)))
        (.leaf (.lit 202 6) .nil))) (.leaf (.lit 217 8) .nil))
  have sel : GuardPath steps [1,1] pick :=
    .step (p := 125) (r := 216) (b := .direct 2) (cs := kids) rfl
      (.step (p := 151) (r := 201) (b := .direct 1) (cs := leaves) rfl .here)
  obtain ⟨u,bs,_,corr,ret,_,two⟩ := successive_step (es := steps) shape v sel
  obtain ⟨_,_,_,_,_,_,_,got,_⟩ := corr
  have sameModel := Except.ok.inj (got.symm.trans ok)
  subst u
  have sameArms := TypedTLA.Action.any.inj (ret.symm.trans next)
  subst bs
  obtain ⟨depth,k,xs,us,p,q,l,tloc,fuel,le,_,both⟩ := two 0 3
  obtain ⟨ex,ep⟩ := Prod.mk.inj (Option.some.inj (l.symm.trans found))
  obtain ⟨eu,eq⟩ := Prod.mk.inj (Option.some.inj (tloc.symm.trans r))
  subst xs p us q
  change depth + 4 = 15 at fuel
  have dep : depth = 11 := by omega
  have start : k = 0 := by omega
  subst depth k
  obtain ⟨source,target,keep⟩ := both [choice leaves] pairs (splitActions ys) [.any ys]
  refine ⟨src,t,as,ys,put,v,ok,next,r,len,source,target,fun n => ?_⟩
  have split : segment src.layout n pairs 11 = segment src.layout n leaves 10 := by
    change combine (segment src.layout n [result 167 7,result 177 2] 10)
        (combine (segment src.layout n [result 187 7] 10) ([],false)) =
      segment src.layout n ([result 167 7,result 177 2] ++ [result 187 7]) 10
    rw [raw_append]
    simp [combine]
  have singleRun : evalActionsM t.model.M.cfg (targetEnv n) [.any ys] =
      evalActionsM t.model.M.cfg (targetEnv n) ys := by
    open Pipeline.SymEval in
      simp only [evalActionsM_cons,evalActionsM_nil,evalActionM_any,List.append_nil,Bool.or_false]
  have splitRun : evalActionsM t.model.M.cfg (targetEnv n) (splitActions ys) =
      evalActionsM t.model.M.cfg (targetEnv n) ys := by
    have joined := typed_append t.model.M.cfg n (ys.take 2) (ys.drop 2)
    rw [List.take_append_drop] at joined
    open Pipeline.SymEval in
      simp only [splitActions,evalActionsM_cons,evalActionsM_nil,evalActionM_any,
        List.append_nil,Bool.or_false]
    exact joined.symm
  have first := (prior n).1
  have last := split.trans (literals v n 8)
  obtain ⟨mid,final⟩ := keep n (first.trans (literals v n 9).symm) splitRun
    (last.trans first.symm) (singleRun.trans splitRun.symm)
  exact ⟨⟨first,splitRun.trans (singleRun.symm.trans (prior n).2.1),mid.2⟩,
    ⟨last,(prior n).2.1,final.2⟩⟩

end RebuildExample

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
