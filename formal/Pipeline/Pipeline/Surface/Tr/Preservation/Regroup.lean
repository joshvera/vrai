import Pipeline.Surface.Tr.Preservation.FiniteEdits

/-! # Experimental F0019 / #249, regrouping contiguous alternatives -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open TypedTLA Reuse FiniteEdits

namespace Regroup

/-- Keep the next arm or put a contiguous prefix inside one choice.
The depth index counts down only when entering a group. -/
inductive Packed {α : Type} (wrap : List α → α) (ready : Nat → α → Prop) :
    Nat → List α → List α → Prop where
  | nil {d} : Packed wrap ready d [] []
  | keep {d x xs ys} : ready d x → Packed wrap ready d xs ys →
      Packed wrap ready d (x :: xs) (x :: ys)
  | group {d xs ys us vs} : Packed wrap ready d xs ys → Packed wrap ready (d+1) us vs →
      Packed wrap ready (d+1) (xs ++ us) (wrap ys :: vs)

/-- One level builds the record. Its field needs the full arithmetic tree. -/
def Ready (d : Nat) (e : SExpr) : Prop :=
  ∃ (lo hi : Nat) (a : Calc), e = Witness.ret lo hi a.code ∧ a.depth + 1 ≤ d

theorem Ready.run {d D : Nat} {e : SExpr} (h : Ready d e) (room : d ≤ D)
    (s : Schema) (n : Int) :
    action s true D (receiver "n" n) e = action s true d (receiver "n" n) e := by
  obtain ⟨lo,hi,a,rfl,need⟩ := h
  obtain ⟨i,rfl⟩ : ∃ i, d = i+1 := ⟨d-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, D = j+1 := ⟨D-1,by omega⟩
  have field (want) : value s true j (receiver "n" n) want a.code =
      value s true i (receiver "n" n) want a.code :=
    (a.evaluate s n (by omega) want).trans (a.evaluate s n (by omega) want).symm
  simp only [Witness.ret,action,value,buildRecord,List.mapM_cons,List.mapM_nil,field]

/-- The extra tail runs at the original depth. It can produce rows even
if the group fails, and its error is combined with the group's error. -/
theorem source_tail {d xs ys} (p : Packed choice Ready d xs ys)
    (s : Schema) (n : Int) {D : Nat} (room : d ≤ D) (tail : List SExpr) :
    segment s n (xs ++ tail) D = combine (segment s n ys d) (segment s n tail D) := by
  induction p generalizing tail with
  | nil => simp [segment,combine]
  | @keep d e xs ys ok rest ih =>
    change combine (action s true D (receiver "n" n) e) (segment s n (xs ++ tail) D) =
      combine (combine (action s true d (receiver "n" n) e) (segment s n ys d)) _
    rw [ok.run room,ih room]
    simp [combine,List.append_assoc,Bool.or_assoc]
  | @group d xs ys us vs inner rest ih it =>
    rw [List.append_assoc,ih (by omega),it room]
    change combine _ (combine _ _) =
      combine (combine (segment s n ys d) (segment s n vs (d+1))) _
    simp [combine,List.append_assoc,Bool.or_assoc]

/-- Typed choices have no evaluation fuel. Their structural index can
be chosen independently of both the source depth and the source groups. -/
theorem target_tail {h xs ys}
    (p : Packed TypedTLA.Action.any (fun _ _ => True) h xs ys)
    (cfg : Cfg) (n : Int) (tail : List TypedTLA.Action) :
    let run := evalActionsM cfg (targetEnv n)
    run (xs ++ tail) = ((run ys).1 ++ (run tail).1,(run ys).2 || (run tail).2) := by
  open Pipeline.SymEval in
    induction p generalizing tail with
    | nil => simp [evalActionsM_nil]
    | keep _ _ ih =>
      dsimp only at ih ⊢
      simp only [List.cons_append,evalActionsM_cons,ih,List.append_assoc,Bool.or_assoc]
    | group _ _ ih it =>
      dsimp only at ih it ⊢
      rw [List.append_assoc,ih,it]
      simp only [evalActionsM_cons,evalActionM_any,List.append_assoc,Bool.or_assoc]

/-- Each side groups its own original ordered arms. There are no
evaluation premises and the grouping boundaries may differ. -/
def Grouping (d : Nat) (base z : Site) : Prop :=
  Packed choice Ready d base.1 z.1 ∧
    ∃ h, Packed TypedTLA.Action.any (fun _ _ => True) h base.2 z.2

theorem Grouping.observe_eq {d base z} (g : Grouping d base z)
    (s : Schema) (cfg : Cfg) (n : Int) :
    observe s cfg d n z = observe s cfg d n base := by
  obtain ⟨src,_,tgt⟩ := g
  apply Prod.ext
  · have raw := source_tail src s n (D := d) (Nat.le_refl d) []
    simpa [observe,segment,combine] using raw.symm
  · open Pipeline.SymEval in
      have run := target_tail tgt cfg n []
      simpa [observe,evalActionsM_nil] using run.symm

/-- Different edits may introduce different group trees. Prove each
adjacent comparison by recovering the common ordered flat observation. -/
theorem stable {d flat initial} {zs : List Site}
    (groups : ∀ z ∈ initial :: zs, Grouping d flat z)
    (s : Schema) (cfg : Cfg) (n : Int) :
    FiniteEdits.Stable (observe s cfg d n) initial zs := by
  induction zs generalizing initial with
  | nil => exact True.intro
  | cons z zs ih =>
    have prev := (groups initial List.mem_cons_self).observe_eq s cfg n
    have rest : ∀ y ∈ z :: zs, Grouping d flat y :=
      fun y hy => groups y (List.mem_cons_of_mem _ hy)
    have hit := (rest z List.mem_cons_self).observe_eq s cfg n
    exact ⟨hit.trans prev.symm,ih rest⟩

variable {w : Nat → Nat} {ps : TypeWrites} {f : Labels} {src : Source}
  {es : List SExpr} {path : List Nat} {pick : Nat → Nat → List SExpr}

/-- Apply the structural test at the residual depth of the selected site.
The original slice can itself be a grouping of the same flat arms. -/
theorem regroup_step {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (sel : GuardPath es path pick) :
    ∃ t as out, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 es as path pick out ∧
      ∀ i j, ∃ depth k xs ys putS putT,
        locate sourceFrame i j es path = some (xs,putS) ∧
        locate targetFrame i j as path = some (ys,putT) ∧
        depth + path.length * 2 = 15 ∧ k ≤ i ∧ (xs ≠ [] → k = i) ∧
        ∀ (flat : Site) (zs : List Site), (∀ z ∈ (xs,ys) :: zs, Grouping depth flat z) →
          let states := (es,as) :: zs.map (rebuild putS putT)
          replay path k i j j (es,as) zs = some states ∧
          ∀ n, let see := observe src.layout t.model.M.cfg depth n
            FiniteEdits.Stable see (xs,ys) zs ∧
            (∀ z ∈ zs, see z = see (xs,ys) ∧ Same "n" (see z).1 (see z).2) ∧
            ∀ state ∈ states, Preserved src t n state := by
  obtain ⟨t,as,out,corr,next,h,allCuts⟩ := finite_step shape v sel
  refine ⟨t,as,out,corr,next,h,fun i j => ?_⟩
  obtain ⟨d,k,xs,ys,p,q,l,r,fuel,le,atStart,many⟩ := allCuts i j
  refine ⟨d,k,xs,ys,p,q,l,r,fuel,le,atStart,fun _ zs groups => ⟨(many zs).1,fun n => ?_⟩⟩
  have ok := stable groups src.layout t.model.M.cfg n
  exact ⟨ok,((many zs).2 n).2 ok⟩

theorem Packed.wrapAll {α : Type} {wrap : List α → α} {ready : Nat → α → Prop}
    {d xs ys} (p : Packed wrap ready d xs ys) : Packed wrap ready (d+1) xs [wrap ys] := by
  simpa only [List.append_nil] using Packed.group p (.nil (d := d+1))

theorem typed_flat (ys : List TypedTLA.Action) :
    Packed TypedTLA.Action.any (fun _ _ => True) 0 ys ys := by
  induction ys with
  | nil => exact .nil
  | cons _ _ ih => exact .keep True.intro ih

theorem literal (p : Nat) (i : Int) {d : Nat} (room : 2 ≤ d) : Ready d (result p i) :=
  ⟨p,p+10,.lit i ⟨p+7,p+8⟩,rfl,room⟩

theorem shift (p extra : Nat) (q : Int) {d : Nat} (room : 4 ≤ d) :
    Ready d (shiftSite p extra q) :=
  ⟨p,p+19+extra,.op true ⟨p+7,p+17+extra⟩ (.field (p+7))
    (.lit q ⟨p+16,p+17+extra⟩),rfl,room⟩

end Regroup

namespace SliceExample
open Regroup
open SpockIR (i64min)

def mixedArms := [result 174 7,result 184 2,result 194 7,shiftSite 204 1 (-1)]

def nestedArms :=
  [choice [result 174 7,result 184 2],choice [choice [result 194 7,shiftSite 204 1 (-1)]]]

def edits (ys : List TypedTLA.Action) : List Site :=
  [([choice mixedArms],ys),
   (nestedArms,[.any ys])]

/-- Two choices above the addition require six levels in the second tree. -/
theorem grouped (ys : List TypedTLA.Action) {d : Nat} (room : 6 ≤ d) :
    ∀ z ∈ (mixedArms,ys) :: edits ys, Grouping d (mixedArms,ys) z := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+2 := ⟨d-2,by omega⟩
  intro z hz
  simp only [edits,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨.keep (literal 174 7 (by omega)) (.keep (literal 184 2 (by omega))
      (.keep (literal 194 7 (by omega)) (.keep (Regroup.shift 204 1 (-1) (by omega)) .nil))),
      0,typed_flat ys⟩
  · exact ⟨Packed.wrapAll (.keep (literal 174 7 (by omega)) (.keep (literal 184 2 (by omega))
      (.keep (literal 194 7 (by omega)) (.keep (Regroup.shift 204 1 (-1) (by omega)) .nil)))),
      0,typed_flat ys⟩
  · have left : Packed choice Ready (k+1) [result 174 7,result 184 2]
        [result 174 7,result 184 2] :=
      .keep (literal _ _ (by omega)) (.keep (literal _ _ (by omega)) .nil)
    have right : Packed choice Ready k [result 194 7,shiftSite 204 1 (-1)]
        [result 194 7,shiftSite 204 1 (-1)] :=
      .keep (literal _ _ (by omega)) (.keep (Regroup.shift _ _ _ (by omega)) .nil)
    exact ⟨Packed.group left right.wrapAll.wrapAll,1,(typed_flat ys).wrapAll⟩

/-- A retained cut on an accepted step. At the minimum input, both
regroupings keep the repeated 7 and the underflow after it. -/
theorem mixed_history :
    ∃ src t as, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧
      let ys := (as.drop 2).take 4
      let states := (steps,as) :: (edits ys).map (rebuild (splice steps 2 4) (splice as 2 4))
      replay [] 2 2 4 4 (steps,as) (edits ys) = some states ∧
      (∀ n, FiniteEdits.Stable (observe src.layout t.model.M.cfg 15 n)
          (mixedArms,ys) (edits ys) ∧ ∀ state ∈ states, Preserved src t n state) ∧
      ∀ z ∈ edits ys, observe src.layout t.model.M.cfg 15 i64min z =
        (([7,2,7].map (row "n"),true),([.int 7,.int 2,.int 7],true)) := by
  obtain ⟨src,t,as,v,ok,next,_,_,_,seen,_⟩ := control
  have shape := CheckedBranches.leaf (w := fun _ => 1) (.shift 115 (-1))
    (.guard 135 173 (.direct 0) (.leaf (.shift 151 (-1)) .nil)
      (.leaf (.lit 174 7) (.leaf (.lit 184 2) (.leaf (.lit 194 7) (.leaf (.shift 204 (-1)) .nil)))))
  obtain ⟨u,bs,_,corr,ret,_,allCuts⟩ := regroup_step (es := steps) shape v .here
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
  obtain ⟨trace,each⟩ := many _ _ (grouped ((as.drop 2).take 4) (by decide))
  refine ⟨src,t,as,v,ok,next,trace,fun n => ⟨(each n).1,(each n).2.2⟩,fun z hz => ?_⟩
  exact ((each i64min).2.1 z hz).1.trans (Prod.ext seen.1 seen.2)

def swapped := [choice [result 184 2,result 174 7,result 194 7,shiftSite 204 1 (-1)]]
def dropped := [choice [result 174 7,result 184 2,shiftSite 204 1 (-1)]]

/-- At input zero one missing level loses a row and introduces an error.
At the minimum, swapping two rows or losing a duplicate changes the
ordered result even though the trailing underflow persists. -/
theorem discriminate_regrouping :
    ∃ src, Valid request "demo" src ∧
      segment src.layout 0 mixedArms 5 = ([7,2,7,-1].map (row "n"),false) ∧
      segment src.layout 0 nestedArms 5 = ([7,2,7].map (row "n"),true) ∧
      segment src.layout 0 nestedArms 6 = ([7,2,7,-1].map (row "n"),false) ∧
      segment src.layout i64min mixedArms 6 = ([7,2,7].map (row "n"),true) ∧
      segment src.layout i64min swapped 6 = ([2,7,7].map (row "n"),true) ∧
      segment src.layout i64min dropped 6 = ([7,2].map (row "n"),true) ∧
      ∀ cfg ys, let base : Site := (mixedArms,ys)
        (∀ n, FiniteEdits.Stable (observe src.layout cfg 6 n) base (edits ys)) ∧
        ¬ FiniteEdits.Stable (observe src.layout cfg 5 0) base (edits ys) ∧
        ¬ FiniteEdits.Stable (observe src.layout cfg 6 i64min) base [(swapped,ys)] ∧
        ¬ FiniteEdits.Stable (observe src.layout cfg 6 i64min) base [(dropped,ys)] := by
  have parts : (bounded request "demo").map (fun s =>
      [segment s.layout 0 mixedArms 5,segment s.layout 0 nestedArms 5,
       segment s.layout 0 nestedArms 6,segment s.layout i64min mixedArms 6,
       segment s.layout i64min swapped 6,segment s.layout i64min dropped 6]) =
      some [([7,2,7,-1].map (row "n"),false),([7,2,7].map (row "n"),true),
        ([7,2,7,-1].map (row "n"),false),([7,2,7].map (row "n"),true),
        ([2,7,7].map (row "n"),true),([7,2].map (row "n"),true)] := by decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  simp only [List.cons.injEq] at hits
  obtain ⟨flat,shallow,enough,orig,order,loss,_⟩ := hits
  refine ⟨src,bounded_iff.mp bound,flat,shallow,enough,orig,order,loss,fun cfg ys =>
    ⟨fun n => stable (grouped ys (by decide)) src.layout cfg n,?_,?_,?_⟩⟩
  · intro h
    have eq := congrArg Prod.fst (h.at_stage (z := (nestedArms,[.any ys])) (by simp [edits]))
    change segment src.layout 0 nestedArms 5 = segment src.layout 0 mixedArms 5 at eq
    simp [shallow,flat] at eq
  · intro h
    have eq := congrArg Prod.fst h.1
    change segment src.layout i64min swapped 6 = segment src.layout i64min mixedArms 6 at eq
    simp [order,orig,row] at eq
  · intro h
    have eq := congrArg Prod.fst h.1
    change segment src.layout i64min dropped 6 = segment src.layout i64min mixedArms 6 at eq
    simp [loss,orig,row] at eq

end SliceExample
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
