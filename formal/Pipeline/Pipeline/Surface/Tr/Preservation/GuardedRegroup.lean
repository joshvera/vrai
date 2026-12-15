import Pipeline.Surface.Tr.Preservation.Regroup

/-! # Experimental F0019 / #249, ordered regrouping across guarded forests -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open TypedTLA Reuse FiniteEdits

namespace GuardedRegroup

/-- Depth of the comparison itself, excluding the surrounding block. -/
def testDepth : Limit → Nat
  | .direct _ => 3
  | .add .. | .sub .. => 4
  | .nested _ g => g.depth

/-- The same test runs at both depths. Arithmetic failure is allowed. -/
theorem test_run (s : Schema) (n : Int) (p : Nat) (b : Limit) {d D : Nat}
    (need : testDepth b ≤ d) (room : d ≤ D) :
    value s true D (receiver "n" n) (some .bool) (b.term p) =
      value s true d (receiver "n" n) (some .bool) (b.term p) := by
  cases b with
  | direct i =>
    change 3 ≤ d at need
    obtain ⟨k,rfl⟩ : ∃ k, d = k+3 := ⟨d-3,by omega⟩
    obtain ⟨l,rfl⟩ : ∃ l, D = l+3 := ⟨D-3,by omega⟩
    rfl
  | add q i | sub q i =>
    change 4 ≤ d at need
    obtain ⟨k,rfl⟩ : ∃ k, d = k+4 := ⟨d-4,by omega⟩
    obtain ⟨l,rfl⟩ : ∃ l, D = l+4 := ⟨D-4,by omega⟩
    rfl
  | nested _ g =>
    change g.depth ≤ d at need
    exact (g.evaluate s n (Nat.le_trans need room)).trans (g.evaluate s n need).symm

theorem guard_run (s : Schema) (n : Int) (p r : Nat) (b : Limit)
    (cs : List SExpr) (d : Nat) :
    action s true (d+2) (receiver "n" n) (guardedAt p r b cs) =
      match value s true (d+1) (receiver "n" n) (some .bool) (b.term p) with
      | some (.scalar (.bool true)) => segment s n cs d
      | some (.scalar (.bool false)) => ([],false)
      | _ => ([],true) := by
  unfold guardedAt ChoiceList.blockAt
  rw [action,statements] <;> rfl

/-- Regroup consecutive arms at any level. A guard keeps its test and
its own children. The block spends one level before the test, then the
choice spends another before its arms. Siblings keep the full budget. -/
inductive Forest : Nat → List SExpr → List SExpr → Prop where
  | nil {d} : Forest d [] []
  | leaf {d e xs ys} : Regroup.Ready d e → Forest d xs ys → Forest d (e :: xs) (e :: ys)
  | guard {d cs zs xs ys} (p r : Nat) (b : Limit) :
      testDepth b ≤ d+1 → Forest d cs zs → Forest (d+2) xs ys →
      Forest (d+2) (guardedAt p r b cs :: xs) (guardedAt p r b zs :: ys)
  | group {d xs ys us vs} : Forest d xs ys → Forest (d+1) us vs →
      Forest (d+1) (xs ++ us) (choice ys :: vs)

/-- Extra trailing siblings run at the original depth, including after
a failed guard. Their rows append in order and their error bits disjoin. -/
theorem Forest.tail {d xs ys} (f : Forest d xs ys) (s : Schema) (n : Int)
    {D : Nat} (room : d ≤ D) (rest : List SExpr) :
    segment s n (xs ++ rest) D = combine (segment s n ys d) (segment s n rest D) := by
  induction f generalizing D rest with
  | nil => simp [segment,combine]
  | @leaf d e xs ys ok _ ih =>
    change combine (action s true D (receiver "n" n) e) (segment s n (xs ++ rest) D) =
      combine (combine (action s true d (receiver "n" n) e) (segment s n ys d)) _
    rw [ok.run room,ih room]
    simp [combine,List.append_assoc,Bool.or_assoc]
  | @group d xs ys us vs _ _ ih it =>
    rw [List.append_assoc,ih (D := D) (by omega),it room]
    change combine _ (combine _ _) =
      combine (combine (segment s n ys d) (segment s n vs (d+1))) _
    simp [combine,List.append_assoc,Bool.or_assoc]
  | @guard d cs zs xs ys p r b need _ _ inside outside =>
    obtain ⟨k,rfl⟩ : ∃ k, D = k+2 := ⟨D-2,by omega⟩
    have children : segment s n cs k = segment s n zs d := by
      simpa [segment,combine] using inside (D := k) (by omega) []
    change combine (action s true (k+2) (receiver "n" n) (guardedAt p r b cs))
        (segment s n (xs ++ rest) (k+2)) =
      combine (combine (action s true (d+2) (receiver "n" n) (guardedAt p r b zs))
        (segment s n ys (d+2))) _
    rw [guard_run,guard_run,test_run s n p b need (D := k+1) (by omega),children,outside room]
    simp [combine,List.append_assoc,Bool.or_assoc]

/-- Typed groups may split at different positions. A requirement
retains its test while its own action list may be regrouped. -/
inductive Target : List TypedTLA.Action → List TypedTLA.Action → Prop where
  | nil : Target [] []
  | keep {a xs ys} : Target xs ys → Target (a :: xs) (a :: ys)
  | guard {cs zs xs ys} (test : TypedTLA.Expr) : Target cs zs → Target xs ys →
      Target (.req test (.any cs) :: xs) (.req test (.any zs) :: ys)
  | group {xs ys us vs} : Target xs ys → Target us vs → Target (xs ++ us) (.any ys :: vs)

theorem Target.run {xs ys} (t : Target xs ys) (cfg : Cfg) (n : Int) :
    evalActionsM cfg (targetEnv n) xs = evalActionsM cfg (targetEnv n) ys := by
  open Pipeline.SymEval in
    induction t with
    | nil => rfl
    | keep _ ih => simp only [evalActionsM_cons,ih]
    | guard test _ _ inside outside =>
      simp only [evalActionsM_cons,evalActionM_req,evalActionM_any,inside,outside]
    | @group xs ys us vs _ _ inner rest =>
      have append := Regroup.target_tail (Regroup.typed_flat xs) cfg n us
      dsimp only at append
      rw [append,inner,rest,evalActionsM_cons,evalActionM_any]

/-- Structural witnesses only. Both forests descend from the same
original pair of ordered lists, with no shared grouping boundaries required. -/
def Grouped (d : Nat) (base z : Site) : Prop :=
  Forest d base.1 z.1 ∧ Target base.2 z.2

theorem Grouped.observe_eq {d base z} (g : Grouped d base z)
    (s : Schema) (cfg : Cfg) (n : Int) :
    observe s cfg d n z = observe s cfg d n base := by
  refine Prod.ext ?_ (g.2.run cfg n).symm
  simpa [observe,segment,combine] using (g.1.tail s n (D := d) (Nat.le_refl d) []).symm

/-- Different edits may introduce different group trees. Prove each
adjacent comparison by recovering the common ordered flat observation. -/
theorem stable {d flat initial} {zs : List Site}
    (groups : ∀ z ∈ initial :: zs, Grouped d flat z)
    (s : Schema) (cfg : Cfg) (n : Int) :
    FiniteEdits.Stable (observe s cfg d n) initial zs := by
  induction zs generalizing initial with
  | nil => exact True.intro
  | cons z zs ih =>
    have prev := (groups initial List.mem_cons_self).observe_eq s cfg n
    have rest : ∀ y ∈ z :: zs, Grouped d flat y :=
      fun y hy => groups y (List.mem_cons_of_mem _ hy)
    have hit := (rest z List.mem_cons_self).observe_eq s cfg n
    exact ⟨hit.trans prev.symm,ih rest⟩

variable {w : Nat → Nat} {ps : TypeWrites} {f : Labels} {src : Source}
  {es : List SExpr} {path : List Nat} {pick : Nat → Nat → List SExpr}

/-- Apply the structural test at the residual depth of the selected site.
Guards can occur on the path, within the selected arms or both. -/
theorem guarded_step {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (sel : GuardPath es path pick) :
    ∃ t as out, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 es as path pick out ∧
      ∀ i j, ∃ depth k xs ys putS putT,
        locate sourceFrame i j es path = some (xs,putS) ∧
        locate targetFrame i j as path = some (ys,putT) ∧
        depth + path.length * 2 = 15 ∧ k ≤ i ∧ (xs ≠ [] → k = i) ∧
        ∀ (flat : Site) (zs : List Site), (∀ z ∈ (xs,ys) :: zs, Grouped depth flat z) →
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

theorem Forest.wrap {d xs ys} (p : Forest d xs ys) : Forest (d+1) xs [choice ys] := by
  simpa only [List.append_nil] using Forest.group p (.nil (d := d+1))

theorem Target.wrap {xs ys} (p : Target xs ys) : Target xs [.any ys] := by
  simpa only [List.append_nil] using Target.group p .nil

theorem Target.refl (xs : List TypedTLA.Action) : Target xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .keep ih

end GuardedRegroup

namespace NestedExample
open GuardedRegroup
open SpockIR (i64min i64max)

def inside := guardedAt 115 225 (.add 1 1) [choice children]

def changes (test : TypedTLA.Expr) (bs : List TypedTLA.Action) : List Site :=
  [([inside],[.req test (.any [.any bs])]),
   ([choice [inside]],[.any [.req test (.any bs)]])]

/-- First regroup the children. Then wrap the guard itself, keeping
the inner source group but restoring the original typed children. -/
theorem grouped_guard (test : TypedTLA.Expr) (bs : List TypedTLA.Action)
    {d : Nat} (room : 8 ≤ d) :
    let base : Site := (steps,[.req test (.any bs)])
    ∀ z ∈ base :: changes test bs, Grouped d base z := by
  have shifts {j : Nat} (fit : 4 ≤ j) : GuardedRegroup.Forest j children children :=
    .leaf (Regroup.shift 158 1 (-1) fit)
      (.leaf (Regroup.shift 178 1 (-2) fit) (.leaf (Regroup.shift 198 1 (-1) fit) .nil))
  obtain ⟨k,rfl⟩ : ∃ k, d = k+4 := ⟨d-4,by omega⟩
  have nested {j : Nat} (fit : 4 ≤ j) : GuardedRegroup.Forest (j+3) steps [inside] :=
    .guard 115 225 (.add 1 1) (by change 4 ≤ j+2; omega) (shifts fit).wrap .nil
  intro base z hz
  simp only [base,changes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨.guard 115 225 (.add 1 1) (by change 4 ≤ k+3; omega)
      (shifts (j := k+2) (by omega)) .nil,GuardedRegroup.Target.refl _⟩
  · exact ⟨nested (j := k+1) (by omega),.guard test (GuardedRegroup.Target.refl bs).wrap .nil⟩
  · exact ⟨(nested (j := k) (by omega)).wrap,(GuardedRegroup.Target.refl _).wrap⟩

/-- The accepted guard is enabled at -1, disabled at equality and
fails its addition at the maximum. Every edit retains all three outcomes. -/
theorem guarded_history (req : InputFile := .demo) :
    ∃ src t as test bs, Valid (nestedFor req) req.key src ∧ accept (nestedFor req) req.key = .ok t ∧
      t.model.M.next = .any as ∧ as[0]? = some (.req test (.any bs)) ∧
      let zs := changes test bs
      let states := (steps,as) :: zs.map (rebuild (splice steps 0 1) (splice as 0 1))
      let see := observe src.layout t.model.M.cfg 15
      replay [] 0 0 1 1 (steps,as) zs = some states ∧
      (∀ n, FiniteEdits.Stable (see n) (steps,[.req test (.any bs)]) zs ∧
        ∀ state ∈ states, Preserved src t n state) ∧
      evalM t.model.M.cfg .empty (targetEnv 0) test = .ok (.bool false) ∧
      evalM t.model.M.cfg .empty (targetEnv i64max) test = .err ∧
      ∀ z ∈ zs,
        see (-1) z = (([-2,-3,-2].map (row "n"),false),([.int (-2),.int (-3),.int (-2)],false)) ∧
        see 0 z = (([],false),([],false)) ∧ see i64max z = (([],true),([],true)) ∧
        see (i64min+1) z = (([i64min,i64min].map (row "n"),true),([.int i64min,.int i64min],true)) := by
  obtain ⟨src,t,as,test,bs,v,ok,next,slot,g,_,off,fail,_,_,_,enabled,disabled,failed,_⟩ :=
    control req
  have shape := CheckedBranches.guard (w := fun _ => 1) 115 225 (.add 1 1)
    (.leaf (.shift 158 (-1)) (.leaf (.shift 178 (-2)) (.leaf (.shift 198 (-1)) .nil))) .nil
  obtain ⟨u,ts,_,corr,ret,_,cuts⟩ := guarded_step (es := steps) shape v .here
  obtain ⟨_,_,_,_,_,_,_,got,_⟩ := corr
  have unique := Except.ok.inj (got.symm.trans ok)
  subst u
  have arms := TypedTLA.Action.any.inj (ret.symm.trans next)
  subst ts
  obtain ⟨d,k,xs,ys,p,q,l,r,fuel,le,_,many⟩ := cuts 0 1
  have found : locate sourceFrame 0 1 steps [] = some (steps,splice steps 0 1) := rfl
  have target : locate targetFrame 0 1 as [] =
      some ([.req test (.any bs)],splice as 0 1) := by
    cases as with
    | nil => contradiction
    | cons a tail =>
      have eq : a = .req test (.any bs) := Option.some.inj slot
      subst a
      rfl
  obtain ⟨ex,ep⟩ := Prod.mk.inj (Option.some.inj (l.symm.trans found))
  obtain ⟨ey,eq⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans target))
  subst xs p ys q
  have depth : d = 15 := fuel
  have start : k = 0 := by omega
  subst d k
  obtain ⟨trace,each⟩ := many _ _ (grouped_guard test bs (by decide))
  have seen {n ns err} (hit : Sees src.layout t.model.M.cfg test bs n 0 3 ns err) :
      observe src.layout t.model.M.cfg 15 n (steps,[.req test (.any bs)]) =
        ((ns.map (row "n"),err),(ns.map Val.int,err)) := by
    obtain ⟨raw,run⟩ := hit
    change action src.layout true 15 (receiver "n" n) (guardedAt 115 225 (.add 1 1) children) =
      (ns.map (row "n"),err) at raw
    have len : bs.length = 3 := g.children.cuts.1
    unfold runTarget at run
    rw [List.drop_zero,List.take_of_length_le (by omega)] at run
    open Pipeline.SymEval in
      simp only [observe,steps,segment,List.foldr_cons,List.foldr_nil,raw,combine,
        evalActionsM_cons,evalActionsM_nil,run,List.append_nil,Bool.or_false]
  have raw : (bounded (nestedFor req) req.key).map (fun s => runSource s.layout (i64min+1) 0 3) =
      some ([i64min,i64min].map (row "n"),true) := by
    rw [nestedFor,bounded_at]
    decide +kernel
  rw [bounded_iff.mpr v,Option.map_some] at raw
  have mixed : Sees src.layout t.model.M.cfg test bs (i64min+1) 0 3 [i64min,i64min] true := by
    have agree : Same "n" (runSource src.layout (i64min+1) 0 3)
        (runTarget t.model.M.cfg test bs (i64min+1) 0 3) := g.slice 225 (i64min+1) 0 3
    have hit := Option.some.inj raw
    refine ⟨hit,?_⟩
    obtain ⟨ms,rows,vals,flag⟩ := agree
    rw [hit] at rows flag
    have ordered : [i64min,i64min] = ms :=
      (List.map_inj_right (f := row "n") (by simp [row])).mp rows
    exact Prod.ext (ordered.symm ▸ vals) flag.symm
  refine ⟨src,t,as,test,bs,v,ok,next,slot,trace,fun n => ⟨(each n).1,(each n).2.2⟩,
    off,fail,fun z hz => ?_⟩
  exact ⟨((each (-1)).2.1 z hz).1.trans (seen enabled),
    ((each 0).2.1 z hz).1.trans (seen disabled),
    ((each i64max).2.1 z hz).1.trans (seen failed),
    ((each (i64min+1)).2.1 z hz).1.trans (seen mixed)⟩

def light := [guardedAt 115 225 (.add 1 1) [result 158 7]]

/-- A single wrapper leaves enough depth for the literal child but
starves the test at equality. In the second example the test succeeds
at both depths, but the shifted children need the eighth level. -/
theorem depth_controls (req : InputFile := .demo) :
    ∃ src, Valid (nestedFor req) req.key src ∧
      segment src.layout 0 light 5 = ([],false) ∧
      segment src.layout 0 [choice light] 5 = ([],true) ∧
      segment src.layout 0 [choice light] 6 = ([],false) ∧
      segment src.layout (-1) steps 7 = ([-2,-3,-2].map (row "n"),false) ∧
      segment src.layout (-1) [choice [inside]] 7 = ([],true) ∧
      segment src.layout (-1) [choice [inside]] 8 = ([-2,-3,-2].map (row "n"),false) ∧
      ∀ cfg test bs, let base : Site := (steps,[.req test (.any bs)])
        (∀ n, FiniteEdits.Stable (observe src.layout cfg 8 n) base (changes test bs)) ∧
        ¬ FiniteEdits.Stable (observe src.layout cfg 7 (-1)) base (changes test bs) := by
  have parts : (bounded (nestedFor req) req.key).map (fun s =>
      [segment s.layout 0 light 5,segment s.layout 0 [choice light] 5,
       segment s.layout 0 [choice light] 6,segment s.layout (-1) steps 7,
       segment s.layout (-1) [choice [inside]] 7,segment s.layout (-1) [choice [inside]] 8]) =
      some [([],false),([],true),([],false),([-2,-3,-2].map (row "n"),false),
        ([],true),([-2,-3,-2].map (row "n"),false)] := by
    rw [nestedFor,bounded_at]
    decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  simp only [List.cons.injEq] at hits
  obtain ⟨off,starved,restored,orig,shallow,enough,_⟩ := hits
  refine ⟨src,bounded_iff.mp bound,off,starved,restored,orig,shallow,enough,fun cfg test bs =>
    ⟨fun n => GuardedRegroup.stable (grouped_guard test bs (by decide)) src.layout cfg n,?_⟩⟩
  intro h
  have eq := congrArg Prod.fst
    (h.at_stage (z := ([choice [inside]],[.any [.req test (.any bs)]])) (by simp [changes]))
  change segment src.layout (-1) [choice [inside]] 7 = segment src.layout (-1) steps 7 at eq
  simp [shallow,orig] at eq
end NestedExample
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
