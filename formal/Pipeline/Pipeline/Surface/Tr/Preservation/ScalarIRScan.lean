import Pipeline.Surface.Tr.Preservation.ScalarIRFirst

/-! # Experimental #249, executable first named violation

The regression harness uses these endpoint evaluators and the same
range/drop/find? scan as the theorems. Each nonempty prefix is checked
independently, so a later bad edge cannot erase an earlier witness.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open Pipeline.Witness (replayNamedInvC)
open ScalarDemo.Export (state)
open Dump

variable {f : FileSites} {k : Int} {src : Source} {t : TFull} {tr pre : List Val}

namespace Scan

/-- Follow chronological destination labels after reset. -/
private def sourceWalk (src : Source) (start : Record) (labels : List Val) : Option Record := Id.run do
  let mut r := start
  for label in labels do
    let .int n := label | return none
    let dst := row "n" n
    unless (expansion (successors src r)).any (·.contains dst) &&
        predicate src.layout src.constraint dst == some true do return none
    r := dst
  return some r

def sourceEndpoint (src : Source) (tr : List Val) : Option Record := Id.run do
  let .int 0 :: labels := tr.reverse | return none
  let r := row "n" 0
  unless (expansion (initial src)).any (·.contains r) &&
      predicate src.layout src.constraint r == some true do return none
  return sourceWalk src r labels

def sourceHit (src : Source) (tr : List Val) (i : Nat) : Bool :=
  i == 0 && (sourceEndpoint src tr).any fun r => predicate src.layout src.invariant r == some false

private def irWalk (c : SpockIR.Ctx) (start : Int) (labels : List Val) : Option Int := Id.run do
  let mut n := start
  for label in labels do
    let .int j := label | return none
    let .ok ys := c.successors (state n) | return none
    unless ys.any (fun y => decide (y = state j)) &&
        (c.inModel (state n) (state j)).toOption == some true do return none
    n := j
  return some n

def irEndpoint (c : SpockIR.Ctx) (tr : List Val) : Option Int := Id.run do
  let .int 0 :: labels := tr.reverse | return none
  let .ok xs := c.initStates | return none
  unless xs.any (fun x => decide (x = state 0)) &&
      (c.stateIn (state 0)).toOption == some true do return none
  return irWalk c 0 labels

def irHit (c : SpockIR.Ctx) (p : List Val) : Bool :=
  (irEndpoint c p).any fun n => (c.predicate 1 (state n)).toOption == some false

def scan (tr : List Val) (hit : List Val → Bool) : Option (List Val) :=
  let visits := (List.range tr.length).map fun i => tr.drop (tr.length - (i+1))
  visits.find? hit

/-- Shared induction over the two executable loops. A successful
iteration consumes exactly one integer destination and checks its edge. -/
private theorem steps {A B : Type} (go : A → List Val → Option A)
    (encode : A → B) (dst : Int → A) (allow : B → B → Prop)
    (nil : ∀ a, go a [] = some a)
    (cons : ∀ a x xs y, go a (x :: xs) = some y ↔
      ∃ j, x = .int j ∧ allow (encode a) (encode (dst j)) ∧ go (dst j) xs = some y)
    (a : A) (ls : List Val) (s : B) :
    (∃ y, go a ls = some y ∧ encode y = s) ↔
      Composed.Prog.Steps (fun r x d => allow r d ∧ ∃ j, x = .int j ∧ d = encode (dst j))
        (encode a) ls s := by
  induction ls generalizing a with
  | nil =>
    simp only [nil,Option.some.injEq]
    constructor
    · rintro ⟨_,rfl,rfl⟩
      exact .refl _
    · intro h
      cases h
      exact ⟨_,rfl,rfl⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨y,h,eq⟩
      obtain ⟨j,rfl,accepted,more⟩ := (cons _ _ _ _).mp h
      exact .step ⟨accepted,j,rfl,rfl⟩ ((ih _).mp ⟨y,more,eq⟩)
    · intro h
      cases h with
      | step edge rest =>
        obtain ⟨accepted,j,rfl,rfl⟩ := edge
        obtain ⟨y,more,eq⟩ := (ih _).mpr rest
        exact ⟨y,(cons _ _ _ _).mpr ⟨j,rfl,accepted,more⟩,eq⟩

private theorem source_steps (r : Record) (ls : List Val) (s : Record) :
    sourceWalk src r ls = some s ↔ Composed.Prog.Steps (sourceLine src) r ls s := by
  apply Iff.trans (show sourceWalk src r ls = some s ↔
    ∃ y, sourceWalk src r ls = some y ∧ id y = s by simp)
  apply steps (sourceWalk src) id (row "n") (fun a => ScalarDemo.admitted src (successors src a))
    (fun _ => rfl)
  intro a x xs y
  cases x with
  | int n =>
    simp only [Val.int.injEq,id_eq,exists_eq_left']
    simp only [sourceWalk,List.forIn_cons]
    split
    · rename_i h
      have permit : ScalarDemo.admitted src (successors src a) (row "n" n) := by
        simpa [ScalarDemo.admitted,Option.any_eq_true,List.contains_iff_mem] using h
      rw [and_iff_right permit]
      rfl
    · rename_i h
      have reject : ¬ ScalarDemo.admitted src (successors src a) (row "n" n) := by
        simpa [ScalarDemo.admitted,Option.any_eq_true,List.contains_iff_mem] using h
      rw [iff_false_intro reject,false_and,iff_false]
      exact nofun
  | _ => simp only [reduceCtorEq,false_and,exists_const,iff_false]; exact nofun

private theorem option_ok {E A : Type} {x : Except E A} {a : A} :
    x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]

private theorem ir_steps (c : SpockIR.Ctx) (n : Int) (ls : List Val) (s : SpockIR.Val) :
    (∃ j, irWalk c n ls = some j ∧ state j = s) ↔ Composed.Prog.Steps (irLine c) (state n) ls s := by
  have line : irLine c = fun r x d =>
      ((∃ ys, c.successors r = .ok ys ∧ d ∈ ys) ∧ c.inModel r d = .ok true) ∧
        ∃ j, x = .int j ∧ d = state j := by funext r x d; simp [irLine,and_assoc]
  rw [line]
  apply steps (irWalk c) state id
    (fun a d => (∃ ys, c.successors a = .ok ys ∧ d ∈ ys) ∧ c.inModel a d = .ok true)
    (fun _ => rfl)
  intro a x xs y
  cases x with
  | int j =>
    simp only [Val.int.injEq,id_eq,exists_eq_left']
    simp only [irWalk,List.forIn_cons]
    cases c.successors (state a) with
    | error _ => simp
    | ok ys =>
      simp only [Except.ok.injEq,exists_eq_left']
      split
      · rename_i h
        simp [option_ok] at h
        rw [and_iff_right h]
        rfl
      · rename_i h
        have no : ¬ (state j ∈ ys ∧ c.inModel (state a) (state j) = .ok true) := by
          simpa [option_ok] using h
        rw [iff_false_intro no,false_and,iff_false]
        exact nofun
  | _ => simp only [reduceCtorEq,false_and,exists_const,iff_false]; exact nofun

/-- Test the actual reset, every complete admitted expansion and the
named predicate, including rejection of non-integer labels. -/
theorem source_hit (src : Source) (tr : List Val) :
    sourceHit src tr 0 = true ↔
      SourceEnd src tr (fun r => predicate src.layout src.invariant r = some false) := by
  unfold sourceHit sourceEndpoint SourceEnd
  split
  · rename_i ls eq
    rw [eq]
    simp only [Id.run]
    split
    · rename_i h
      have start : ScalarDemo.admitted src (initial src) (row "n" 0) := by
        simpa [ScalarDemo.admitted,Option.any_eq_true,List.contains_iff_mem] using h
      simp [start,pure,Option.any_eq_true,source_steps]
    · rename_i h
      have no : ¬ ScalarDemo.admitted src (initial src) (row "n" 0) := by
        simpa [ScalarDemo.admitted,Option.any_eq_true,List.contains_iff_mem] using h
      simp [no,pure]
  · rename_i no
    simp only [show ∀ l, (tr.reverse = Val.int 0 :: l) ↔ False from fun l => iff_false_intro (no l),
      false_and,exists_false,and_false,iff_false]
    exact nofun

theorem ir_hit (c : SpockIR.Ctx) (tr : List Val) :
    irHit c tr = true ↔ IREnd c tr (fun s => c.predicate 1 s = .ok false) := by
  unfold irHit irEndpoint IREnd
  split
  · rename_i ls eq
    rw [eq]
    cases c.initStates with
    | error _ => simp [Id.run,pure]
    | ok xs =>
      simp only [Except.ok.injEq,exists_eq_left']
      split
      · rename_i h
        simp [option_ok] at h
        simp [h,Id.run,pure,Option.any_eq_true,option_ok,← ir_steps]
        constructor
        · rintro ⟨j,path,bad⟩
          exact ⟨_,⟨j,path,rfl⟩,bad⟩
        · rintro ⟨_,⟨j,path,rfl⟩,bad⟩
          exact ⟨j,path,bad⟩
      · rename_i h
        have no : ¬ (state 0 ∈ xs ∧ c.stateIn (state 0) = .ok true) := by
          simpa [option_ok] using h
        simp only [iff_false_intro no,false_and,iff_false]
        exact nofun
  · rename_i no
    simp only [show ∀ l, (tr.reverse = Val.int 0 :: l) ↔ False from fun l => iff_false_intro (no l),
      false_and,exists_false,and_false,iff_false]
    exact nofun

/-- A nonempty chronological prefix, possibly the whole input. -/
def Visit (tr pre : List Val) : Prop := pre ≠ [] ∧ ∃ newer, tr = newer ++ pre

private def atIndex (tr : List Val) (i : Nat) := tr.drop (tr.length - (i+1))

private theorem visit_at {i : Nat} (h : i < tr.length) :
    Visit tr (atIndex tr i) ∧ (atIndex tr i).length = i+1 := by
  have len : (atIndex tr i).length = i+1 := by simp only [atIndex,List.length_drop]; omega
  exact ⟨⟨List.length_pos_iff.mp (by omega),_,(List.take_append_drop _ _).symm⟩,len⟩

private theorem visit_index (h : Visit tr pre) :
    ∃ i, i < tr.length ∧ atIndex tr i = pre := by
  obtain ⟨ne,newer,rfl⟩ := h
  have len := List.length_pos_iff.mpr ne
  refine ⟨pre.length-1,by rw [List.length_append]; omega,?_⟩
  unfold atIndex
  rw [List.length_append,show newer.length + pre.length - (pre.length-1+1) = newer.length by omega,
    List.drop_left]

private theorem before_index (hit : Visit tr pre) (P : List Val → Prop) :
    BeforeEnd pre P ↔ ∀ j, j+1 < pre.length → P (atIndex tr j) := by
  constructor
  · intro before j h
    obtain ⟨_,newer,rfl⟩ := hit
    have len := (visit_at (tr := pre) (i := j) (by omega)).2
    have eq : atIndex (newer ++ pre) j = atIndex pre j := by
      unfold atIndex
      rw [List.length_append,show newer.length + pre.length - (j+1) =
        newer.length + (pre.length - (j+1)) by omega,← List.drop_drop,List.drop_left]
    rw [eq]
    obtain ⟨ne,ls,cut⟩ := (visit_at (tr := pre) (i := j) (by omega)).1
    refine before ls _ cut ?_ ne
    rintro rfl
    have size := congrArg List.length cut
    simp only [List.nil_append] at size
    omega
  · intro earlier newer earlierTr eq more ne
    obtain ⟨_,ls,split⟩ := hit
    obtain ⟨j,lt,rfl⟩ := visit_index (tr := tr) (pre := earlierTr)
      ⟨ne,ls ++ newer,by rw [split,eq,List.append_assoc]⟩
    apply earlier
    have len := (visit_at lt).2
    have size := congrArg List.length eq
    rw [List.length_append] at size
    have := List.length_pos_iff.mpr more
    omega

/-- The range index counts earlier visits, even through a self-loop. -/
theorem scan_some (hit : List Val → Bool) :
    scan tr hit = some pre ↔ Visit tr pre ∧ hit pre = true ∧
      BeforeEnd pre (fun p => hit p ≠ true) := by
  change ((List.range tr.length).map (atIndex tr)).find? hit = some pre ↔ _
  rw [List.find?_map,Option.map_eq_some_iff]
  simp only [List.find?_range_eq_some,List.mem_range,Function.comp_apply,Bool.not_eq_true']
  constructor
  · rintro ⟨i,⟨yes,lt,first⟩,rfl⟩
    obtain ⟨visit,len⟩ := visit_at lt
    refine ⟨visit,yes,(before_index visit _).mpr ?_⟩
    intro j small
    simpa using first j (by omega)
  · rintro ⟨visit,yes,first⟩
    obtain ⟨i,lt,rfl⟩ := visit_index visit
    refine ⟨i,⟨yes,lt,?_⟩,rfl⟩
    intro j small
    have len := (visit_at lt).2
    simpa using (before_index visit _).mp first j (by omega)

theorem scan_none (hit : List Val → Bool) :
    scan tr hit = none ↔ ∀ pre, Visit tr pre → hit pre ≠ true := by
  change ((List.range tr.length).map (atIndex tr)).find? hit = none ↔ _
  rw [List.find?_map,Option.map_eq_none_iff,List.find?_range_eq_none]
  constructor
  · intro no p v
    obtain ⟨i,lt,rfl⟩ := visit_index v
    simpa using no i lt
  · intro no i lt
    simpa using no _ (visit_at lt).1

/-- Replay at index zero selects exactly the first violation with
successful, invariant-safe earlier origins. No endpoint expansion
is required by the replay test. -/
theorem typed_first (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) :
    scan tr (fun p => replayNamedInvC t.model.M p 0) = some pre ↔
      Visit tr pre ∧ typedPrefixes t.model.M pre ∧ replayNamedInvC t.model.M pre 0 = true := by
  rw [scan_some]
  constructor
  · rintro ⟨visit,bad,earlier⟩
    obtain ⟨u,accepted,_,_,_,_,_,_,check⟩ := named_iff v
    obtain rfl : t = u := Except.ok.inj (ok.symm.trans accepted)
    have iffIR (p) : replayNamedInvC t.model.M p 0 = true ↔
        IREnd (Unary.run k) p (fun s => (Unary.run k).predicate 1 s = .ok false) :=
      (check p 0).1.trans ((and_iff_right rfl).trans (named_results v ok p false).2)
    have before := earlier_safe v ((iffIR pre).mp bad)
      (fun a b e m n h => earlier a b e m n ((iffIR b).mpr h))
    obtain ⟨typed,ir⟩ := prefix_iff v ok pre
    exact ⟨visit,typed.mp (ir.mpr before),bad⟩
  · rintro ⟨visit,before,bad⟩
    refine ⟨visit,bad,?_⟩
    intro a b e m n
    obtain ⟨_,_,s,head,⟨p,inv,holds⟩,_⟩ := before a b e m n
    simp [replayNamedInvC,head,inv,holds]

/-- The actual three scans in checkFirst. Validity supplies the
accepted model and matching IR. Equality is on entire lists, even
when two visits have equal endpoint values. -/
theorem agreement (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
      Pipeline.Lowering.checkLowering (Unary.run k) t.model.M = true ∧
      ∀ tr : List Val,
        let source := scan tr (fun p => sourceHit src p 0)
        let typed := scan tr (fun p => replayNamedInvC t.model.M p 0)
        let ir := scan tr (irHit (Unary.run k))
        source = typed ∧ typed = ir ∧
        (∀ pre, typed = some pre ↔ Visit tr pre ∧
          (sourcePrefixes src pre ∧
            SourceEnd src pre (fun r => predicate src.layout src.invariant r = some false)) ∧
          (typedPrefixes t.model.M pre ∧ replayNamedInvC t.model.M pre 0 = true) ∧
          (irPrefixes (Unary.run k) pre ∧ IREnd (Unary.run k) pre
            (fun s => (Unary.run k).predicate 1 s = .ok false))) ∧
        (typed = none ↔ ∀ pre, Visit tr pre →
          ¬ SourceEnd src pre (fun r => predicate src.layout src.invariant r = some false) ∧
          replayNamedInvC t.model.M pre 0 = false ∧
          ¬ IREnd (Unary.run k) pre (fun s => (Unary.run k).predicate 1 s = .ok false)) := by
  obtain ⟨t,ok,_,name,_,pass,_,_,check⟩ := named_iff v
  have source_eq (p) : replayNamedInvC t.model.M p 0 = true ↔
      SourceEnd src p (fun r => predicate src.layout src.invariant r = some false) :=
    (check p 0).1.trans (and_iff_right rfl)
  refine ⟨t,ok,name,pass,?_⟩
  intro tr source typed ir
  refine ⟨congrArg (scan tr) ?_,congrArg (scan tr) ?_,?_,?_⟩
  · funext p
    exact Bool.eq_iff_iff.mpr ((source_hit src p).trans (source_eq p).symm)
  · funext p
    exact Bool.eq_iff_iff.mpr ((source_eq p).trans
      ((named_results v ok p false).2.trans (ir_hit _ p).symm))
  · intro pre
    obtain ⟨st,si⟩ := first_named_iff v ok pre
    unfold typed
    rw [typed_first v ok]
    exact ⟨fun ⟨visit,h⟩ => ⟨visit,st.mpr h,h,si.mp (st.mpr h)⟩,fun h => ⟨h.1,h.2.2.1⟩⟩
  · unfold typed
    rw [scan_none]
    constructor
    · intro no p visit
      have miss := no p visit
      have absent := mt (source_eq p).mpr miss
      exact ⟨absent,Bool.eq_false_iff.mpr miss,mt (named_results v ok p false).2.mpr absent⟩
    · intro no p visit
      exact Bool.eq_false_iff.mp (no p visit).2.1

/-- On an admitted path, a miss gives positive invariant evaluations
at every visit. Expansion is guaranteed only at traversed origins.
An invalid list can also return none, without this conclusion. -/
theorem none_on_path (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (path : SourceEnd src tr (fun _ => True)) :
    scan tr (fun p => replayNamedInvC t.model.M p 0) = none ↔
      sourcePrefixes src tr ∧ typedPrefixes t.model.M tr ∧ irPrefixes (Unary.run k) tr ∧
      SourceEnd src tr (fun r => predicate src.layout src.invariant r = some true) ∧
      CheckedEnd t.model.M tr (fun s => ∃ p, t.model.M.invs[0]? = some p ∧
        t.model.M.ev (Pipeline.Model.env s) p = .ok (.bool true)) ∧
      IREnd (Unary.run k) tr (fun s => (Unary.run k).predicate 1 s = .ok true) := by
  obtain ⟨u,accepted,_,_,all⟩ := agreement v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans accepted)
  constructor
  · intro miss
    have no := (all tr).2.2.2.mp miss
    have ip := (end_iff v tr _ (fun _ => True) (fun _ => Iff.rfl)).mp path
    have before := earlier_safe v ip (fun a b e _ ne => (no b ⟨ne,a,e⟩).2.2)
    obtain ⟨checked,ir⟩ := prefix_iff v ok tr
    have earlier := ir.mpr before
    obtain ⟨reset,ls,s,rev,steps,_⟩ := ip
    have hit := (finite_ir v s).mpr ⟨tr,reset,ls,s,rev,steps,rfl⟩
    obtain ⟨n,rfl,_⟩ := ir_reflect v hit
    have ne : tr ≠ [] := by rintro rfl; cases rev
    have low : n < 2 := by
      apply Classical.byContradiction
      intro high
      exact (no tr ⟨ne,[],rfl⟩).2.2 ⟨reset,ls,_,rev,steps,by simp [Unary.predicate,high]⟩
    obtain ⟨typed,lower⟩ := named_results v ok tr true
    have holds := lower.mpr ⟨reset,ls,_,rev,steps,by simp [Unary.predicate,low]⟩
    exact ⟨earlier,checked.mp earlier,before,holds,typed.mp holds,lower.mp holds⟩
  · rintro ⟨_,before,_,_,last,_⟩
    rw [scan_none]
    rintro p ⟨ne,newer,e⟩
    by_cases more : newer = []
    · subst newer
      obtain rfl : tr = p := e
      obtain ⟨_,_,s,head,q,inv,holds⟩ := last
      simp [replayNamedInvC,head,inv,holds]
    · obtain ⟨_,_,s,head,⟨q,inv,holds⟩,_⟩ := before newer p e more ne
      simp [replayNamedInvC,head,inv,holds]

end Scan
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
