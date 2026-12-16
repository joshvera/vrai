import Pipeline.Surface.Tr.Preservation.ChoicePlan
import Pipeline.Surface.Tr.Preservation.ForestBudget

/-! # Experimental F0019 / #249, from valid forests to ordered action events

Use the same reverse writes for the front-end traversal and the arm proof.
Each nested choice closes at least two bytes before its parent. The fixed
outer endpoint therefore pays for translation without a separate fuel test.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.ChoiceOutcomes
open _root_.Surface TypedTLA ChoiceList
open ChoiceBridge (Plan)
open GuardedChoiceEvents (LabelTree Event layers)

theorem Forest.plan {es f D K} (forest : Forest es f D K) {outer : Span} {lo : Nat}
    (ranges : OrderedIn outer lo es) :
    ∃ ps, CheckedBranches (fun _ => 1) es ps f ∧ Plan es ps f outer.hi := by
  induction forest generalizing outer lo with
  | nil => exact ⟨[],.nil,.nil⟩
  | lit p b fit _ ih =>
    obtain ⟨ps,checked,tail⟩ := ih ranges.cons.2.2.2
    exact ⟨ps ++ returned p,.leaf (.lit p b) checked,
      (Plan.literal p (p+10) ⟨p+7,p+8⟩ b fit).append tail⟩
  | shift p q fit _ ih =>
    obtain ⟨ps,checked,tail⟩ := ih ranges.cons.2.2.2
    exact ⟨ps ++ marksAt (fun _ => 1) (.shift p q),.leaf (.shift p q) checked,
      (Plan.shift p (p+19+1) (p+7) ⟨p+16,p+17+1⟩ ⟨p+7,p+17+1⟩ q fit).append tail⟩
  | @guarded cs es g f dc kc d k p r q b offset bound ne _ _ inner rest =>
    obtain ⟨_,_,room,next⟩ := ranges.cons
    have close : r+1 < outer.hi := room
    let c := Limit.add q b
    have inside := choice_ranges (es := cs) (p := ⟨p+c.width+1,r⟩)
      (ranges.block (b := ⟨p,r+1⟩) (ss := [.require (c.term p) ⟨p+1,p+c.width⟩])
        (e := anyAt ⟨p+c.width+1,r⟩ cs) (.head _)).1
    obtain ⟨qs,left,child⟩ := inner inside
    obtain ⟨ps,right,tail⟩ := rest next
    refine ⟨ps ++ (qs ++ c.marks p),?_,?_⟩
    · have eq : (fun n => gate n q b (g n) ++ f n) =
          (fun n => (Limit.add q b).choose n (g n) ++ f n) := by
        funext n
        by_cases fit : i64 (n+q) = true <;> by_cases lt : n+q < b <;>
          simp [gate, Limit.choose, Limit.status, Limit.sum, Gated.select, fit, lt]
      rw [eq]
      exact .guard p r (.add q b) left right
    · exact (Plan.guard (d := outer.hi) (p+7) ⟨p+16,p+17+19⟩ ⟨p+7,p+17+19⟩
        ⟨p+39,p+40⟩ ⟨p+7,p+40⟩ ⟨p+1,p+c.width⟩ ⟨p+c.width+1,r⟩ ⟨p,r+1⟩
        q b offset bound ne close child).append tail

/-- No table, fuel or translation premise. The selected receiver, its
checked state and one translated action work at every checked input.
The common list records each error before either side folds its events. -/
theorem translate_preserves_of_forest {req : InputFile} {es f D K} {src : Source}
    (forest : Forest es f D K) (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ (last : Check.St) (id : Nat) (a : ChoiceBridge.Step) (tree : LabelTree),
      Front.run (graphAt req [] (choice es)) req.key = .ok last ∧ last.stateTy = some (.def_ id) ∧
      stepActOf last .int src.next.resolved ChoiceBridge.env true = .ok a ∧
      a.a = .any tree.arms ∧ 2 * tree.height ≤ 230 ∧
      ∀ (cfg : Cfg), cfg.ints = .checked64 → ∀ (n : Int) (below : Nat → List Action → List Event)
        (k depth : Nat), tree.height ≤ k → 2 * tree.height ≤ depth →
        let events := layers cfg (Model.env (.int n)) below (k+1) depth tree.arms
        let result := evalActionM cfg (Model.env (.int n)) a.a
        tree.labels n = f n ∧ sourceEvents src.layout n 15 es = (f n).map Order.raw ∧
        events = (f n).map Order.typed ∧ GuardedChoiceEvents.collect events = result ∧
        Same "n" (successors src (row "n" n)) result := by
  have ne : es ≠ [] := by
    intro empty
    subst es
    have pos := (Flat.Forest.fits .nil v).1
    exact Nat.not_succ_le_zero 0 pos
  have located := (header_ranges v.2.1 (f := sourceAt req (implementation [] (choice es))) rfl).1
    (stepHeader [] (choice es)) (.tail _ (.head _))
  have ranges := choice_ranges (es := es) (p := ⟨114,230⟩)
    (located.tail (stmts := []) (b := ⟨112,233⟩) rfl)
  obtain ⟨ps,checked,plan⟩ := forest.plan ranges
  obtain ⟨last,id,front,state,layout,recorded,_⟩ := (checked_traversal checked v).front v
  have decl := next_decl (ss := []) (e := choice es) v
  have path := (Witness.select_methods (i := implementation [] (choice es)) (template v)).roles.next.path
  have eq : ChoiceBridge.context src.next last = Capture.stepCx last := by
    unfold ChoiceBridge.context
    rw [decl,path] <;> rfl
  have recv : src.next.decl.selfParam.isSome = true := by rw [decl] <;> rfl
  have shape : src.next.decl.body = .mk [] (.mk (.any [] (.arms es)) ⟨114,230⟩) ⟨112,233⟩ := by
    rw [decl] <;> rfl
  obtain ⟨a,tree,hit,body,height,labels,observe⟩ :=
    plan.preserves (s := src.next) (id := id) (st := last) ne (by decide) recv shape
      (by rw [eq]; exact layout) (by rw [eq]; exact recorded.1)
  refine ⟨last,id,a,tree,front,state,hit,body,height,?_⟩
  intro cfg mode n below k depth enough deep
  obtain ⟨ordered,fold,result⟩ := observe cfg mode n below k depth enough deep
  obtain ⟨source,rows⟩ := checked_raw checked v n
  refine ⟨labels n,source,ordered,fold,?_⟩
  rw [rows,result]
  exact ⟨(f n).filter i64,rfl,rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.ChoiceOutcomes
