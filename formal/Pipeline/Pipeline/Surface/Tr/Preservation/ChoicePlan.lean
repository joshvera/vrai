import Pipeline.Surface.Tr.Preservation.ChoiceBridge

/-! # Experimental F0019 / #249, deriving guarded arms from checker writes

A plan indexes source syntax by reverse checker writes, forward mathematical
labels and an upper bound on twice the guard height. It mentions no checker
state, translated actions or evaluator. Empty lists are allowed as suffixes.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.ChoiceBridge
open _root_.Surface TypedTLA
open Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents

def addWrites (lo : Nat) (p a : Span) : TypeWrites :=
  [(a,.number),(p,.number),(⟨lo,lo+6⟩,.number),(⟨lo,lo+4⟩,.state)]

inductive Plan : List SExpr → TypeWrites → (Int → List Int) → Nat → Prop where
  | nil {d} : Plan [] [] (fun _ => []) d
  | literal {d} (l h : Nat) (p : Span) (v : Int) (fit : i64 v = true) :
      Plan [Witness.ret l h (lit v p)] [(⟨l,h⟩,.state),(p,.number)] (fun _ => [v]) d
  | shift {d} (l h lo : Nat) (p a : Span) (q : Int) (fit : i64 q = true) :
      Plan [Witness.ret l h (plus lo q p a)] ((⟨l,h⟩,.state) :: addWrites lo p a)
        (fun n => [n+q]) d
  | guard {cs ps f c d} (lo : Nat) (p a z t r i j : Span) (q b : Int)
      (offset : i64 q = true) (bound : i64 b = true) (ne : cs ≠ [])
      (room : c + 2 ≤ d) (child : Plan cs ps f c) :
      Plan [gatedArm (.mk (.binary .lt (plus lo q p a) (lit b z)) t) cs r i j]
        (ps ++ ((t,.flag) :: (z,.number) :: addWrites lo p a))
        (fun n => gate n q b (f n)) d
  | append {xs ys ps qs f g d} (left : Plan xs ps f d) (right : Plan ys qs g d) :
      Plan (xs ++ ys) (qs ++ ps) (fun n => f n ++ g n) d

variable {cx : Cx} {id d : Nat} {es : List SExpr} {ps : TypeWrites} {f : Int → List Int}

private theorem add_reads {lo p a} (reads : Mixed.Reads id cx (addWrites lo p a)) :
    AddSlots cx id lo p ∧ NumberAt cx a :=
  ⟨⟨reads _ (.tail _ (.tail _ (.tail _ (.head _)))),reads _ (.tail _ (.tail _ (.head _))),
    reads _ (.tail _ (.head _))⟩,reads _ (.head _)⟩

/-- Keep the empty case explicit. Omitting an empty suffix cannot change
the label function, including on inputs where the preceding arm fails. -/
theorem Plan.derive (plan : Plan es ps f d) (reads : Mixed.Reads id cx ps) :
    (es = [] ∧ ∀ n, f n = []) ∨
      ∃ tree, Arms cx id es tree ∧ tree.Fits ∧ 2 * tree.height ≤ d ∧
        ∀ n, tree.labels n = f n := by
  induction plan with
  | nil => exact .inl ⟨rfl, fun _ => rfl⟩
  | literal l h p v fit =>
    refine .inr ⟨.leaves [.literal v], .literal v (reads _ (.head _)) (reads _ (.tail _ (.head _))),
      ?_, Nat.zero_le _, fun _ => rfl⟩
    rw [LabelTree.Fits]
    exact List.forall_mem_singleton.mpr fit
  | shift l h lo p a q fit =>
    have slots := add_reads (lo := lo) (p := p) (a := a) (id := id) (cx := cx)
      (fun w m => reads w (.tail _ m))
    refine .inr ⟨.leaves [.shift q], .shift q (reads _ (.head _)) slots.1,
      ?_, Nat.zero_le _, fun _ => rfl⟩
    rw [LabelTree.Fits]
    exact List.forall_mem_singleton.mpr fit
  | guard lo p a z t r i j q b offset bound ne room _ ih =>
    obtain ⟨inside,test⟩ := List.forall_mem_append.mp reads
    rcases ih inside with ⟨empty,_⟩ | ⟨tree,form,fit,depth,labels⟩
    · exact (ne empty).elim
    have slots := add_reads (lo := lo) (p := p) (a := a) (id := id) (cx := cx)
      (fun w m => test w (.tail _ (.tail _ m)))
    refine .inr ⟨.guard q b tree, .guard q b slots.1 slots.2 (test _ (.tail _ (.head _))) form,
      ⟨offset,bound,fit⟩,?_,?_⟩
    · rw [LabelTree.height]
      omega
    · intro n
      rw [LabelTree.labels,labels]
  | append _ _ left right =>
    obtain ⟨later,earlier⟩ := List.forall_mem_append.mp reads
    rcases left earlier with ⟨rfl,empty⟩ | ⟨u,xs,fitU,hu,first⟩
    · simp only [empty,List.nil_append]
      exact right later
    rcases right later with ⟨rfl,empty⟩ | ⟨v,ys,fitV,hv,last⟩
    · simp only [empty,List.append_nil]
      exact .inr ⟨u,xs,fitU,hu,first⟩
    refine .inr ⟨.siblings u v,.siblings xs ys,⟨fitU,fitV⟩,?_,?_⟩
    · rw [LabelTree.height]
      omega
    · intro n
      rw [LabelTree.labels,first,last]

/-- A single production action for the entire input family. Use the
selected receiver layout and effective reads supplied by the front end. -/
theorem Plan.preserves {s : Binding} {st : Check.St} {sp outer}
    (plan : Plan es ps f d) (ne : es ≠ []) (budget : 12 + 5 * (d / 2) ≤ 997)
    (recv : s.decl.selfParam.isSome = true)
    (shape : s.decl.body = .mk [] (.mk (.any [] (.arms es)) sp) outer)
    (layout : Witness.Action.Layout id (context s st))
    (reads : Mixed.Reads id (context s st) ps) :
    ∃ (a : Step) (tree : LabelTree), stepActOf st .int s.resolved env true = .ok a ∧
      a.a = .any tree.arms ∧ 2 * tree.height ≤ d ∧ (∀ n, tree.labels n = f n) ∧
      ∀ (cfg : Cfg), cfg.ints = .checked64 → ∀ (n : Int) (below : Nat → List Action → List Event)
        (k depth : Nat), tree.height ≤ k → 2 * tree.height ≤ depth →
        let events := layers cfg (Model.env (.int n)) below (k+1) depth tree.arms
        let result := evalActionM cfg (Model.env (.int n)) a.a
        events = (f n).map mark ∧ collect events = result ∧
        result = (((f n).filter i64).map Val.int, (f n).any fun i => !i64 i) := by
  rcases plan.derive reads with ⟨empty,_⟩ | ⟨tree,form,fit,room,labels⟩
  · exact (ne empty).elim
  obtain ⟨a,hit,body,all⟩ := translate_preserves recv shape ⟨layout,rfl⟩ form (by omega) fit
  refine ⟨a,tree,hit,body,room,labels,?_⟩
  intro cfg mode n below k depth enough deep
  rw [← labels n]
  exact all cfg mode n below k depth enough deep

end Pipeline.Surface.Tr.Fragment.Preservation.ChoiceBridge
