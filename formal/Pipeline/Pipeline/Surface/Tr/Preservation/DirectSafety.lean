import Pipeline.Surface.Tr.Preservation.ScalarSafety
import Pipeline.Surface.Tr.Preservation.ChoiceShape

/-! # Experimental #249, direct scalar choices without a supplied traversal

These steps have no implicit let or local reads. Each nested choice may
mix returned literals, checked sums and further choices. Source validity
supplies all placement, arity and depth evidence.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface ChoiceList LocalTail
open Pipeline (SafeC)
open ScalarDemo (sourceReach)

namespace DirectSafety

/-- Same relative sites as the overflow arm in Origin. -/
def sumAt (p : Nat) (a b : Int) : SExpr :=
  Witness.ret p (p+33) (.mk (.binary .add
    (.mk (.int a) ⟨p+7,p+26⟩) (.mk (.int b) ⟨p+29,p+30⟩)) ⟨p+7,p+30⟩)

/-- Source shape only. In particular this does not certify that either
literal fits Int64 or that the addition succeeds. -/
inductive Leaf : SExpr → Prop where
  | lit (p : Nat) (n : Int) : Leaf (result p n)
  | add (p : Nat) (a b : Int) : Leaf (sumAt p a b)

abbrev Arms := ChoiceShape.Forest Leaf anyAt

variable {m d k j lo : Nat} {es : List SExpr} {p : Span} {s : Schema} {src : Source}

private def sumWrites (x : Nat) : TypeWrites :=
  [(⟨x,x+33⟩,.state),(⟨x+7,x+30⟩,.number),(⟨x+29,x+30⟩,.number),(⟨x+7,x+26⟩,.number)]

private theorem sum_arm (x : Nat) (a b : Int) (left : 115 ≤ x) (right : x+33 < 230) :
    ScopedArm [] m (d+3) (k+10) (sumAt x a b) ⟨sumWrites x,[]⟩ := by
  constructor
  · constructor <;> constructor <;>
      simp [sumAt,Witness.ret,Expr.sp,sumWrites,Syntax.Inside,Mixed.Distinct,
        List.pairwise_cons,Span.mk.injEq]
  · intro s h id st slots _
    rw [Check.stepBranchAt]
    exact Recording.operand_step (m+21) x (x+33)
      (.pair _ (.inl rfl) rfl (.lit a _) (.lit b _)) (by omega) slots
  · intro id cx Δ _ _ hits dispatch _
    refine .ret _ _ rfl (hits _ (.head _)) (.op _ true (.lit a ?_) (.lit b ?_) ?_ ?_)
    all_goals apply dispatch; unfold Syntax.Inside; dsimp [Expr.sp]; omega

private theorem lit_arm (x : Nat) (a : Int) (left : 115 ≤ x) (right : x+10 < 230) :
    ScopedArm [] m (d+2) (k+7) (result x a) ⟨returned x,[]⟩ := by
  refine ⟨⟨(localResult_fit x).1,by simp [Mixed.LocalRange]⟩,?_,?_⟩
  · intro s h id st slots _
    rw [Check.stepBranchAt]
    exact Recording.result_step (m+21) x a slots
  · intro id cx Δ _ _ hits dispatch _
    exact .ret _ _ rfl (hits _ (.head _)) (.lit a (dispatch _ (by
      unfold Syntax.Inside; dsimp; omega)))

private def alternatives (s : Schema) (method : Bool) (d : Nat) (ρ : Locals) (xs : List SExpr) :=
  xs.foldr (fun x acc => combine (action s method d ρ x) acc) ([],false)

/-- Leaf obligations for direct choices. The forest supplies placement and
the lower bounds from source validity, independently of the leaf grammar. -/
structure Closed (e : SExpr) : Prop where
  arm : ∀ {m d k : Nat}, 115 ≤ e.sp.lo → e.sp.hi < 230 → 4 ≤ d → 10 ≤ k →
    ∃ ps, ScopedArm [] m d k e ⟨ps,[]⟩
  independent : ∀ s method d ρ σ, action s method d ρ e = action s method d σ e

def Supports (leaf : SExpr → Prop) : Prop := ∀ {e}, leaf e → Closed e

theorem Supports.union {a b} (left : Supports a) (right : Supports b) :
    Supports (fun e => a e ∨ b e) :=
  fun {_} h => h.elim left right

private theorem supported : Supports Leaf := by
  intro e h
  constructor
  · intro m d k l r depth fuel
    cases h with
    | lit x a =>
      obtain ⟨d,rfl⟩ : ∃ a, d = a+2 := ⟨d-2,by omega⟩
      obtain ⟨k,rfl⟩ : ∃ a, k = a+7 := ⟨k-7,by omega⟩
      exact ⟨_,lit_arm x a l r⟩
    | add x a b =>
      obtain ⟨d,rfl⟩ : ∃ a, d = a+3 := ⟨d-3,by omega⟩
      obtain ⟨k,rfl⟩ : ∃ a, k = a+10 := ⟨k-10,by omega⟩
      exact ⟨_,sum_arm x a b l r⟩
  · intro s method d ρ σ
    cases h <;> rcases d with _ | (_ | (_ | d)) <;> rfl

section
variable {leaf : SExpr → Prop} (support : Supports leaf)
include support

/-- Each descent charges one source level and two checker and translator
steps. Siblings reuse those budgets but accumulate writes in visit order. -/
private theorem traverse (shape : ChoiceShape.Forest leaf anyAt es) (ranges : OrderedIn p lo es)
    (left : 115 ≤ lo) (right : p.hi ≤ 230)
    (inputs : ∀ e ∈ es, InputIn s [("self",.state)] j d e)
    (depth : 15 ≤ d+j) (check : 2*d ≤ m) (fuel : 2*d+10 ≤ k) :
    ∃ ps, ScopedList [] m d k lo p.hi es ⟨ps,[]⟩ := by
  induction shape generalizing p lo j d m k with
  | nil => exact ⟨_,.nil⟩
  | cons head _ ih =>
    obtain ⟨_,site,room,next⟩ := ranges.cons
    obtain ⟨_,_,size⟩ := inputs _ (.head _)
    have l := Nat.le_trans left site.1
    obtain ⟨_,tail⟩ := ih next (Nat.le_trans l (Nat.le_of_lt site.2.1)) right
      (fun e h => inputs e (.tail _ h)) depth check fuel
    have r := Nat.lt_of_lt_of_le room right
    obtain ⟨_,arm⟩ := (support head).arm (m := m) (d := d) (k := k) l r (by omega) (by omega)
    exact ⟨_,.cons arm site room tail⟩
  | fork q children rest inner ih =>
    obtain ⟨loc,site,room,next⟩ := ranges.cons
    have first := inputs _ (.head _)
    have bound : j ≤ 11 := by obtain ⟨_,_,size⟩ := first; omega
    have l : lo ≤ q.lo := site.1
    have r : q.hi < p.hi := room
    have wide : q.lo < q.hi := site.2.1
    obtain ⟨_,tail⟩ := ih next (show 115 ≤ q.hi by omega) right
      (fun e h => inputs e (.tail _ h)) depth check fuel
    obtain ⟨d,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
    obtain ⟨m,rfl⟩ : ∃ a, m = a+2 := ⟨m-2,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
    obtain ⟨pos,_,each⟩ := first.children
    have places := choice_ranges loc
    obtain ⟨_,body⟩ := inner (m := m) (k := k+1) places (by omega) (by omega)
      each (by omega) (by omega) (by omega)
    obtain ⟨e,mem⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨a,b,c⟩ := places.1 e mem
    have := (Mixed.within a).2.1
    exact ⟨_,.cons (body.choice (p := q) (by omega)) site room tail⟩

theorem Supports.trace (shape : ChoiceShape.Forest leaf anyAt es) (v : Valid (graph [] (choice es)) "demo" src) :
    ∃ ps, Trace [] (choice es) ps [] := by
  have placed := (header_ranges v.2.1 (f := Witness.fileOf (implementation [] (choice es))) rfl).1
    (stepHeader [] (choice es)) (.tail _ (.head _))
  have ranges := choice_ranges (p := ⟨114,230⟩) (es := es)
    (placed.tail (stmts := []) (b := ⟨112,233⟩) rfl)
  obtain ⟨_,_,run,size⟩ := step_depth v
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨t,arms,rfl⟩ := run
  have child := child_depth (x := t.size) (.head [])
  change (node [t.size]).depth + 3 ≤ 16 at size
  obtain ⟨_,_,each⟩ := choice_children (p := ⟨114,230⟩) (es := es) (r := 0) arms (by omega)
  obtain ⟨ps,list⟩ := traverse support (j := 0) (m := 99968) (k := 998) shape ranges
    (by decide) (by decide) each (by decide) (by decide) (by decide)
  exact ⟨ps,list.empty_scope⟩

/-- Incoming state never affects these closed leaves. Keep the fold
intact, including repeated results and the error bit. -/
private theorem independent (shape : ChoiceShape.Forest leaf anyAt es) (method : Bool) (ρ σ : Locals) :
    alternatives s method d ρ es = alternatives s method d σ es := by
  induction shape generalizing d with
  | nil => rfl
  | cons head _ ih =>
    unfold alternatives at ih ⊢
    rw [List.foldr_cons,List.foldr_cons,ih]
    rw [(support head).independent s method d ρ σ]
  | fork q _ _ inner ih =>
    unfold alternatives at ih inner ⊢
    rw [List.foldr_cons,List.foldr_cons,ih]
    cases d with
    | zero => rfl
    | succ d =>
      simp only [anyAt,action]
      rw [inner]

theorem Supports.constant (shape : ChoiceShape.Forest leaf anyAt es) (v : Valid (graph [] (choice es)) "demo" src)
    (r : Record) : successors src r = successors src (row "n" 0) := by
  unfold successors run
  rw [next_decl (ss := []) (e := choice es) v]
  exact independent support (s := src.layout) (d := 15) shape (src.next.path.length == 2)
    [("self",.state r)] [("self",.state (row "n" 0))]

/-- Only the reset output is needed. The error flag is essential even
when every surviving candidate satisfies the invariant. -/
theorem Supports.safety (shape : ChoiceShape.Forest leaf anyAt es) (v : Valid (graph [] (choice es)) "demo" src) :
    ∃ ps t, Corresponds (graph [] (choice es)) src ps t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (SafeC t.model.M ↔ ∃ ns : List Int,
        successors src (row "n" 0) = (ns.map (row "n"),false) ∧
        ns ≠ [] ∧ ∀ n ∈ ns, n < 2) := by
  obtain ⟨ps,trace⟩ := support.trace shape v
  obtain ⟨t,c,global,paths,iff⟩ := trace.scalar_safety v
  obtain ⟨reset,_,_,preds⟩ := ScalarDemo.fixed (ss := []) (e := choice es) v
  have start : sourceReach src (row "n" 0) := by
    apply TypedTLA.Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
  refine ⟨ps,t,c,global,paths,?_,?_⟩
  · intro safe
    have ok := iff.mpr safe
    obtain ⟨_,rows,done,nonempty⟩ := ok _ start
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,same⟩ := c
    obtain ⟨ns,raw,_,_⟩ := same 0
    unfold expansion at done
    split at done
    · contradiction
    rename_i clean
    have out : successors src (row "n" 0) = (ns.map (row "n"),false) :=
      Prod.ext raw (Bool.eq_false_iff.mpr clean)
    refine ⟨ns,out,?_,?_⟩
    · rintro rfl
      exact nonempty ((Option.some.inj done).symm.trans raw)
    · intro n mem
      have reached : sourceReach src (row "n" n) := by
        refine .step start (.inl ⟨⟨_,?_,List.mem_map_of_mem mem⟩,(preds n).1⟩)
        rw [out]
        rfl
      exact of_decide_eq_true (Option.some.inj ((preds n).2.symm.trans (ok _ reached).1))
  · rintro ⟨ns,raw,nonempty,bound⟩
    have all (r) : expansion (successors src r) = some (ns.map (row "n")) := by
      rw [support.constant shape v r,raw]
      rfl
    apply iff.mp
    intro r reach
    refine ⟨?_,_,all r,by simpa using nonempty⟩
    induction reach with
    | init init =>
      obtain ⟨⟨_,done,mem⟩,_⟩ := init
      rw [reset] at done
      cases done
      rw [List.mem_singleton.mp mem]
      exact (preds 0).2
    | step _ edge ih =>
      rcases edge with ⟨⟨_,done,mem⟩,_⟩ | rfl
      · rw [all] at done
        cases done
        obtain ⟨n,member,rfl⟩ := List.mem_map.mp mem
        rw [(preds n).2,decide_eq_true (bound n member)]
      · exact ih

end

theorem Arms.trace (shape : Arms es) (v : Valid (graph [] (choice es)) "demo" src) :
    ∃ ps, Trace [] (choice es) ps [] :=
  supported.trace shape v

theorem Arms.constant (shape : Arms es) (v : Valid (graph [] (choice es)) "demo" src)
    (r : Record) : successors src r = successors src (row "n" 0) :=
  supported.constant shape v r

theorem Arms.safety (shape : Arms es) (v : Valid (graph [] (choice es)) "demo" src) :
    ∃ ps t, Corresponds (graph [] (choice es)) src ps t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (SafeC t.model.M ↔ ∃ ns : List Int,
        successors src (row "n" 0) = (ns.map (row "n"),false) ∧
        ns ≠ [] ∧ ∀ n ∈ ns, n < 2) :=
  supported.safety shape v

/-- Siblings touch on both sides of the nested choice and within it. -/
def touching (q : Int) : List SExpr :=
  [result 115 0, anyAt ⟨125,170⟩ [sumAt 126 q 1,result 159 0], result 170 1]

private theorem touching_shape (q : Int) : Arms (touching q) :=
  .cons (Leaf.lit 115 0) (.fork (⟨125,170⟩ : Span)
    (.cons (Leaf.add 126 q 1) (.cons (Leaf.lit 159 0) .nil)) (.cons (Leaf.lit 170 1) .nil))

/-- Both models have only invariant-satisfying raw candidates. Overflow
in the middle arm prevents safety even with three surviving candidates. -/
theorem touching_control :
    (∃ src ps t, Valid (graph [] (choice (touching 0))) "demo" src ∧
      Corresponds (graph [] (choice (touching 0))) src ps t ∧
      successors src (row "n" 0) = ([0,1,0,1].map (row "n"),false) ∧ SafeC t.model.M) ∧
    (∃ src ps t, Valid (graph [] (choice (touching SpockIR.i64max))) "demo" src ∧
      Corresponds (graph [] (choice (touching SpockIR.i64max))) src ps t ∧
      successors src (row "n" 0) = ([0,0,1].map (row "n"),true) ∧ ¬ SafeC t.model.M) := by
  constructor
  · have obs : observed (graph [] (choice (touching 0))) 0 ([0,1,0,1].map (row "n"),false) := by
      rw [observed_iff]
      decide +kernel
    obtain ⟨src,v,raw⟩ := obs
    obtain ⟨ps,t,c,_,_,iff⟩ := (touching_shape 0).safety v
    exact ⟨src,ps,t,v,c,raw,iff.mpr ⟨[0,1,0,1],raw,by decide,by simp⟩⟩
  · have obs : observed (graph [] (choice (touching SpockIR.i64max))) 0
        ([0,0,1].map (row "n"),true) := by
      rw [observed_iff]
      decide +kernel
    obtain ⟨src,v,raw⟩ := obs
    obtain ⟨ps,t,c,_,_,iff⟩ := (touching_shape SpockIR.i64max).safety v
    refine ⟨src,ps,t,v,c,raw,fun safe => ?_⟩
    obtain ⟨_,clean,_⟩ := iff.mp safe
    simp [raw] at clean

private def closedTest (x y : Int) : SExpr :=
  .mk (.binary .lt (.mk (.int x) ⟨141,160⟩) (.mk (.int y) ⟨167,168⟩)) ⟨141,168⟩

/-- A closed comparison can disable this result without disabling its siblings. -/
def guardedAt (x y : Int) : SExpr :=
  branch (closedTest x y)

private def guardMarks : TypeWrites :=
  [(⟨141,168⟩,.flag),(⟨167,168⟩,.number),(⟨141,160⟩,.number)]

/-- Add the syntax by union. The original leaf and forest rules are unchanged. -/
def WithGuard (e : SExpr) : Prop := Leaf e ∨ ∃ x y, e = guardedAt x y

theorem withGuard : Supports WithGuard := by
  apply supported.union
  rintro e ⟨x,y,rfl⟩
  constructor
  · intro m d k _ _ depth fuel
    obtain ⟨d,rfl⟩ : ∃ a, d = a+3 := ⟨d-3,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ a, k = a+10 := ⟨k-10,by omega⟩
    refine ⟨returned 171 ++ guardMarks, ?_⟩
    constructor
    · constructor <;> constructor <;>
        simp [guardedAt,branch,Expr.sp,returned,guardMarks,Syntax.Inside,Mixed.Distinct,
          List.pairwise_cons,Span.mk.injEq]
    · intro s h id st slots _
      rw [Check.stepBranchAt]
      let test := closedTest x y
      have tree : LocalTail.Test "" test ⟨guardMarks,[]⟩ 2 :=
        .compare _ (.inl rfl) (.lit x _) (.lit y _)
      refine Recording.require_result (m+6) 171 2 ⟨133,169⟩ ⟨131,183⟩ test slots ?_
      intro t a
      exact tree.run (d := m+24) ⟨a.ready,by simp [LocalTail.Present]⟩ (by omega)
    · intro id cx Δ _ _ hits dispatch _
      refine .block _ _ (.require _ (.lt _ (.lit x ?_) (.lit y ?_) ?_ ?_)
        (.ret _ _ rfl (hits _ (.head _)) (.lit 2 ?_)))
      all_goals apply dispatch; unfold Syntax.Inside; dsimp [Expr.sp] <;> decide
  · intro s method d ρ σ
    rcases d with _ | (_ | (_ | d)) <;> rfl

def guardedSample (x y : Int) : List SExpr :=
  [result 115 0, anyAt ⟨125,194⟩ [guardedAt x y, result 183 1], result 195 0]

private theorem guarded_shape (x y : Int) : ChoiceShape.Forest WithGuard anyAt (guardedSample x y) := by
  have firstArm : ChoiceShape.Forest WithGuard anyAt [result 115 0] :=
    .cons (Or.inl (Leaf.lit 115 0)) .nil
  have inner : ChoiceShape.Forest WithGuard anyAt [guardedAt x y, result 183 1] :=
    .cons (Or.inr ⟨x,y,rfl⟩) (.cons (Or.inl (Leaf.lit 183 1)) .nil)
  exact firstArm.append (.fork (⟨125,194⟩ : Span) inner (.cons (Or.inl (Leaf.lit 195 0)) .nil))

/-- Equality disables the nested return. Strict inequality reaches 2 and violates safe.
The repeated zeros and both siblings remain in order. -/
theorem guarded_control :
    (∃ src ps t, Valid (graph [] (choice (guardedSample 1 1))) "demo" src ∧
      Corresponds (graph [] (choice (guardedSample 1 1))) src ps t ∧
      successors src (row "n" 0) = ([0,1,0].map (row "n"),false) ∧ SafeC t.model.M) ∧
    (∃ src ps t, Valid (graph [] (choice (guardedSample 0 1))) "demo" src ∧
      Corresponds (graph [] (choice (guardedSample 0 1))) src ps t ∧
      successors src (row "n" 0) = ([0,2,1,0].map (row "n"),false) ∧ ¬ SafeC t.model.M) := by
  constructor
  · have obs : observed (graph [] (choice (guardedSample 1 1))) 0 ([0,1,0].map (row "n"),false) := by
      rw [observed_iff]
      decide +kernel
    obtain ⟨src,v,raw⟩ := obs
    obtain ⟨ps,t,c,_,_,iff⟩ := withGuard.safety (guarded_shape 1 1) v
    exact ⟨src,ps,t,v,c,raw,iff.mpr ⟨[0,1,0],raw,by decide,by simp⟩⟩
  · have obs : observed (graph [] (choice (guardedSample 0 1))) 0 ([0,2,1,0].map (row "n"),false) := by
      rw [observed_iff]
      decide +kernel
    obtain ⟨src,v,raw⟩ := obs
    obtain ⟨ps,t,c,_,_,iff⟩ := withGuard.safety (guarded_shape 0 1) v
    refine ⟨src,ps,t,v,c,raw,fun safe => ?_⟩
    obtain ⟨ns,done,_,bound⟩ := iff.mp safe
    have two : row "n" 2 ∈ ns.map (row "n") := by rw [← (Prod.mk.inj (raw.symm.trans done)).1]; simp
    obtain ⟨n,mem,h⟩ := List.mem_map.mp two
    have eq : n = 2 := by simpa [row] using h
    have := bound n mem
    omega

end DirectSafety

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
