import Pipeline.Surface.Tr.Preservation.Operands
import Pipeline.Surface.Tr.Preservation.Rebind

/-!
# Experimental #249, a variable arithmetic initializer

The third statement can use any #248 local arithmetic tree placed between
the binder and the return. Obtain its input from the independent block
judgment, including inside a choice. The typing environment at that point
contains the previous x and the more recent y.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface LocalTail

def nestedTail (q : Int) (e : SExpr) : List SStmt := [
  .let_ (.mk (.path (Witness.path "y" 149)) ⟨149,150⟩) none (increment q) ⟨145,159⟩,
  .let_ (.mk (.path (Witness.path "x" 161)) ⟨161,162⟩) none e ⟨160,168⟩]

def nestedBlock (q : Int) (e : SExpr) := firstLet :: nestedTail q e
def nestedTypes (w : Writes) := (returned 168 ++ w.types) ++ incrementWrites.types
def nestedWrites (w : Writes) := nestedTypes w ++ sumWrites
def nestedNames (w : Writes) := (letNames ++ w.names) ++ incrementWrites.names

variable {src : Source} {s : Schema} {e : SExpr} {w flat : Writes} {q : Int} {n d : Nat}

theorem step_input {req : InputFile} {ss tail} (v : Valid (graphAt req ss tail) req.key src) :
    ∃ t, block src.layout true (expr src.layout true 16) [("self",.state)] true
      (some .state) (.mk ss tail ⟨112,233⟩) = some t := by
  obtain ⟨t,run,_⟩ := body_inputs v (f := sourceAt req (implementation ss tail)) rfl
    (stepHeader ss tail) (.tail _ (.head _))
  exact ⟨t,run⟩

theorem first_branch_input {req : InputFile} {ss} (v : Valid (graphAt req [] (withSiblings ss)) req.key src) :
    ∃ t, block src.layout true (expr src.layout true 14) [("self",.state)] true
      (some .state) (.mk ss useX ⟨116,181⟩) = some t := by
  obtain ⟨t,run⟩ := step_input v
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at run
  obtain ⟨_,arms,_⟩ := run
  unfold withSiblings choice at arms
  rw [expr] at arms
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at arms
  obtain ⟨_,_,_,branches,_⟩ := arms
  obtain ⟨_,first⟩ := each_success branches _ (.head _)
  simp only [Option.bind_eq_some_iff] at first
  obtain ⟨_,inner,_⟩ := first
  rw [expr] at inner
  exact (Option.bind_eq_some_iff.mp inner).imp fun _ h => h.1

theorem return_int {env x t} (fields : s.fields = [("n",.int)])
    (run : expr s true (d+2) (("x",x)::env) true (some .state) useX = some t) : x = .int := by
  unfold useX Witness.ret at run
  rw [expr] at run
  simp only [record,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨_,_,_,_,_,_,_,fieldsOK,_⟩ := run
  obtain ⟨_,hit⟩ := each_success fieldsOK _ (.head _)
  simp only [fields,Witness.ident,List.lookup_cons,beq_self_eq_true,
    Option.bind_some,Option.bind_eq_some_iff] at hit
  obtain ⟨i,read,_,equal,_⟩ := hit
  have val : expr s true (d+1) (("x",x)::env) false (some .int) (Witness.ref "x" 175) =
      some ⟨x,leaf⟩ := rfl
  rw [val] at read
  cases read
  cases x <;> first | rfl | contradiction

def InitializerInput (s : Schema) (e : SExpr) (depth : Nat) : Prop :=
  ∃ x y t, expr s true depth [("y",y),("x",x),("self",.state)] false none e = some t ∧ t.ty = .int

theorem initializer_input {t outer} (fields : s.fields = [("n",.int)])
    (run : block s true (expr s true (d+2)) [("self",.state)] true (some .state)
      (.mk (nestedBlock q e) useX outer) = some t) :
    InitializerInput s e (d+2) := by
  have x : one (Witness.path "x" 122) = some "x" := rfl
  have y : one (Witness.path "y" 149) = some "y" := rfl
  have z : one (Witness.path "x" 161) = some "x" := rfl
  simp only [nestedBlock,nestedTail,firstLet,block,List.forIn_cons,List.forIn_nil,
    x,y,z,Option.mapM_none,pure,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.some.injEq] at run
  obtain ⟨_,⟨_,⟨a,_,_,_,rfl⟩,rest⟩,_,ret,_⟩ := run
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at rest
  obtain ⟨_,⟨b,_,_,_,rfl⟩,last⟩ := rest
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at last
  obtain ⟨_,⟨t,init,_,_,rfl⟩,eq⟩ := last
  cases eq
  exact ⟨a.ty,b.ty,t,init,return_int fields ret⟩

theorem operand_width {outer} (tree : Operand e w flat n) (loc : Syntax.Located outer e) :
    n ≤ e.sp.hi - e.sp.lo := by
  induction tree generalizing outer with
  | use | lit | negative => have := (Mixed.within loc).2.1; omega
  | @pair l r u v lf rf a b op sp arith chain left right il ir
  | @more l r u v lf rf a b op sp arith chain left right il ir =>
    cases l
    cases r
    obtain ⟨a,b,lo,sep,hi⟩ := loc.binary
    have hl := il a
    have hr := ir b
    have ll := a.span.2.1
    have rr := b.span.2.1
    simp only [Expr.sp] at hl hr ⊢
    omega

theorem nested_suffix {depth} (q : Int) (tree : Operand e w flat n)
    (loc : Syntax.Located ⟨162,168⟩ e) (input : InitializerInput s e depth) (m d k : Nat) :
    Suffix (m+12) (d+7) (k+23) [("x",.int)] (nestedTail q e) (nestedTypes w) (nestedNames w) := by
  have size : n ≤ 6 := by
    have := operand_width tree loc
    obtain ⟨a,_,b⟩ := Mixed.within loc
    change 162 ≤ e.sp.lo at a
    change e.sp.hi ≤ 168 at b
    omega
  have wide : Syntax.Located ⟨89,233⟩ e := by
    obtain ⟨d,p,h,inside⟩ := loc
    exact ⟨d,p,h,Syntax.Inside.trans (by unfold Syntax.Inside; decide :
      Syntax.Inside ⟨89,233⟩ ⟨162,168⟩) inside⟩
  obtain ⟨x,y,t,run,ty⟩ := input
  have scope : ∀ z, [("y",y),("x",x),("self",.state)].lookup z = some .int →
      [("y",Check.Ty.int),("x",.int)].lookup z = some .int := by
    intro z lookup
    by_cases a : z = "y"
    · subst z; rfl
    by_cases b : z = "x"
    · subst z; rfl
    simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b] at lookup
    split at lookup <;> contradiction
  have last := Suffix.operand (sc := [("y",.int),("x",.int)]) (m:=m+12) (d:=d+7) (k:=k+18)
    (Witness.ident "x" 161) ⟨161,162⟩ ⟨161,162⟩ ⟨160,168⟩ rfl (by decide)
    tree wide run ty scope (by omega) (by omega) (by omega)
    (Suffix.done (m+12) (d+5) (k+11) [("y",.int),("x",.int)])
  exact Suffix.increment (d+5) (k+15) q "y" rfl (by decide) (sc := [("x",.int)]) rfl last

theorem nested_ranges (tree : Operand e w flat n) (loc : Syntax.Located ⟨162,168⟩ e) :
    Mixed.Range ⟨89,181⟩ (nestedWrites w) ∧ Mixed.LocalRange ⟨89,233⟩ (nestedNames w) := by
  obtain ⟨ty,names⟩ := (tree.ranges loc).1
  have tw : Mixed.Range ⟨162,168⟩ w.types :=
    ⟨fun p h => (Mixed.within loc).trans (ty.inside p h),ty.unique⟩
  have nw : Mixed.LocalRange ⟨162,168⟩ w.names :=
    ⟨fun p h => (Mixed.within loc).trans (names.1 p h),names.2⟩
  have rt : Mixed.Range ⟨168,181⟩ (returned 168) := by
    constructor <;> simp [returned,Mixed.Distinct,Syntax.Inside,Span.mk.injEq]
  have rn : Mixed.LocalRange ⟨168,181⟩ letNames := by
    constructor <;> simp [letNames,Syntax.Inside]
  have lt : Mixed.Range ⟨89,162⟩ (incrementWrites.types ++ sumWrites) := by
    constructor <;> simp [incrementWrites,sumWrites,flatWrites,Mixed.Distinct,
      List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  have ln : Mixed.LocalRange ⟨89,162⟩ incrementWrites.names := by
    constructor <;> simp [incrementWrites,Syntax.Inside]
  have a : Syntax.Inside ⟨162,181⟩ ⟨162,168⟩ := by unfold Syntax.Inside; decide
  have b : Syntax.Inside ⟨162,181⟩ ⟨168,181⟩ := by unfold Syntax.Inside; decide
  constructor
  · have both := (Mixed.join (sp := ⟨89,181⟩) .number lt (Mixed.join .number tw rt a b (by decide)).2
      (by unfold Syntax.Inside; decide) (by unfold Syntax.Inside; decide) (by decide)).2
    simpa only [nestedWrites,nestedTypes,List.append_assoc] using both
  · exact (Mixed.local_join (outer := ⟨89,233⟩) (by unfold Syntax.Inside; decide)
      (by unfold Syntax.Inside; decide) (by decide) ln (Mixed.local_join a b (by decide) nw rn).1).1

theorem nested_trace {req : InputFile} (tree : Operand e w flat n) (loc : Syntax.Located ⟨162,168⟩ e)
    (v : Valid (graphAt req (nestedBlock q e) useX) req.key src) :
    Trace (nestedBlock q e) useX (nestedWrites w) (nestedNames w) := by
  obtain ⟨_,run⟩ := step_input v
  have input := initializer_input (d:=14) (Witness.select_methods (template v)).fields run
  obtain ⟨ty,names⟩ := nested_ranges tree loc
  have outer : Syntax.Inside ⟨89,233⟩ ⟨89,181⟩ := by unfold Syntax.Inside; decide
  exact (nested_suffix q tree loc input 99959 9 975).trace
    ⟨fun p h => outer.trans (ty.inside p h),ty.unique⟩ names

theorem nested_choice_trace {req : InputFile} (tree : Operand e w flat n) (loc : Syntax.Located ⟨162,168⟩ e)
    (v : Valid (graphAt req [] (withSiblings (nestedBlock q e))) req.key src) :
    Trace [] (withSiblings (nestedBlock q e)) (siblings ++ nestedWrites w) (nestedNames w) := by
  obtain ⟨_,run⟩ := first_branch_input v
  have input := initializer_input (d:=12) (Witness.select_methods (template v)).fields run
  obtain ⟨ty,names⟩ := nested_ranges tree loc
  have right : Mixed.Range ⟨185,225⟩ siblings := by
    constructor <;> simp [siblings,returned,Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  exact (nested_suffix q tree loc input 99956 7 971).choice
    (Mixed.join .number ty right (by unfold Syntax.Inside; decide)
      (by unfold Syntax.Inside; decide) (by decide)).2 names

/-- The actual final local resolutions supplement Corresponds, which includes
the type recordings, acceptance, retention and all integer raw outcomes. -/
def Resolved (g : Graph) (src : Source) (ps : TypeWrites) (xs : LocalWrites)
    (name : String := "demo") : Prop :=
  (∃ last, Front.run g name = .ok last ∧ Mixed.Names (Capture.stepCx last) xs) ∧
  ∃ t, Corresponds (name := name) g src ps t

theorem Trace.resolved {req : InputFile} {ss e ps xs} (trace : Trace ss e ps xs)
    (v : Valid (graphAt req ss e) req.key src) : Resolved (name := req.key) (graphAt req ss e) src ps xs := by
  obtain ⟨last,_,front,_,_,_,_,_,_,_,names,_⟩ := trace.front v
  exact ⟨⟨last,front,names⟩,trace.accepted v⟩

theorem nested_accepted {req : InputFile} (tree : Operand e w flat n) (loc : Syntax.Located ⟨162,168⟩ e)
    (v : Valid (graphAt req (nestedBlock q e) useX) req.key src) :
    Resolved (name := req.key) (graphAt req (nestedBlock q e) useX) src (nestedWrites w) (nestedNames w) :=
  (nested_trace tree loc v).resolved v

theorem nested_choice_accepted {req : InputFile} (tree : Operand e w flat n) (loc : Syntax.Located ⟨162,168⟩ e)
    (v : Valid (graphAt req [] (withSiblings (nestedBlock q e))) req.key src) :
    Resolved (name := req.key) (graphAt req [] (withSiblings (nestedBlock q e))) src (siblings ++ nestedWrites w)
      (nestedNames w) :=
  (nested_choice_trace tree loc v).resolved v

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
