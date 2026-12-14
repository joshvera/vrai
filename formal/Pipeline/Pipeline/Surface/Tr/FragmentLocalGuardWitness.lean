import Pipeline.Surface.Tr.FragmentSeqWitness
import Pipeline.Surface.Tr.FragmentCompareWitness
import Pipeline.Surface.Tr.FragmentLocalGuardStep

/-! # Experimental F0019 / #248, local comparisons and rebinding in a guard -/

namespace Pipeline.Surface.Tr.Fragment.Witness.LocalGuard
open _root_.Surface LocalTail
open Compare (graphWith fileWith stepWith)

def first : Sequential.Binding :=
  ⟨ident "x" 131,⟨131,132⟩,⟨131,132⟩,.mk (.int 1) ⟨135,136⟩,⟨127,137⟩⟩

def again : Sequential.Binding :=
  ⟨ident "x" 142,⟨142,143⟩,⟨142,143⟩,
    .mk (.binary .add (ref "x" 146) (.mk (.int 1) ⟨148,149⟩)) ⟨146,149⟩,⟨138,150⟩⟩

/-- The shadowing initializer reads the previous x. The equality
checks its right operand first. A receiver guard follows the pop. -/
def guards : Bool → List SStmt
  | false => [.require (.mk (.block (.mk [first.stmt]
      (.mk (.binary .lt (ref "x" 139) (.mk (.int 2) ⟨143,144⟩)) ⟨139,144⟩)
      ⟨125,146⟩)) ⟨125,146⟩) ⟨116,147⟩]
  | true => [.require (.mk (.block (.mk [first.stmt,again.stmt]
      (.mk (.binary .eq (.mk (.int 2) ⟨151,152⟩) (ref "x" 154)) ⟨151,155⟩)
      ⟨125,157⟩)) ⟨125,157⟩) ⟨116,158⟩,
      .require (.mk (.binary .lt (field 166) (.mk (.int 2) ⟨175,176⟩)) ⟨166,176⟩) ⟨158,177⟩]

def graph (shadow : Bool) := graphWith (guards shadow)
def stepHeader (shadow : Bool) := stepWith (guards shadow)

theorem valid (shadow : Bool) : ∃ src, Valid (graph shadow) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases shadow <;> decide +kernel

/-- Both sibling guards introduce x. The second initializer cannot
use the first block's x, even when it would immediately shadow it. -/
def sibling (leak : Bool) :=
  let init : SExpr := if leak then ref "x" 165 else .mk (.int 8) ⟨165,166⟩
  let bind : Sequential.Binding := ⟨ident "x" 161,⟨161,162⟩,⟨161,162⟩,init,⟨157,167⟩⟩
  let test : SExpr := .mk (.binary .lt (ref "x" 169) (.mk (.int 2) ⟨173,174⟩)) ⟨169,174⟩
  graphWith (guards false ++
    [.require (.mk (.block (.mk [bind.stmt] test ⟨155,176⟩)) ⟨155,176⟩) ⟨147,177⟩])

theorem isolation : (∃ src, Valid (sibling false) "demo" src) ∧
    wellFormed (sibling true) ∧ (read (sibling true) "demo").isNone := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

theorem forms (shadow : Bool) : LocalGuards.Conditions (guards shadow) := by
  cases shadow <;> simp only [guards,LocalGuards.Conditions,List.forall_mem_cons,List.not_mem_nil]
  · exact ⟨⟨_,_,rfl,.block _ _ (.step first trivial (.lit _ _)
      (.done (.compare _ (.inl rfl) (.use (Seq.useAt "x" 139) trivial) (.lit _ _))))⟩,
      fun _ bad => bad.elim⟩
  · exact ⟨⟨_,_,rfl,.block _ _ (.step first trivial (.lit _ _)
      (.step again trivial (.pair _ (.inl rfl) rfl (.use (Seq.useAt "x" 146) trivial) (.lit _ _))
        (.done (.compare _ (.inr ⟨rfl,.inl trivial⟩) (.lit _ _) (.use (Seq.useAt "x" 154) trivial)))))⟩,
      ⟨_,_,rfl,.plain (.test _ (.inl rfl)
        (.plain (.field .receiver ⟨166,170⟩ (ident "n" 171) ⟨166,172⟩)) (.plain (.lit _ _)))⟩,
      fun _ bad => bad.elim⟩

theorem coverage (shadow : Bool) : LocalGuards.Coverage (graph shadow) := by
  intro f mem
  obtain rfl : f = fileWith (guards shadow) := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepHeader shadow,FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := LocalGuards.previous (CompareGuards.previous (FuelCases.coverage false))
    (FuelCases.file false) (.head _)
  exact ⟨prev _ (.head _),.inr ⟨rfl,guards shadow,⟨180,184⟩,⟨112,233⟩,rfl,forms shadow⟩,
    prev _ (.tail _ (.tail _ (.head _))),prev _ (.tail _ (.tail _ (.tail _ (.head _)))),
    fun _ bad => bad.elim⟩

theorem fresh (shadow : Bool) : ¬ Guarded.Prior (stepHeader shadow) := by
  have shape : (stepHeader shadow).2.body =
      .mk (guards shadow) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  cases shadow <;> exact Guarded.outside rfl shape

private theorem excluded {st ss e b sp q tail}
    (old : CompareGuards.Conditions
      (.require (.mk (.block (.mk (st :: ss) e b)) sp) q :: tail)) : False := by
  obtain ⟨_,_,_,_,_,eq,tree⟩ := (List.forall_mem_cons.mp old).1
  cases eq
  cases tree

theorem outside (shadow : Bool) : ¬ CompareGuards.Coverage (graph shadow) := by
  intro old
  obtain ⟨_,ss,sp,b,body,conditions⟩ :=
    (old _ (.head _) (stepHeader shadow) (.tail _ (.head _))).resolve_left (fresh shadow)
  change _root_.Surface.Block.mk (guards shadow) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  cases shadow <;> exact excluded conditions

/-- Both lists are in replay order (latest first). -/
def marks : Bool → Writes
  | false => ⟨[(⟨180,184⟩,.state),(⟨125,146⟩,.flag),(⟨139,144⟩,.flag),
      (⟨143,144⟩,.number),(⟨139,140⟩,.number),(⟨135,136⟩,.number)],[(⟨139,140⟩,"x")]⟩
  | true => ⟨[(⟨180,184⟩,.state),(⟨166,176⟩,.flag),(⟨175,176⟩,.number),
      (⟨166,172⟩,.number),(⟨166,170⟩,.state),(⟨125,157⟩,.flag),(⟨151,155⟩,.flag),
      (⟨151,152⟩,.number),(⟨154,155⟩,.number),(⟨146,149⟩,.number),
      (⟨148,149⟩,.number),(⟨146,147⟩,.number),(⟨135,136⟩,.number)],
      [(⟨154,155⟩,"x"),(⟨146,147⟩,"x")]⟩

private theorem unstep {ns ss e w} {b : Sequential.Binding}
    (tree : Scope.Tree ns (b.stmt :: ss) e w) :
    ∃ u v flat n, Scope.Number Scope.syntaxRule b.value u flat n ∧
      Scope.Tree (b.binder.text :: ns) ss e v ∧ w = u.thenWrite v := by
  generalize eq : b.stmt = st at tree
  cases tree with
  | step a _ init rest =>
    cases b; cases a; cases eq
    exact ⟨_,_,_,_,init,rest,rfl⟩

private theorem localMark {use path sp w flat n}
    (tree : Scope.Number Scope.syntaxRule (.mk (.path ⟨[use],path⟩) sp) w flat n) :
    w = ⟨[(sp,.number)],[(path,use.text)]⟩ := by
  generalize eq : _root_.Surface.Expr.mk (.path ⟨[use],path⟩) sp = e at tree
  cases tree
  case use r => cases r; cases eq; rfl
  all_goals cases eq

private theorem blockMark {s h st ss e b sp w}
    (guard : LocalGuards.Guard s h (.mk (.block (.mk (st :: ss) e b)) sp) w) :
    ∃ u, Scope.Tree [] (st :: ss) e u ∧ w = u.mark sp .flag := by
  cases guard with
  | plain tree => cases tree
  | block _ _ tree => exact ⟨_,tree,rfl⟩

private theorem fieldMark {s h w}
    (guard : LocalGuards.Guard s h
      (.mk (.binary .lt (field 166) (.mk (.int 2) ⟨175,176⟩)) ⟨166,176⟩) w) :
    w = ⟨[(⟨166,176⟩,.flag),(⟨175,176⟩,.number),
      (⟨166,172⟩,.number),(⟨166,170⟩,.state)],[]⟩ := by
  cases guard with
  | plain tree =>
    generalize eq : ([] : LocalWrites) = paths at tree
    cases tree with
    | test _ _ l r =>
      have fieldTypes {k p f sp ps qs xs n} (a : GroupedOperand (.mk (.field (.mk k p) f) sp) ps qs xs n) :
          ps = [(sp,.number),(p,.state)] := by cases a with | plain t => cases t; rfl
      rw [fieldTypes l]
      cases r with | plain b => cases b; rfl

theorem positions {s h shadow w} (plan : LocalGuards.Plan s h ⟨180,184⟩ (guards shadow) w) :
    w = marks shadow := by
  cases shadow with
  | false =>
    cases plan with | guard head tail =>
    cases tail
    obtain ⟨_,tree,rfl⟩ := blockMark head
    obtain ⟨_,_,_,_,a,rest,rfl⟩ := unstep (b := first) tree
    cases a
    cases rest with | done test =>
    cases test with | compare _ _ l r =>
    cases r
    rw [localMark l]
    rfl
  | true =>
    cases plan with | guard head tail =>
    cases tail with | guard next rest =>
    cases rest
    obtain ⟨_,tree,rfl⟩ := blockMark head
    obtain ⟨_,_,_,_,a,rest,rfl⟩ := unstep (b := first) tree
    obtain ⟨_,_,_,_,init,tail,rfl⟩ := unstep (b := again) rest
    cases a
    cases tail with | done test =>
    cases test with | compare _ _ l r =>
    cases l
    rw [localMark r,fieldMark next]
    cases init with
    | pair _ _ _ x y => cases y; rw [localMark x]; rfl
    | more _ _ bad => contradiction

end Pipeline.Surface.Tr.Fragment.Witness.LocalGuard
