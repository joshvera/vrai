import Pipeline.Surface.Tr.FragmentLocalGuardWitness

/-! # Experimental F0019 / #248, recursive Boolean guard tails -/

namespace Pipeline.Surface.Tr.Fragment.Witness.BoolGuard
open _root_.Surface LocalTail
open Compare (graphWith fileWith stepWith)
open LocalGuard (first again)
open LocalGuards.Boolean (Conditions Guard Plan Coverage)

/-- The first case only adds negation to the earlier local comparison.
The second shadows x, checks 2 == x right first, skips the left &&
root, then compares a negation with a grouped Boolean. -/
def guards : Bool → List SStmt
  | false => [.require (.mk (.block (.mk [first.stmt]
      (.mk (.unary .not (.mk (.binary .lt (ref "x" 139)
        (.mk (.int 2) ⟨143,144⟩)) ⟨139,144⟩)) ⟨138,144⟩)
      ⟨125,146⟩)) ⟨125,146⟩) ⟨116,147⟩]
  | true =>
    let rev := Expr.mk (.binary .eq (.mk (.int 2) ⟨151,152⟩) (ref "x" 154)) ⟨151,155⟩
    let lhs := Expr.mk (.binary .and rev (.mk (.bool true) ⟨157,161⟩)) ⟨151,161⟩
    let cmp := Expr.mk (.binary .lt (ref "x" 164) (.mk (.int 4) ⟨166,167⟩)) ⟨164,167⟩
    let group := Expr.mk (.block (.mk [] (.mk (.bool true) ⟨170,174⟩) ⟨169,175⟩)) ⟨169,175⟩
    let rhs := Expr.mk (.binary .eq (.mk (.unary .not cmp) ⟨163,167⟩) group) ⟨163,175⟩
    [.require (.mk (.block (.mk [first.stmt,again.stmt] (.mk (.binary .and lhs rhs) ⟨151,175⟩)
      ⟨125,177⟩)) ⟨125,177⟩) ⟨116,178⟩]

def graph (chain : Bool) := graphWith (guards chain)
def stepHeader (chain : Bool) := stepWith (guards chain)

theorem valid (chain : Bool) : ∃ src, Valid (graph chain) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases chain <;> decide +kernel

/-- Direct negation of x distinguishes an invalid integer operand
from a valid Boolean binding outside the integer prefix family. -/
def direct (flag : Bool) :=
  let b := if flag then {LocalGuard.first with value := .mk (.bool true) ⟨135,139⟩, span := ⟨127,140⟩}
    else LocalGuard.first
  graphWith [.require (.mk (.block (.mk [b.stmt]
    (.mk (.unary .not (ref "x" 142)) ⟨141,143⟩) ⟨125,146⟩)) ⟨125,146⟩) ⟨116,147⟩]

theorem operand_sort : wellFormed (direct false) ∧ (read (direct false) "demo").isNone ∧
    ∃ src, Valid (direct true) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

theorem forms (chain : Bool) : Conditions (guards chain) := by
  cases chain <;> simp only [guards,Conditions,List.forall_mem_cons,List.not_mem_nil]
  · exact ⟨⟨_,_,rfl,.block _ _ (.step first trivial (.lit _ _) (.done (.neg _
      (.test (.compare _ (.inl rfl) (.use (Seq.useAt "x" 139) trivial) (.lit _ _))))))⟩,
      fun _ bad => bad.elim⟩
  · exact ⟨⟨_,_,rfl,.block _ _ (.step first trivial (.lit _ _)
      (.step again trivial (.pair _ (.inl rfl) rfl (.use (Seq.useAt "x" 146) trivial) (.lit _ _))
        (.done (.conj _
          (.conj _ (.test (.compare _ (.inr ⟨rfl,.inl trivial⟩)
            (.lit _ _) (.use (Seq.useAt "x" 154) trivial))) (.lit _ _))
          (.equal _ (.neg _ (.test (.compare _ (.inl rfl) (.use (Seq.useAt "x" 164) trivial)
            (.lit _ _)))) (.group _ _ (.lit _ _)))))))⟩,fun _ bad => bad.elim⟩

theorem coverage (chain : Bool) : Coverage (graph chain) := by
  intro f mem
  obtain rfl : f = fileWith (guards chain) := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepHeader chain,FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := LocalGuards.Boolean.previous (LocalGuard.coverage false)
    (fileWith (LocalGuard.guards false)) (.head _)
  exact ⟨prev _ (.head _),.inr ⟨rfl,guards chain,⟨180,184⟩,⟨112,233⟩,rfl,forms chain⟩,
    prev _ (.tail _ (.tail _ (.head _))),prev _ (.tail _ (.tail _ (.tail _ (.head _)))),
    fun _ bad => bad.elim⟩

theorem fresh (chain : Bool) : ¬ Guarded.Prior (stepHeader chain) := by
  have shape : (stepHeader chain).2.body =
      .mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  cases chain <;> exact Guarded.outside rfl shape

private theorem oldTail {ns ss e w} (t : Scope.Tree ns ss e w) :
    ∃ op l r sp, e = .mk (.binary op l r) sp ∧ (op = .lt ∨ op = .eq) := by
  induction t with
  | step _ _ _ _ ih => exact ih
  | done cmp =>
    cases cmp with
    | compare _ op => exact ⟨_,_,_,_,rfl,op.imp_right And.left⟩

private theorem excluded {st ss e b sp q}
    (old : LocalGuards.Conditions [.require (.mk (.block (.mk (st :: ss) e b)) sp) q]) :
    ∃ op l r root, e = .mk (.binary op l r) root ∧ (op = .lt ∨ op = .eq) := by
  obtain ⟨_,_,eq,tree⟩ := old _ (.head _)
  cases eq
  cases tree with
  | plain t => cases t
  | block _ _ t => exact oldTail t

theorem outside (chain : Bool) : ¬ LocalGuards.Coverage (graph chain) := by
  intro old
  obtain ⟨_,ss,sp,b,body,conditions⟩ :=
    (old _ (.head _) (stepHeader chain) (.tail _ (.head _))).resolve_left (fresh chain)
  change _root_.Surface.Block.mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  cases chain <;> obtain ⟨_,_,_,_,eq,bad⟩ := excluded conditions <;> cases eq
  rcases bad with h | h <;> contradiction

/-- The conjunction at 151–161 has no recording. Both reads in the
tail and the read before shadowing survive the pop. -/
def marks : Bool → Writes
  | false => ⟨[(⟨180,184⟩,.state),(⟨125,146⟩,.flag),(⟨138,144⟩,.flag),(⟨139,144⟩,.flag),
      (⟨143,144⟩,.number),(⟨139,140⟩,.number),(⟨135,136⟩,.number)],[(⟨139,140⟩,"x")]⟩
  | true => ⟨[(⟨180,184⟩,.state),(⟨125,177⟩,.flag),(⟨151,175⟩,.flag),(⟨163,175⟩,.flag),
      (⟨169,175⟩,.flag),(⟨170,174⟩,.flag),(⟨163,167⟩,.flag),(⟨164,167⟩,.flag),
      (⟨166,167⟩,.number),(⟨164,165⟩,.number),(⟨157,161⟩,.flag),(⟨151,155⟩,.flag),
      (⟨151,152⟩,.number),(⟨154,155⟩,.number),(⟨146,149⟩,.number),
      (⟨148,149⟩,.number),(⟨146,147⟩,.number),(⟨135,136⟩,.number)],
      [(⟨164,165⟩,"x"),(⟨154,155⟩,"x"),(⟨146,147⟩,"x")]⟩

private theorem unstep {ns ss e w} {b : Sequential.Binding}
    (tree : BoolTail.Tree ns (b.stmt :: ss) e w) :
    ∃ u v flat n, Scope.Number Scope.syntaxRule b.value u flat n ∧
      BoolTail.Tree (b.binder.text :: ns) ss e v ∧ w = u.thenWrite v := by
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
    (guard : Guard s h (.mk (.block (.mk (st :: ss) e b)) sp) w) :
    ∃ u, BoolTail.Tree [] (st :: ss) e u ∧ w = u.mark sp .flag := by
  cases guard with
  | plain tree => cases tree
  | block _ _ tree => exact ⟨_,tree,rfl⟩

private theorem notAnd {l r ns sp w n}
    (t : Scope.Test ns Scope.syntaxRule (.mk (.binary .and l r) sp) w n) : False := by
  cases t with
  | compare _ op => rcases op with bad | ⟨bad,_⟩ <;> contradiction

theorem positions {s h chain w} (plan : Plan s h ⟨180,184⟩ (guards chain) w) :
    w = marks chain := by
  cases chain with
  | false =>
    cases plan with | guard head tail =>
    cases tail
    obtain ⟨_,tree,rfl⟩ := blockMark head
    obtain ⟨_,_,_,_,a,rest,rfl⟩ := unstep (b := first) tree
    cases a
    cases rest with | done test =>
    cases test with
    | test bad => cases bad
    | neg _ inner =>
      cases inner with | test t =>
      cases t with | compare _ _ l r =>
      cases r
      rw [localMark l]
      rfl
  | true =>
    cases plan with | guard head tail =>
    cases tail
    obtain ⟨_,tree,rfl⟩ := blockMark head
    obtain ⟨_,_,_,_,a,rest,rfl⟩ := unstep (b := first) tree
    obtain ⟨_,_,_,_,init,tail,rfl⟩ := unstep (b := again) rest
    cases a
    cases tail with | done test =>
    cases test
    case test bad => exact (notAnd bad).elim
    rename_i left right
    cases left
    case test bad => exact (notAnd bad).elim
    rename_i rev lit
    cases lit
    case test bad => cases bad
    cases rev
    case equal bad _ => cases bad with | test t => cases t
    rename_i t
    cases t with | compare _ _ l r =>
    cases l
    cases right
    case test bad => cases bad with | compare _ _ a => cases a
    rename_i neg group
    cases group
    case test bad => cases bad
    rename_i b
    cases b
    case test bad => cases bad
    cases neg
    case test bad => cases bad
    rename_i sub
    cases sub with | test t =>
    cases t with | compare _ _ x k =>
    cases k
    cases init with
    | more _ _ bad => contradiction
    | pair _ _ _ i j =>
      cases j
      rw [localMark i,localMark r,localMark x]
      rfl

end Pipeline.Surface.Tr.Fragment.Witness.BoolGuard
