import Pipeline.Surface.Tr.FragmentBoolGuardWitness

/-! # Experimental F0019 / #248, Boolean initializer, shadow and copy controls -/

namespace Pipeline.Surface.Tr.Fragment.Witness.FlagGuard
open _root_.Surface LocalTail
open Compare (graphWith fileWith stepWith)
open LocalGuard (first)
open LocalGuards.Flags (Conditions Guard Plan Coverage)

def literal : Sequential.Binding :=
  {LocalGuard.first with value := .mk (.bool true) ⟨135,139⟩, span := ⟨127,140⟩}

def shadow : Sequential.Binding :=
  {LocalGuard.again with value := .mk (.binary .lt
    (ref "x" 146) (.mk (.int 2) ⟨148,149⟩)) ⟨146,149⟩}

def copy : Sequential.Binding :=
  ⟨ident "x" 155,⟨155,156⟩,⟨155,156⟩,.mk (.unary .not (ref "x" 159)) ⟨158,160⟩,⟨151,161⟩⟩

def guards : Bool → List SStmt
  | false => [.require (.mk (.block (.mk [literal.stmt]
      (.mk (.unary .not (ref "x" 142)) ⟨141,143⟩) ⟨125,146⟩)) ⟨125,146⟩) ⟨116,147⟩]
  | true => [.require (.mk (.block (.mk [first.stmt,shadow.stmt,copy.stmt]
      (.mk (.unary .not (ref "x" 163)) ⟨162,164⟩) ⟨125,166⟩)) ⟨125,166⟩) ⟨116,167⟩]

def graph (chain : Bool) := graphWith (guards chain)
def stepHeader (chain : Bool) := stepWith (guards chain)

theorem direct : graph false = BoolGuard.direct true := rfl

theorem valid (chain : Bool) : ∃ src, Valid (graph chain) "demo" src := by
  cases chain
  · exact BoolGuard.operand_sort.2.2
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

/-- Using the new sort in the initializer, or retaining the old sort
in the tail, would make one of these ill-typed neighbors look valid. -/
def wrongSide (before : Bool) :=
  let init := if before then Expr.mk (.unary .not (ref "x" 147)) ⟨146,148⟩ else shadow.value
  let tail := if before then Expr.mk (.unary .not (ref "x" 163)) ⟨162,164⟩
    else Expr.mk (.binary .lt (ref "x" 162) (.mk (.int 2) ⟨164,165⟩)) ⟨162,165⟩
  graphWith [.require (.mk (.block (.mk [first.stmt,{shadow with value := init}.stmt]
    tail ⟨125,166⟩)) ⟨125,166⟩) ⟨116,167⟩]

theorem sorts (before : Bool) :
    wellFormed (wrongSide before) ∧ (read (wrongSide before) "demo").isNone := by
  cases before <;> decide +kernel

theorem forms (chain : Bool) : Conditions (guards chain) := by
  cases chain <;> simp only [guards,Conditions,List.forall_mem_cons,List.not_mem_nil]
  · exact ⟨⟨_,_,rfl,.block _ _ (.start literal (.lit _ _)
      (.done (.neg _ (.path (Seq.useAt "x" 142) (.head _))) trivial))⟩,fun _ bad => bad.elim⟩
  · exact ⟨⟨_,_,rfl,.block _ _ (.step first trivial (.lit _ _)
      (.start shadow (.test (.compare _ (.inl rfl) (.use (Seq.useAt "x" 146) trivial) (.lit _ _)))
        (.step copy (.neg _ (.path (Seq.useAt "x" 159) (.head _))) trivial
          (.done (.neg _ (.path (Seq.useAt "x" 163) (.head _))) trivial))))⟩,fun _ bad => bad.elim⟩

theorem coverage (chain : Bool) : Coverage (graph chain) := by
  intro f mem
  obtain rfl : f = fileWith (guards chain) := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepHeader chain,FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := LocalGuards.Flags.previous (BoolGuard.coverage false)
    (fileWith (BoolGuard.guards false)) (.head _)
  exact ⟨prev _ (.head _),.inr ⟨rfl,guards chain,⟨180,184⟩,⟨112,233⟩,rfl,forms chain⟩,
    prev _ (.tail _ (.tail _ (.head _))),prev _ (.tail _ (.tail _ (.tail _ (.head _)))),
    fun _ bad => bad.elim⟩

theorem fresh (chain : Bool) : ¬ Guarded.Prior (stepHeader chain) := by
  have shape : (stepHeader chain).2.body =
      .mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  cases chain <;> exact Guarded.outside rfl shape

private theorem excluded {ns ss w r sp}
    (t : BoolTail.Tree ns ss (.mk (.unary .not (LocalRef.name r)) sp) w) : False := by
  generalize eq : Expr.mk (.unary .not r.name) sp = e at t
  induction t with
  | step _ _ _ _ ih => exact ih eq
  | done tail =>
    cases eq
    cases tail with
    | test bad => cases bad
    | neg _ sub => cases sub with | test bad => cases bad

private theorem oldBlock {st ss r root b sp q}
    (old : LocalGuards.Boolean.Conditions [.require (.mk (.block
      (.mk (st :: ss) (.mk (.unary .not (LocalRef.name r)) root) b)) sp) q]) : False := by
  obtain ⟨_,_,eq,tree⟩ := old _ (.head _)
  cases eq
  cases tree with
  | plain t => cases t
  | block _ _ t => exact excluded t

theorem outside (chain : Bool) : ¬ LocalGuards.Boolean.Coverage (graph chain) := by
  intro old
  obtain ⟨_,ss,sp,b,body,conditions⟩ :=
    (old _ (.head _) (stepHeader chain) (.tail _ (.head _))).resolve_left (fresh chain)
  change _root_.Surface.Block.mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  cases chain
  · exact oldBlock (r := Seq.useAt "x" 142) conditions
  · exact oldBlock (r := Seq.useAt "x" 163) conditions

def marks : Bool → Writes
  | false => ⟨[(⟨180,184⟩,.state),(⟨125,146⟩,.flag),(⟨141,143⟩,.flag),(⟨142,143⟩,.flag),
      (⟨135,139⟩,.flag)],[(⟨142,143⟩,"x")]⟩
  | true => ⟨[(⟨180,184⟩,.state),(⟨125,166⟩,.flag),(⟨162,164⟩,.flag),(⟨163,164⟩,.flag),
      (⟨158,160⟩,.flag),(⟨159,160⟩,.flag),(⟨146,149⟩,.flag),(⟨148,149⟩,.number),
      (⟨146,147⟩,.number),(⟨135,136⟩,.number)],
      [(⟨163,164⟩,"x"),(⟨159,160⟩,"x"),(⟨146,147⟩,"x")]⟩

private theorem unstep {ns ss w r sp} {b : Sequential.Binding}
    (tree : FlagTail.Tree ns (b.stmt :: ss) (.mk (.unary .not (LocalRef.name r)) sp) w) :
    ∃ u v flat n, w = u.thenWrite v ∧
      ((Scope.Number Scope.syntaxRule b.value u flat n ∧
        FlagTail.Tree (b.binder.text :: ns) ss (.mk (.unary .not r.name) sp) v) ∨
       (BoolTail.Formula ns Scope.syntaxRule b.value u flat n ∧
        FlagTail.Suffix (fun _ => True) [b.binder.text] ss (.mk (.unary .not r.name) sp) v)) := by
  generalize eq : b.stmt = st at tree
  cases tree with
  | previous old => exact (excluded old).elim
  | step a _ init rest =>
    cases b; cases a; cases eq
    exact ⟨_,_,_,_,rfl,.inl ⟨init,rest⟩⟩
  | start a init rest =>
    cases b; cases a; cases eq
    exact ⟨_,_,_,_,rfl,.inr ⟨init,rest⟩⟩

private theorem localMark {use path sp w flat n}
    (tree : Scope.Number Scope.syntaxRule (.mk (.path ⟨[use],path⟩) sp) w flat n) :
    w = ⟨[(sp,.number)],[(path,use.text)]⟩ := by
  generalize eq : _root_.Surface.Expr.mk (.path ⟨[use],path⟩) sp = e at tree
  cases tree
  case use r => cases r; cases eq; rfl
  all_goals cases eq

private theorem useMark {xs r sp w n}
    (tree : FlagTail.Use xs (.mk (.unary .not (LocalRef.name r)) sp) w n) :
    w = ⟨[(sp,.flag),(r.ref,.flag)],r.names⟩ := by
  cases r
  cases tree with
  | neg _ inner =>
    unfold LocalRef.name at inner
    generalize eq : Expr.mk _ _ = e at inner
    cases inner
    case path p _ => cases p; cases eq; rfl
    case neg => cases eq

private theorem blockMark {s h st ss e b sp w}
    (guard : Guard s h (.mk (.block (.mk (st :: ss) e b)) sp) w) :
    ∃ u, FlagTail.Tree [] (st :: ss) e u ∧ w = u.mark sp .flag := by
  cases guard with
  | plain tree => cases tree
  | block _ _ tree => exact ⟨_,tree,rfl⟩

theorem positions {s h chain w} (plan : Plan s h ⟨180,184⟩ (guards chain) w) :
    w = marks chain := by
  cases chain with
  | false =>
    cases plan with | guard head tail =>
    cases tail
    obtain ⟨_,tree,rfl⟩ := blockMark head
    obtain ⟨_,_,_,_,rfl,alt⟩ := unstep (b := literal) (r := Seq.useAt "x" 142) tree
    rcases alt with ⟨bad,_⟩ | ⟨init,rest⟩
    · cases bad
    cases init
    case test bad => cases bad
    cases rest with | done tail =>
    rw [useMark (r := Seq.useAt "x" 142) tail]
    rfl
  | true =>
    cases plan with | guard head tail =>
    cases tail
    obtain ⟨_,tree,rfl⟩ := blockMark head
    obtain ⟨_,_,_,_,rfl,alt⟩ := unstep (b := first) (r := Seq.useAt "x" 163) tree
    rcases alt with ⟨a,rest⟩ | ⟨bad,_⟩
    · cases a
      obtain ⟨_,_,_,_,rfl,alt⟩ := unstep (b := shadow) (r := Seq.useAt "x" 163) rest
      rcases alt with ⟨bad,_⟩ | ⟨init,more⟩
      · cases bad <;> rename_i op _ _ _ <;> rcases op with bad | bad <;> contradiction
      cases init with | test cmp =>
      cases cmp with | compare _ _ l r =>
      cases r
      have mark := localMark l
      rw [mark]
      generalize eq : copy.stmt = st at more
      cases more with | step b value _ last =>
      cases b
      unfold copy Sequential.Binding.stmt at eq
      cases eq
      cases last with | done tail =>
      rw [useMark (r := Seq.useAt "x" 159) value,useMark (r := Seq.useAt "x" 163) tail]
      rfl
    · cases bad with | test t => cases t

end Pipeline.Surface.Tr.Fragment.Witness.FlagGuard
