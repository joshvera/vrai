import Pipeline.Surface.Tr.FragmentFlagWitness

/-! # Experimental F0019 / #248, connective suffixes after typed shadowing -/

namespace Pipeline.Surface.Tr.Fragment.Witness.LinkGuard
open _root_.Surface LocalTail
open Compare (graphWith fileWith stepWith)
open LocalGuard (first)
open FlagGuard (shadow)
open LocalGuards.Links (Conditions Guard Plan Coverage)

def both (a : Nat) : SExpr :=
  .mk (.binary .and (ref "x" a) (ref "x" (a+2))) ⟨a,a+3⟩

def again : Sequential.Binding :=
  { FlagGuard.copy with value := both 158, span := ⟨151,162⟩ }

def guards : Bool → List SStmt
  | false => [.require (.mk (.block (.mk [first.stmt,shadow.stmt]
      (both 162) ⟨125,166⟩)) ⟨125,166⟩) ⟨116,167⟩]
  | true => [.require (.mk (.block (.mk [first.stmt,shadow.stmt,again.stmt]
      (.mk (.binary .and (both 163) (ref "x" 167)) ⟨163,168⟩)
        ⟨125,170⟩)) ⟨125,170⟩) ⟨116,171⟩]

def graph (chain : Bool) := graphWith (guards chain)
def stepHeader (chain : Bool) := stepWith (guards chain)

theorem valid (chain : Bool) : ∃ src, Valid (graph chain) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases chain <;> decide +kernel

/-- Before the Boolean binding both conjuncts still see the integer.
Without any preceding binding the initializer is unbound. -/
def invalid (before : Bool) :=
  let bs := if before then [first.stmt,{shadow with value := both 146}.stmt] else [again.stmt]
  graphWith [.require (.mk (.block (.mk bs (both 163) ⟨125,170⟩))
    ⟨125,170⟩) ⟨116,171⟩]

theorem rejected (before : Bool) :
    wellFormed (invalid before) ∧ (read (invalid before) "demo").isNone := by
  cases before <;> decide +kernel

private theorem pair {xs} (a) (hit : "x" ∈ xs) :
    ∃ w f, LinkTail.Formula xs (both a) w f 2 :=
  ⟨_,_,.conj _ (.path (Seq.useAt "x" a) hit) (.path (Seq.useAt "x" (a+2)) hit)⟩

theorem forms (chain : Bool) : Conditions (guards chain) := by
  cases chain <;> simp only [guards,Conditions,List.forall_mem_cons,List.not_mem_nil]
  · obtain ⟨_,_,t⟩ := pair (xs := ["x"]) 162 (.head _)
    exact ⟨⟨_,_,rfl,.block _ _ (.step first trivial (.lit _ _)
      (.start shadow (.test (.compare _ (.inl rfl) (.use (Seq.useAt "x" 146) trivial) (.lit _ _)))
        (.done t trivial)))⟩,fun _ bad => bad.elim⟩
  · obtain ⟨_,_,i⟩ := pair (xs := ["x"]) 158 (.head _)
    obtain ⟨_,_,l⟩ := pair (xs := ["x","x"]) 163 (.head _)
    exact ⟨⟨_,_,rfl,.block _ _ (.step first trivial (.lit _ _)
      (.start shadow (.test (.compare _ (.inl rfl) (.use (Seq.useAt "x" 146) trivial) (.lit _ _)))
        (.step again i trivial
          (.done (.conj _ l (.path (Seq.useAt "x" 167) (.head _))) trivial))))⟩,fun _ bad => bad.elim⟩

theorem cover {ss} (ok : Conditions ss) : Coverage (graphWith ss) := by
  intro f mem
  obtain rfl : f = fileWith ss := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := LocalGuards.Links.previous (FlagGuard.coverage false)
    (fileWith (FlagGuard.guards false)) (.head _)
  exact ⟨prev _ (.head _),.inr ⟨rfl,ss,⟨180,184⟩,⟨112,233⟩,rfl,ok⟩,
    prev _ (.tail _ (.tail _ (.head _))),prev _ (.tail _ (.tail _ (.tail _ (.head _)))),
    fun _ bad => bad.elim⟩

theorem coverage (chain : Bool) : Coverage (graph chain) := cover (forms chain)

/-- Both orders of a grouped local named None. The lexical lookup hits,
but the checker still visits y first when the group occurs on the left. -/
def noneBinding : Sequential.Binding :=
  ⟨ident "None" 131,⟨131,135⟩,⟨131,135⟩,.mk (.bool true) ⟨137,141⟩,⟨127,142⟩⟩

def yBinding : Sequential.Binding :=
  ⟨ident "y" 147,⟨147,148⟩,⟨147,148⟩,
    .mk (.binary .and (ref "None" 150) (.mk (.bool false) ⟨156,161⟩)) ⟨150,161⟩,⟨143,162⟩⟩

def equalTail (rev : Bool) : SExpr :=
  let group := fun p => _root_.Surface.Expr.mk (.block (.mk [] (ref "None" (p+1)) ⟨p,p+6⟩)) ⟨p,p+6⟩
  let l := if rev then group 163 else ref "y" 163
  let r := if rev then ref "y" 171 else group 166
  .mk (.unary .not (.mk (.binary .eq l r) ⟨163,172⟩)) ⟨162,172⟩

def grouped (rev : Bool) : List SStmt :=
  [.require (.mk (.block (.mk [noneBinding.stmt,yBinding.stmt] (equalTail rev)
    ⟨125,174⟩)) ⟨125,174⟩) ⟨116,176⟩]

def ordered (rev : Bool) : Writes :=
  let group := if rev then 163 else 166
  let y := if rev then 171 else 163
  ⟨[(⟨162,172⟩,.flag),(⟨163,172⟩,.flag),(⟨group,group+6⟩,.flag),
    (⟨group+1,group+5⟩,.flag),(⟨y,y+1⟩,.flag)],[(⟨group+1,group+5⟩,"None"),(⟨y,y+1⟩,"y")]⟩

theorem equalityOrder (rev : Bool) :
    LinkTail.Formula ["y","None"] (equalTail rev) (ordered rev) (ordered rev) 4 := by
  cases rev
  · exact .neg _ (.equal _ (.path (Seq.useAt "y" 163) (.head _))
      (.group _ _ (.path (Seq.useAt "None" 167) (.tail _ (.head _)))))
  · exact .neg _ (.equal _ (.group _ _ (.path (Seq.useAt "None" 164) (.tail _ (.head _))))
      (.path (Seq.useAt "y" 171) (.head _)))

theorem groupedInput (rev : Bool) :
    (∃ src, Valid (graphWith (grouped rev)) "demo" src) ∧ Coverage (graphWith (grouped rev)) := by
  constructor
  · simp only [← bounded_iff,← Option.isSome_iff_exists]
    cases rev <;> decide +kernel
  apply cover
  simp only [grouped,Conditions,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨⟨_,_,rfl,.block _ _ (.start noneBinding (.lit _ _)
    (.step yBinding (.conj _ (.path (Seq.useAt "None" 150) (.head _)) (.lit _ _)) trivial
      (.done (equalityOrder rev) trivial)))⟩,fun _ bad => bad.elim⟩

theorem fresh (chain : Bool) : ¬ Guarded.Prior (stepHeader chain) := by
  have shape : (stepHeader chain).2.body =
      .mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  cases chain <;> exact Guarded.outside rfl shape

private theorem oldSuffix {limit xs ss w l r sp}
    (tree : FlagTail.Suffix limit xs ss (.mk (.binary .and l r) sp) w) : False := by
  generalize eq : Expr.mk (.binary .and l r) sp = e at tree
  induction tree with
  | step _ _ _ _ ih => exact ih eq
  | done tail => cases eq; cases tail

private theorem oldFormula {ns ss w l r sp}
    (tree : BoolTail.Tree ns ss (.mk (.binary .and l (LocalRef.name r)) sp) w) : False := by
  generalize eq : Expr.mk (.binary .and l r.name) sp = e at tree
  induction tree with
  | step _ _ _ _ ih => exact ih eq
  | done tail =>
    cases eq
    cases tail with
    | test cmp => cases cmp with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
    | conj _ _ rhs => cases rhs with | test cmp => cases cmp

private theorem oldTree {ns ss w l r sp}
    (tree : FlagTail.Tree ns ss (.mk (.binary .and l (LocalRef.name r)) sp) w) : False := by
  generalize eq : Expr.mk (.binary .and l r.name) sp = e at tree
  induction tree with
  | previous old => cases eq; exact oldFormula old
  | step _ _ _ _ ih => exact ih eq
  | start _ _ rest => cases eq; exact oldSuffix rest

private theorem oldBlock {st ss l r root b sp q}
    (old : LocalGuards.Flags.Conditions [.require (.mk (.block
      (.mk (st :: ss) (.mk (.binary .and l (LocalRef.name r)) root) b)) sp) q]) : False := by
  obtain ⟨_,_,eq,tree⟩ := old _ (.head _)
  cases eq
  cases tree with
  | plain t => cases t
  | block _ _ t => exact oldTree t

theorem outside (chain : Bool) : ¬ LocalGuards.Flags.Coverage (graph chain) := by
  intro old
  obtain ⟨_,ss,sp,b,body,conditions⟩ :=
    (old _ (.head _) (stepHeader chain) (.tail _ (.head _))).resolve_left (fresh chain)
  change _root_.Surface.Block.mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  cases chain
  · exact oldBlock (r := Seq.useAt "x" 164) conditions
  · exact oldBlock (r := Seq.useAt "x" 167) conditions

/-- Writes are in reverse execution order. The nested conjunction
at 163..166 is flattened, while the initializer at 158..161 is recorded. -/
def marks : Bool → Writes
  | false => ⟨[(⟨180,184⟩,.state),(⟨125,166⟩,.flag),(⟨162,165⟩,.flag),(⟨164,165⟩,.flag),
      (⟨162,163⟩,.flag),(⟨146,149⟩,.flag),(⟨148,149⟩,.number),
      (⟨146,147⟩,.number),(⟨135,136⟩,.number)],
      [(⟨164,165⟩,"x"),(⟨162,163⟩,"x"),(⟨146,147⟩,"x")]⟩
  | true => ⟨[(⟨180,184⟩,.state),(⟨125,170⟩,.flag),(⟨163,168⟩,.flag),(⟨167,168⟩,.flag),
      (⟨165,166⟩,.flag),(⟨163,164⟩,.flag),(⟨158,161⟩,.flag),(⟨160,161⟩,.flag),
      (⟨158,159⟩,.flag),(⟨146,149⟩,.flag),(⟨148,149⟩,.number),
      (⟨146,147⟩,.number),(⟨135,136⟩,.number)],
      [(⟨167,168⟩,"x"),(⟨165,166⟩,"x"),(⟨163,164⟩,"x"),(⟨160,161⟩,"x"),
       (⟨158,159⟩,"x"),(⟨146,147⟩,"x")]⟩

private theorem unstep {ns ss w l r sp} {b : Sequential.Binding}
    (tree : LinkTail.Tree ns (b.stmt :: ss) (.mk (.binary .and l (LocalRef.name r)) sp) w) :
    ∃ u v flat n, w = u.thenWrite v ∧
      ((Scope.Number Scope.syntaxRule b.value u flat n ∧
        LinkTail.Tree (b.binder.text :: ns) ss (.mk (.binary .and l r.name) sp) v) ∨
       (BoolTail.Formula ns Scope.syntaxRule b.value u flat n ∧
        LinkTail.Suffix (fun _ => True) [b.binder.text] ss (.mk (.binary .and l r.name) sp) v)) := by
  generalize eq : b.stmt = st at tree
  cases tree with
  | previous old => exact (oldTree old).elim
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

private theorem pathMark {xs use path sp w f n}
    (tree : LinkTail.Formula xs (.mk (.path ⟨[use],path⟩) sp) w f n) :
    w = ⟨[(sp,.flag)],[(path,use.text)]⟩ ∧ f = w := by
  generalize eq : _root_.Surface.Expr.mk (.path ⟨[use],path⟩) sp = e at tree
  cases tree
  case path r _ => cases r; cases eq; exact ⟨rfl,rfl⟩
  all_goals cases eq

private theorem pairMark {xs a w f n} (tree : LinkTail.Formula xs (both a) w f n) :
    f = ⟨[(⟨a+2,a+3⟩,.flag),(⟨a,a+1⟩,.flag)],[(⟨a+2,a+3⟩,"x"),(⟨a,a+1⟩,"x")]⟩ ∧
    w = f.mark ⟨a,a+3⟩ .flag := by
  cases tree with
  | conj _ left right =>
    obtain ⟨rfl,rfl⟩ := pathMark left
    obtain ⟨rfl,_⟩ := pathMark right
    exact ⟨rfl,rfl⟩

private theorem startMark {ss l r sp w}
    (tree : LinkTail.Tree [] (first.stmt :: shadow.stmt :: ss)
      (.mk (.binary .and l (LocalRef.name r)) sp) w) :
    ∃ v, LinkTail.Suffix (fun _ => True) ["x"] ss (.mk (.binary .and l r.name) sp) v ∧
      w = Writes.thenWrite ⟨[(⟨146,149⟩,.flag),(⟨148,149⟩,.number),
        (⟨146,147⟩,.number),(⟨135,136⟩,.number)],[(⟨146,147⟩,"x")]⟩ v := by
  obtain ⟨_,_,_,_,rfl,alt⟩ := unstep (b := first) tree
  rcases alt with ⟨a,rest⟩ | ⟨bad,_⟩
  · cases a
    obtain ⟨_,_,_,_,rfl,alt⟩ := unstep (b := shadow) rest
    rcases alt with ⟨bad,_⟩ | ⟨init,more⟩
    · cases bad <;> rename_i op _ _ _ <;> rcases op with bad | bad <;> contradiction
    cases init with | test cmp =>
    cases cmp with | compare _ _ l r =>
    cases r
    rw [localMark l]
    exact ⟨_,more,by simp [Writes.thenWrite,Writes.mark,List.append_assoc]; exact ⟨rfl,rfl⟩⟩
  · cases bad with | test t => cases t

private theorem blockMark {s h st ss e b sp w}
    (guard : Guard s h (.mk (.block (.mk (st :: ss) e b)) sp) w) :
    ∃ u, LinkTail.Tree [] (st :: ss) e u ∧ w = u.mark sp .flag := by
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
    obtain ⟨_,last,rfl⟩ := startMark (r := Seq.useAt "x" 164) tree
    cases last with | done tail =>
    obtain ⟨rfl,rfl⟩ := pairMark (a := 162) tail
    rfl
  | true =>
    cases plan with | guard head tail =>
    cases tail
    obtain ⟨_,tree,rfl⟩ := blockMark head
    obtain ⟨_,more,rfl⟩ := startMark (r := Seq.useAt "x" 167) tree
    generalize eq : again.stmt = st at more
    cases more with | step b value _ last =>
    cases b
    unfold again Sequential.Binding.stmt at eq
    cases eq
    cases last with | done tail =>
    cases tail with | conj _ left right =>
    obtain ⟨rfl,rfl⟩ := pairMark (a := 158) value
    rw [(pairMark (a := 163) left).1,(pathMark right).1]
    rfl

end Pipeline.Surface.Tr.Fragment.Witness.LinkGuard
