import Pipeline.Surface.Tr.FragmentBlendWitness
import Pipeline.Surface.Tr.FragmentNumericPrefix

/-! # Experimental F0019 / #248, mixed formula leaves and repeated reads -/

namespace Pipeline.Surface.Tr.Fragment.Witness.LeafGuard
open _root_.Surface LocalTail
open Compare (graphWith fileWith stepWith)
open FlagGuard (literal)
open BlendGuard (second)
open LocalGuards.Leaves (Conditions Guard Plan Coverage)

def pair (a : Nat) (x y : String) : SExpr :=
  .mk (.binary .and (ref x a) (.mk (.binary .lt (ref y (a+2))
    (.mk (.int 2) ⟨a+4,a+5⟩)) ⟨a+2,a+5⟩)) ⟨a,a+5⟩

def shadow : Sequential.Binding :=
  ⟨ident "x" 155,⟨155,156⟩,⟨155,156⟩,pair 158 "x" "y",⟨152,164⟩⟩

def simple (x y : String) : List SStmt :=
  [.require (.mk (.block (.mk [literal.stmt,(second "y").stmt]
    (pair 153 x y) ⟨125,159⟩)) ⟨125,159⟩) ⟨116,160⟩]

def guards : Bool → List SStmt
  | false => simple "x" "y"
  | true => [.require (.mk (.block (.mk [literal.stmt,(second "y").stmt,shadow.stmt]
      (.mk (.binary .and (pair 165 "x" "y") (ref "x" 171)) ⟨165,172⟩)
      ⟨125,175⟩)) ⟨125,175⟩) ⟨116,176⟩]

def graph (chain : Bool) := graphWith (guards chain)
def stepHeader (chain : Bool) := stepWith (guards chain)

theorem valid (chain : Bool) : ∃ src, Valid (graph chain) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases chain <;> decide +kernel

/-- Each neighbor changes just one reference to a visible name of the other sort. -/
def invalid (lhs : Bool) := graphWith (if lhs then simple "y" "y" else simple "x" "x")

theorem rejected (lhs : Bool) :
    wellFormed (invalid lhs) ∧ (read (invalid lhs) "demo").isNone := by
  cases lhs <;> decide +kernel

def leaves (a : Nat) : Writes :=
  ⟨[(⟨a+2,a+5⟩,.flag),(⟨a+4,a+5⟩,.number),(⟨a+2,a+3⟩,.number),(⟨a,a+1⟩,.flag)],
    [(⟨a+2,a+3⟩,"y"),(⟨a,a+1⟩,"x")]⟩

theorem paired {ρ : DualTail.Context} (a) (x : "x" ∈ ρ .flag) (y : "y" ∈ ρ .num) :
    Fusion.Formula ρ (pair a "x" "y") ((leaves a).mark ⟨a,a+5⟩ .flag) (leaves a) 3 :=
  .conj _ (.path (Seq.useAt "x" a) x)
    (.test (.compare _ (.inl rfl) (.use (Seq.useAt "y" (a+2)) y) (.lit _ _)))

theorem forms (chain : Bool) : Conditions (guards chain) := by
  cases chain <;> simp only [guards,simple,Conditions,List.forall_mem_cons,List.not_mem_nil]
  · exact ⟨⟨_,_,rfl,.block _ _ (.mixed
      (.step literal (.flag (.lit _ _)) trivial
        (.step (second "y") (.num (.lit _ _)) trivial
          (.done (.flag (paired 153 (by decide) (by decide))) trivial))))⟩,fun _ bad => bad.elim⟩
  · exact ⟨⟨_,_,rfl,.block _ _ (.mixed
      (.step literal (.flag (.lit _ _)) trivial
        (.step (second "y") (.num (.lit _ _)) trivial
          (.step shadow (.flag (paired 158 (by decide) (by decide))) trivial
            (.done (.flag (.conj _ (paired 165 (by decide) (by decide))
              (.path (Seq.useAt "x" 171) (.head _)))) trivial)))))⟩,fun _ bad => bad.elim⟩

theorem cover {ss} (ok : Conditions ss) : Coverage (graphWith ss) := by
  intro f mem
  obtain rfl : f = fileWith ss := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := LocalGuards.Leaves.previous (BlendGuard.coverage false)
    (fileWith (BlendGuard.guards false)) (.head _)
  exact ⟨prev _ (.head _),.inr ⟨rfl,ss,⟨180,184⟩,⟨112,233⟩,rfl,ok⟩,
    prev _ (.tail _ (.tail _ (.head _))),prev _ (.tail _ (.tail _ (.tail _ (.head _)))),
    fun _ bad => bad.elim⟩

/-- Instantiate the source-only prefix test without specifying any
recordings or the resulting local context. -/
theorem coverNumbers {bs : List Sequential.Binding} {l r : SExpr}
    (x : LocalRef) (cmp root body sp st : Span)
    (ok : Fusion.testAfter (DualTail.push DualTail.empty "x" .flag) bs x.use.text l r) :
    Coverage (graphWith [.require (.mk (.block (.mk
      (literal.stmt :: bs.map Sequential.Binding.stmt)
      (.mk (.binary .and x.name (.mk (.binary .lt l r) cmp)) root) body)) sp) st]) := by
  obtain ⟨_,more⟩ := Fusion.Chain.of_testAfter x cmp root ok
  apply cover
  simp only [Conditions,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨⟨_,_,rfl,.block _ _ (.mixed
    (.step literal (.flag (.lit _ _)) trivial more))⟩,fun _ bad => bad.elim⟩

theorem coverage (chain : Bool) : Coverage (graph chain) := cover (forms chain)

theorem fresh (chain : Bool) : ¬ Guarded.Prior (stepHeader chain) := by
  have shape : (stepHeader chain).2.body =
      .mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  cases chain <;> exact Guarded.outside rfl shape

/-- With a Boolean local named None, equality visits the integer test
first in either spelling. The translator still emits source order. -/
def other : Sequential.Binding :=
  ⟨ident "y" 147,⟨147,148⟩,⟨147,148⟩,.mk (.int 1) ⟨151,152⟩,⟨143,153⟩⟩

def equalTail (rev : Bool) : SExpr :=
  let group := fun p => Expr.mk (.block (.mk [] (ref "None" (p+1)) ⟨p,p+6⟩)) ⟨p,p+6⟩
  let test := fun p => Expr.mk (.binary .eq (ref "y" p) (.mk (.int 2) ⟨p+2,p+3⟩)) ⟨p,p+3⟩
  let l := if rev then group 155 else test 155
  let r := if rev then test 163 else group 160
  .mk (.unary .not (.mk (.binary .eq l r) ⟨155,166⟩)) ⟨154,166⟩

def grouped (rev : Bool) : List SStmt :=
  [.require (.mk (.block (.mk [LinkGuard.noneBinding.stmt,other.stmt] (equalTail rev)
    ⟨125,169⟩)) ⟨125,169⟩) ⟨116,170⟩]

def ordered (rev : Bool) : Writes :=
  let a := if rev then 155 else 160
  let b := if rev then 163 else 155
  ⟨[(⟨154,166⟩,.flag),(⟨155,166⟩,.flag),(⟨a,a+6⟩,.flag),(⟨a+1,a+5⟩,.flag),
    (⟨b,b+3⟩,.flag),(⟨b+2,b+3⟩,.number),(⟨b,b+1⟩,.number)],
    [(⟨a+1,a+5⟩,"None"),(⟨b,b+1⟩,"y")]⟩

def scope := DualTail.push (DualTail.push DualTail.empty "None" .flag) "y" .num

theorem equalityOrder (rev : Bool) :
    Fusion.Formula scope (equalTail rev) (ordered rev) (ordered rev) 4 := by
  cases rev
  · exact .neg _ (.equal _
      (.test (.compare _ (.inr ⟨rfl,.inr (by trivial)⟩) (.use (Seq.useAt "y" 155) (by exact .head _)) (.lit _ _)))
      (.group _ _ (.path (Seq.useAt "None" 161) (by decide))))
  · exact .neg _ (.equal _ (.group _ _ (.path (Seq.useAt "None" 156) (by decide)))
      (.test (.compare _ (.inr ⟨rfl,.inr (by trivial)⟩) (.use (Seq.useAt "y" 163) (by exact .head _)) (.lit _ _))))

theorem groupedInput (rev : Bool) :
    (∃ src, Valid (graphWith (grouped rev)) "demo" src) ∧ Coverage (graphWith (grouped rev)) := by
  constructor
  · simp only [← bounded_iff,← Option.isSome_iff_exists]
    cases rev <;> decide +kernel
  apply cover
  simp only [grouped,Conditions,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨⟨_,_,rfl,.block _ _ (.mixed
    (.step LinkGuard.noneBinding (.flag (.lit _ _)) trivial
      (.step other (.num (.lit _ _)) trivial
        (.done (.flag (equalityOrder rev)) trivial))))⟩,fun _ bad => bad.elim⟩

theorem oldPrefix {ss e w}
    (tree : LinkTail.Tree [] (literal.stmt :: (second "y").stmt :: ss) e w) : False := by
  generalize eq : literal.stmt = st at tree
  cases tree with
  | previous old =>
    cases old with
    | previous prev =>
      cases prev with | step b _ init =>
      cases b; unfold literal LocalGuard.first Sequential.Binding.stmt at eq; cases eq; cases init
    | step b _ init =>
      cases b; unfold literal LocalGuard.first Sequential.Binding.stmt at eq; cases eq; cases init
    | start _ _ rest =>
      generalize eq' : (second "y").stmt = st' at rest
      cases rest with | step b init =>
      cases b; unfold second Sequential.Binding.stmt at eq'; cases eq'; cases init
  | step b _ init =>
    cases b; unfold literal LocalGuard.first Sequential.Binding.stmt at eq; cases eq; cases init
  | start _ _ rest =>
    generalize eq' : (second "y").stmt = st' at rest
    cases rest with | step b init =>
    cases b; unfold second Sequential.Binding.stmt at eq'; cases eq'; cases init

private theorem oldTail {chain : Bool} {w} (tree : DualTail.Tree
    (literal.stmt :: (second "y").stmt :: (if chain then [shadow.stmt] else []))
    (if chain then .mk (.binary .and (pair 165 "x" "y") (ref "x" 171)) ⟨165,172⟩
     else pair 153 "x" "y") w) : False := by
  cases tree with
  | previous old => exact oldPrefix old
  | mixed old =>
    generalize eq : literal.stmt = st at old
    cases old with | step _ _ _ more =>
    generalize eq' : (second "y").stmt = st' at more
    cases more with | step _ _ _ last =>
    cases chain
    · cases last with | done tail =>
      cases tail with
      | test t => cases t with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
      | flag t => cases t with | conj _ _ r => cases r
    · change DualTail.Chain _ _ [shadow.stmt] _ _ at last
      generalize eq'' : shadow.stmt = st'' at last
      cases last with | step _ _ _ final =>
      cases final with | done tail =>
      cases tail with
      | test t => cases t with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
      | flag t =>
        cases t with | conj _ l _ =>
        cases l with | conj _ _ r => cases r

theorem outside (chain : Bool) : ¬ LocalGuards.Blend.Coverage (graph chain) := by
  intro old
  obtain ⟨_,ss,sp,b,body,conditions⟩ :=
    (old _ (.head _) (stepHeader chain) (.tail _ (.head _))).resolve_left (fresh chain)
  change _root_.Surface.Block.mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  cases chain <;> obtain ⟨_,_,eq,form⟩ := conditions _ (.head _) <;> cases eq
  · cases form with
    | plain t => cases t
    | block _ _ tree => exact oldTail (chain := false) tree
  · cases form with
    | plain t => cases t
    | block _ _ tree => exact oldTail (chain := true) tree

/-- Writes are in reverse visit order. The initializer at 158 has a
root. The matching conjunction at 165 lies on a flattened left spine. -/
def marks : Bool → Writes
  | false => ⟨[(⟨180,184⟩,.state),(⟨125,159⟩,.flag),(⟨153,158⟩,.flag),
      (⟨155,158⟩,.flag),(⟨157,158⟩,.number),(⟨155,156⟩,.number),
      (⟨153,154⟩,.flag),(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],
      [(⟨155,156⟩,"y"),(⟨153,154⟩,"x")]⟩
  | true => ⟨[(⟨180,184⟩,.state),(⟨125,175⟩,.flag),(⟨165,172⟩,.flag),(⟨171,172⟩,.flag),
      (⟨167,170⟩,.flag),(⟨169,170⟩,.number),(⟨167,168⟩,.number),(⟨165,166⟩,.flag),
      (⟨158,163⟩,.flag),(⟨160,163⟩,.flag),(⟨162,163⟩,.number),
      (⟨160,161⟩,.number),(⟨158,159⟩,.flag),(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],
      [(⟨171,172⟩,"x"),(⟨167,168⟩,"y"),(⟨165,166⟩,"x"),(⟨160,161⟩,"y"),(⟨158,159⟩,"x")]⟩

theorem split {ρ ss e w} {b : Sequential.Binding}
    (tree : Fusion.Chain (fun _ => True) ρ (b.stmt :: ss) e w) :
    ∃ k u v n, Fusion.Value ρ k b.value u n ∧
      Fusion.Chain (fun _ => True) (DualTail.push ρ b.binder.text k) ss e v ∧ w = u.thenWrite v := by
  generalize eq : b.stmt = st at tree
  cases tree with | step a init _ rest =>
  cases b; cases a; cases eq
  exact ⟨_,_,_,_,init,rest,rfl⟩

private theorem localMark {rule use path sp w flat n}
    (tree : Scope.Number rule (.mk (.path ⟨[use],path⟩) sp) w flat n) :
    w = ⟨[(sp,.number)],[(path,use.text)]⟩ := by
  generalize eq : _root_.Surface.Expr.mk (.path ⟨[use],path⟩) sp = e at tree
  cases tree
  case use r _ => cases r; cases eq; rfl
  all_goals cases eq

theorem pathMark {xs use path sp w f n}
    (tree : Fusion.Formula xs (.mk (.path ⟨[use],path⟩) sp) w f n) :
    w = ⟨[(sp,.flag)],[(path,use.text)]⟩ ∧ f = w := by
  generalize eq : _root_.Surface.Expr.mk (.path ⟨[use],path⟩) sp = e at tree
  cases tree
  case test cmp => cases eq; cases cmp
  case path r _ => cases r; cases eq; exact ⟨rfl,rfl⟩
  all_goals cases eq

private theorem pairMark {ρ a w f n} (tree : Fusion.Formula ρ (pair a "x" "y") w f n) :
    f = leaves a ∧ w = f.mark ⟨a,a+5⟩ .flag := by
  cases tree with
  | wrapped _ op => rcases op with h | h <;> contradiction
  | test t => cases t with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
  | conj _ left right =>
    obtain ⟨rfl,rfl⟩ := pathMark left
    cases right with
    | wrapped _ _ bad => contradiction
    | test cmp =>
      cases cmp with | compare _ _ l r =>
      cases r
      rw [localMark l]
      exact ⟨rfl,rfl⟩

theorem prefixMarks {ss e b sp w s h}
    (guard : Guard s h (.mk (.block (.mk (literal.stmt :: (second "y").stmt :: ss) e b)) sp) w)
    (exclude : ∀ u, DualTail.Tree (literal.stmt :: (second "y").stmt :: ss) e u → False) :
    ∃ ρ v, Fusion.Chain (fun _ => True) ρ ss e v ∧
      w = (Writes.thenWrite ⟨[(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],[]⟩ v).mark sp .flag := by
  cases guard with
  | plain t => cases t
  | block _ _ tree =>
    cases tree with
    | previous old => exact (exclude _ old).elim
    | mixed chain =>
      obtain ⟨_,_,_,_,init,more,rfl⟩ := split (b := literal) chain
      cases init <;> rename_i a <;> cases a
      case wrapped.number => contradiction
      case flag.test cmp => cases cmp
      obtain ⟨_,_,_,_,init,last,rfl⟩ := split (b := second "y") more
      cases init <;> rename_i a <;> cases a
      case wrapped.number => contradiction
      case flag.test cmp => cases cmp
      exact ⟨_,_,last,by simp [Writes.thenWrite,Writes.mark,List.append_assoc]⟩

theorem positions {s h chain w} (plan : Plan s h ⟨180,184⟩ (guards chain) w) :
    w = marks chain := by
  cases chain with
  | false =>
    cases plan with | guard head tail =>
    cases tail
    obtain ⟨_,_,more,rfl⟩ := prefixMarks head (fun _ => oldTail (chain := false))
    cases more with | done tail =>
    cases tail with | flag t =>
    obtain ⟨rfl,rfl⟩ := pairMark (a := 153) t
    rfl
  | true =>
    cases plan with | guard head tail =>
    cases tail
    obtain ⟨_,_,more,rfl⟩ := prefixMarks head (fun _ => oldTail (chain := true))
    obtain ⟨_,_,_,_,init,last,rfl⟩ := split (b := shadow) more
    cases init with
    | wrapped bad => contradiction
    | num bad => cases bad <;> rename_i op _ _ _ <;> rcases op with bad | bad <;> contradiction
    | flag t =>
      obtain ⟨rfl,rfl⟩ := pairMark (a := 158) t
      cases last with | done tail =>
      cases tail with | flag t =>
      cases t with
      | wrapped _ op => rcases op with h | h <;> contradiction
      | test cmp => cases cmp with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
      | conj _ left right =>
        rw [(pairMark (a := 165) left).1,(pathMark right).1]
        rfl

end Pipeline.Surface.Tr.Fragment.Witness.LeafGuard

namespace Pipeline.Surface.Tr.Fragment.Witness.SideGuard
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open FlagGuard (literal)
open BlendGuard (second)
open LocalGuards.Leaves (Conditions Plan Coverage)

def wrap (e : SExpr) (sp : Span) : SExpr := .mk (.block (.mk [] e sp)) sp

def tail (rev : Bool) (x y : String) : SExpr :=
  let a := if rev then 157 else 155
  let name := wrap (ref y (a+1)) ⟨a,a+3⟩
  let num := Expr.mk (.int 2) (if rev then ⟨155,156⟩ else ⟨159,160⟩)
  .mk (.binary .and (ref x 153)
    (.mk (.binary .lt (if rev then num else name) (if rev then name else num)) ⟨155,160⟩)) ⟨153,160⟩

def block (rev : Bool) (x y : String) : List SStmt :=
  [.require (.mk (.block (.mk [literal.stmt,(second "y").stmt] (tail rev x y)
    ⟨125,162⟩)) ⟨125,162⟩) ⟨116,163⟩]

def guards (rev : Bool) := block rev "x" "y"
def graph (rev : Bool) := graphWith (guards rev)
def stepHeader (rev : Bool) := stepWith (guards rev)

theorem valid (rev : Bool) : ∃ src, Valid (graph rev) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases rev <;> decide +kernel

def invalid (rev flag : Bool) := graphWith (if flag then block rev "y" "y" else block rev "x" "x")

theorem rejected (rev flag : Bool) :
    wellFormed (invalid rev flag) ∧ (read (invalid rev flag) "demo").isNone := by
  cases rev <;> cases flag <;> decide +kernel

theorem fresh (rev : Bool) : ¬ Guarded.Prior (stepHeader rev) := by
  have shape : (stepHeader rev).2.body =
      .mk (guards rev) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  cases rev <;> exact Guarded.outside rfl shape

/-- The same two local bindings and recording layout are used for
a bare group and for a group nested in arithmetic. -/
def withTest (x : String) (test : SExpr) (stop close : Nat) : List SStmt :=
  [.require (.mk (.block (.mk [literal.stmt,(second "y").stmt]
    (.mk (.binary .and (ref x 153) test) ⟨153,stop⟩)
    ⟨125,close⟩)) ⟨125,close⟩) ⟨116,close+1⟩]

def localsXY := DualTail.push (DualTail.push DualTail.empty "x" .flag) "y" .num

theorem coverTest {test u f n stop close}
    (t : Fusion.Formula localsXY test u f n) :
    Coverage (graphWith (withTest "x" test stop close)) := by
  apply LeafGuard.cover
  simp only [withTest,Conditions,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨⟨_,_,rfl,.block _ _ (.mixed
    (.step literal (.flag (.lit _ _)) trivial
      (.step (second "y") (.num (.lit _ _)) trivial
        (.done (.flag (.conj _ (.path (Seq.useAt "x" 153) (by decide)) t)) trivial))))⟩,
    fun _ bad => bad.elim⟩

private theorem noDual {l r sp stop w} (tree : DualTail.Tree
    [literal.stmt,(second "y").stmt]
      (.mk (.binary .and (ref "x" 153) (.mk (.binary .lt l r) sp)) ⟨153,stop⟩) w) : False := by
  cases tree with
  | previous old => exact LeafGuard.oldPrefix old
  | mixed old =>
    generalize eq : literal.stmt = st at old
    cases old with | step _ _ _ more =>
    generalize eq' : (second "y").stmt = st' at more
    cases more with | step _ _ _ last =>
    cases last with | done val =>
    cases val with
    | test t => cases t with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
    | flag t => cases t with | conj _ _ r => cases r

def withMarks (u : Writes) (stop close : Nat) : Writes :=
  ⟨[(⟨180,184⟩,.state),(⟨125,close⟩,.flag),(⟨153,stop⟩,.flag)] ++ u.types ++
    [(⟨153,154⟩,.flag),(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],
    u.names ++ [(⟨153,154⟩,"x")]⟩

theorem ltMarks {s h l r sp u f n stop close w}
    (t : Fusion.Formula localsXY (.mk (.binary .lt l r) sp) u f n)
    (plan : Plan s h ⟨180,184⟩ (withTest "x" (.mk (.binary .lt l r) sp) stop close) w) :
    w = withMarks u stop close := by
  cases plan with | guard head last =>
  cases last
  obtain ⟨_,_,more,rfl⟩ := LeafGuard.prefixMarks head (fun _ => noDual)
  cases more with | done val =>
  cases val with | flag tree =>
  cases tree with
  | test cmp => cases cmp with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
  | wrapped _ op => rcases op with h | h <;> contradiction
  | conj _ left right =>
    obtain ⟨rfl,rfl⟩ := LeafGuard.pathMark left
    rw [right.lt_unique t]
    simp [withMarks,Writes.mark,Writes.thenWrite]
    exact ⟨rfl,rfl⟩

private theorem simpleTest (rev : Bool) :
    let a := if rev then 157 else 155
    let b := if rev then 155 else 159
    let name := wrap (ref "y" (a+1)) ⟨a,a+3⟩
    let num := Expr.mk (.int 2) ⟨b,b+1⟩
    let u : Writes := ⟨[(⟨155,160⟩,.flag),(⟨b,b+1⟩,.number),(⟨a,a+3⟩,.number),
      (⟨a+1,a+2⟩,.number)],[(⟨a+1,a+2⟩,"y")]⟩
    Fusion.Formula localsXY (.mk (.binary .lt (if rev then num else name)
      (if rev then name else num)) ⟨155,160⟩) u u 3 := by
  cases rev
  · exact .wrapped _ (.inl rfl) rfl (.group _ _ (.number (.use (Seq.useAt "y" 156) (by exact .head _))))
      (.number (.lit _ _))
  · exact .wrapped _ (.inl rfl) rfl (.number (.lit _ _))
      (.group _ _ (.number (.use (Seq.useAt "y" 158) (by exact .head _))))

theorem coverage (rev : Bool) : Coverage (graph rev) := by
  cases rev
  · exact coverTest (stop := 160) (close := 162) (simpleTest false)
  · exact coverTest (stop := 160) (close := 162) (simpleTest true)

/-- In both orders the checker visits the grouped path before the bare
literal. A group records its own span after the inner local read. -/
def marks (rev : Bool) : Writes :=
  let a := if rev then 157 else 155
  let b := if rev then 155 else 159
  ⟨[(⟨180,184⟩,.state),(⟨125,162⟩,.flag),(⟨153,160⟩,.flag),
    (⟨155,160⟩,.flag),(⟨b,b+1⟩,.number),(⟨a,a+3⟩,.number),(⟨a+1,a+2⟩,.number),
    (⟨153,154⟩,.flag),(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],
    [(⟨a+1,a+2⟩,"y"),(⟨153,154⟩,"x")]⟩

theorem positions {s h rev w} (plan : Plan s h ⟨180,184⟩ (guards rev) w) :
    w = marks rev := by
  cases rev
  · exact ltMarks (stop := 160) (close := 162) (simpleTest false) plan
  · exact ltMarks (stop := 160) (close := 162) (simpleTest true) plan

/-- The context probe passes through two scopes to a numeric local
called None. In either spelling the other group must run first. -/
def copy : Sequential.Binding :=
  ⟨ident "None" 155,⟨155,159⟩,⟨155,159⟩,ref "y" 160,⟨152,162⟩⟩

def nestedTail (rev : Bool) : SExpr :=
  let a := if rev then 169 else 165
  let b := if rev then 165 else 174
  let u := wrap (wrap (ref "None" (a+2)) ⟨a+1,a+7⟩) ⟨a,a+8⟩
  let v := wrap (ref "y" (b+1)) ⟨b,b+3⟩
  .mk (.binary .and (ref "x" 163)
    (.mk (.binary .eq (if rev then v else u) (if rev then u else v)) ⟨165,177⟩)) ⟨163,177⟩

def nested (rev : Bool) : List SStmt :=
  [.require (.mk (.block (.mk [literal.stmt,(second "y").stmt,copy.stmt] (nestedTail rev)
    ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

def ordered (rev : Bool) : Writes :=
  let a := if rev then 169 else 165
  let b := if rev then 165 else 174
  ⟨[(⟨165,177⟩,.flag),(⟨a,a+8⟩,.number),(⟨a+1,a+7⟩,.number),
    (⟨a+2,a+6⟩,.number),(⟨b,b+3⟩,.number),(⟨b+1,b+2⟩,.number),(⟨163,164⟩,.flag)],
    [(⟨a+2,a+6⟩,"None"),(⟨b+1,b+2⟩,"y"),(⟨163,164⟩,"x")]⟩

def scope := DualTail.push (DualTail.push (DualTail.push DualTail.empty "x" .flag) "y" .num) "None" .num

theorem equalityOrder (rev : Bool) :
    Fusion.Formula scope (nestedTail rev) ((ordered rev).mark ⟨163,177⟩ .flag) (ordered rev) 5 := by
  cases rev
  · exact .conj _ (.path (Seq.useAt "x" 163) (by decide)) (.wrapped _ (.inr rfl) rfl
      (.group _ _ (.group _ _ (.number (.use (Seq.useAt "None" 167) (by exact .head _)))))
      (.group _ _ (.number (.use (Seq.useAt "y" 175) (by exact .tail _ (.head _))))))
  · exact .conj _ (.path (Seq.useAt "x" 163) (by decide)) (.wrapped _ (.inr rfl) rfl
      (.group _ _ (.number (.use (Seq.useAt "y" 166) (by exact .tail _ (.head _)))))
      (.group _ _ (.group _ _ (.number (.use (Seq.useAt "None" 171) (by exact .head _))))))

theorem nestedInput (rev : Bool) :
    (∃ src, Valid (graphWith (nested rev)) "demo" src) ∧ Coverage (graphWith (nested rev)) := by
  constructor
  · simp only [← bounded_iff,← Option.isSome_iff_exists]
    cases rev <;> decide +kernel
  apply LeafGuard.cover
  simp only [nested,Conditions,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨⟨_,_,rfl,.block _ _ (.mixed
    (.step literal (.flag (.lit _ _)) trivial
      (.step (second "y") (.num (.lit _ _)) trivial
        (.step copy (.num (.use (Seq.useAt "y" 160) (by exact .head _))) trivial
          (.done (.flag (equalityOrder rev)) trivial)))))⟩,fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.SideGuard
