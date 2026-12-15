import Pipeline.Surface.Tr.FragmentLinkWitness

/-! # Experimental F0019 / #248, hiding and recovering typed local spellings -/

namespace Pipeline.Surface.Tr.Fragment.Witness.BlendGuard
open _root_.Surface LocalTail
open Compare (graphWith fileWith stepWith)
open FlagGuard (literal)
open LinkGuard (both)
open LocalGuards.Blend (Conditions Guard Plan Coverage)

def second (y : String) : Sequential.Binding :=
  ⟨ident y 145,⟨145,146⟩,⟨145,146⟩,.mk (.int 1) ⟨149,150⟩,⟨141,151⟩⟩

def third : Sequential.Binding :=
  ⟨ident "x" 155,⟨155,156⟩,⟨155,156⟩,
    .mk (.binary .lt (ref "x" 160) (.mk (.int 2) ⟨162,163⟩)) ⟨160,163⟩,⟨152,164⟩⟩

/-- In the longer case the second x hides a Boolean, then the third x
reads that integer before binding the Boolean result. -/
def block (name : String) : Bool → List SStmt
  | false => [.require (.mk (.block (.mk [literal.stmt,(second name).stmt] (both 153)
      ⟨125,159⟩)) ⟨125,159⟩) ⟨116,160⟩]
  | true => [.require (.mk (.block (.mk [literal.stmt,(second name).stmt,third.stmt]
      (both 166) ⟨125,172⟩)) ⟨125,172⟩) ⟨116,173⟩]

def guards (chain : Bool) := block (if chain then "x" else "y") chain
def graph (chain : Bool) := graphWith (guards chain)
def stepHeader (chain : Bool) := stepWith (guards chain)

theorem valid (chain : Bool) : ∃ src, Valid (graph chain) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases chain <;> decide +kernel

def invalid (chain : Bool) := graphWith (block (if chain then "y" else "x") chain)

theorem rejected (chain : Bool) :
    wellFormed (invalid chain) ∧ (read (invalid chain) "demo").isNone := by
  cases chain <;> decide +kernel

theorem forms (chain : Bool) : Conditions (guards chain) := by
  cases chain <;> simp only [guards,block,Conditions,List.forall_mem_cons,List.not_mem_nil]
  · exact ⟨⟨_,_,rfl,.block _ _ (.mixed
      (.step literal (.flag (.lit _ _)) trivial
        (.step (second "y") (.num (.lit _ _)) trivial
          (.done (.flag (.conj _ (.path (Seq.useAt "x" 153) (by decide))
            (.path (Seq.useAt "x" 155) (by decide)))) trivial))))⟩,fun _ bad => bad.elim⟩
  · exact ⟨⟨_,_,rfl,.block _ _ (.mixed
      (.step literal (.flag (.lit _ _)) trivial
        (.step (second "x") (.num (.lit _ _)) trivial
          (.step third (.test (.compare _ (.inl rfl)
            (.use (Seq.useAt "x" 160) (.head _)) (.lit _ _))) trivial
            (.done (.flag (.conj _ (.path (Seq.useAt "x" 166) (.head _))
              (.path (Seq.useAt "x" 168) (.head _)))) trivial)))))⟩,fun _ bad => bad.elim⟩

theorem cover {ss} (ok : Conditions ss) : Coverage (graphWith ss) := by
  intro f mem
  obtain rfl : f = fileWith ss := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := LocalGuards.Blend.previous (LinkGuard.coverage false)
    (fileWith (LinkGuard.guards false)) (.head _)
  exact ⟨prev _ (.head _),.inr ⟨rfl,ss,⟨180,184⟩,⟨112,233⟩,rfl,ok⟩,
    prev _ (.tail _ (.tail _ (.head _))),prev _ (.tail _ (.tail _ (.tail _ (.head _)))),
    fun _ bad => bad.elim⟩

theorem coverage (chain : Bool) : Coverage (graph chain) := cover (forms chain)

theorem fresh (chain : Bool) : ¬ Guarded.Prior (stepHeader chain) := by
  have shape : (stepHeader chain).2.body =
      .mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  cases chain <;> exact Guarded.outside rfl shape

/-- In the other direction the integer stays visible past a Boolean let. -/
def reverse : List SStmt :=
  [.require (.mk (.block (.mk [LocalGuard.first.stmt,
    {second "y" with value := .mk (.bool true) ⟨149,153⟩, span := ⟨141,154⟩}.stmt]
    (.mk (.binary .lt (ref "x" 155) (.mk (.int 2) ⟨157,158⟩)) ⟨155,158⟩)
    ⟨125,159⟩)) ⟨125,159⟩) ⟨116,160⟩]

theorem reverseInput : (∃ src, Valid (graphWith reverse) "demo" src) ∧ Coverage (graphWith reverse) := by
  constructor
  · simp only [← bounded_iff,← Option.isSome_iff_exists]
    decide +kernel
  apply cover
  simp only [reverse,Conditions,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨⟨_,_,rfl,.block _ _ (.mixed
    (.step LocalGuard.first (.num (.lit _ _)) trivial
      (.step {second "y" with value := .mk (.bool true) ⟨149,153⟩, span := ⟨141,154⟩} (.flag (.lit _ _)) trivial
        (.done (.test (.compare _ (.inl rfl) (.use (Seq.useAt "x" 155)
          (by change "x" ∈ _; decide)) (.lit _ _))) trivial))))⟩,fun _ bad => bad.elim⟩

private theorem oldTree {ss w l r root name}
    (old : LinkTail.Tree [] (literal.stmt :: (second name).stmt :: ss)
      (.mk (.binary .and l (LocalRef.name r)) root) w) : False := by
  obtain ⟨_,_,_,_,_,alt⟩ := LinkGuard.unstep (b := literal) old
  rcases alt with ⟨bad,_⟩ | ⟨_,more⟩
  · cases bad
  generalize eq : (second name).stmt = st at more
  cases more with | step b value =>
  cases b
  unfold second Sequential.Binding.stmt at eq
  cases eq
  cases value

theorem outside (chain : Bool) : ¬ LocalGuards.Links.Coverage (graph chain) := by
  intro old
  obtain ⟨_,ss,sp,b,body,conditions⟩ :=
    (old _ (.head _) (stepHeader chain) (.tail _ (.head _))).resolve_left (fresh chain)
  change _root_.Surface.Block.mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  cases chain <;> obtain ⟨_,_,eq,form⟩ := conditions _ (.head _) <;> cases eq
  · cases form with
    | plain t => cases t
    | block _ _ tree => exact oldTree (r := Seq.useAt "x" 155) tree
  · cases form with
    | plain t => cases t
    | block _ _ tree => exact oldTree (r := Seq.useAt "x" 168) tree

def marks : Bool → Writes
  | false => ⟨[(⟨180,184⟩,.state),(⟨125,159⟩,.flag),(⟨153,156⟩,.flag),
      (⟨155,156⟩,.flag),(⟨153,154⟩,.flag),(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],
      [(⟨155,156⟩,"x"),(⟨153,154⟩,"x")]⟩
  | true => ⟨[(⟨180,184⟩,.state),(⟨125,172⟩,.flag),(⟨166,169⟩,.flag),
      (⟨168,169⟩,.flag),(⟨166,167⟩,.flag),(⟨160,163⟩,.flag),(⟨162,163⟩,.number),
      (⟨160,161⟩,.number),(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],
      [(⟨168,169⟩,"x"),(⟨166,167⟩,"x"),(⟨160,161⟩,"x")]⟩

private theorem split {ρ ss e w} {b : Sequential.Binding}
    (tree : DualTail.Chain (fun _ => True) ρ (b.stmt :: ss) e w) :
    ∃ k u v n, DualTail.Value ρ k b.value u n ∧
      DualTail.Chain (fun _ => True) (DualTail.push ρ b.binder.text k) ss e v ∧ w = u.thenWrite v := by
  generalize eq : b.stmt = st at tree
  cases tree with | step a init _ rest =>
  cases b; cases a; cases eq
  exact ⟨_,_,_,_,init,rest,rfl⟩

private theorem prefixMarks {s h name ss l r root b sp w}
    (guard : Guard s h (.mk (.block (.mk (literal.stmt :: (second name).stmt :: ss)
      (.mk (.binary .and l (LocalRef.name r)) root) b)) sp) w) :
    ∃ ρ v, DualTail.Chain (fun _ => True) ρ ss (.mk (.binary .and l r.name) root) v ∧
      w = (Writes.thenWrite ⟨[(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],[]⟩ v).mark sp .flag := by
  cases guard with
  | plain t => cases t
  | block _ _ tree =>
    cases tree with
    | previous old => exact (oldTree old).elim
    | mixed chain =>
      obtain ⟨_,_,_,_,init,more,rfl⟩ := split (b := literal) chain
      cases init <;> rename_i a <;> cases a
      obtain ⟨_,_,_,_,init,last,rfl⟩ := split (b := second name) more
      cases init <;> rename_i a <;> cases a
      exact ⟨_,_,last,by simp [Writes.thenWrite,Writes.mark,List.append_assoc]⟩

private theorem tailMarks {ρ a w} (tree : DualTail.Chain (fun _ => True) ρ [] (both a) w) :
    w = ⟨[(⟨a,a+3⟩,.flag),(⟨a+2,a+3⟩,.flag),(⟨a,a+1⟩,.flag)],
      [(⟨a+2,a+3⟩,"x"),(⟨a,a+1⟩,"x")]⟩ := by
  cases tree with | done tail =>
  cases tail with
  | test t => cases t with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
  | flag t =>
    obtain ⟨rfl,rfl⟩ := LinkGuard.pairMark (a := a) t
    rfl

private theorem localMark {rule use path sp w flat n}
    (tree : Scope.Number rule (.mk (.path ⟨[use],path⟩) sp) w flat n) :
    w = ⟨[(sp,.number)],[(path,use.text)]⟩ := by
  generalize eq : _root_.Surface.Expr.mk (.path ⟨[use],path⟩) sp = e at tree
  cases tree
  case use r _ => cases r; cases eq; rfl
  all_goals cases eq

theorem positions {s h chain w} (plan : Plan s h ⟨180,184⟩ (guards chain) w) :
    w = marks chain := by
  cases chain with
  | false =>
    cases plan with | guard head tail =>
    cases tail
    obtain ⟨_,_,more,rfl⟩ := prefixMarks (r := Seq.useAt "x" 155) head
    rw [tailMarks (a := 153) more]
    rfl
  | true =>
    cases plan with | guard head tail =>
    cases tail
    obtain ⟨_,_,more,rfl⟩ := prefixMarks (r := Seq.useAt "x" 168) head
    obtain ⟨_,_,_,_,init,last,rfl⟩ := split (b := third) more
    rw [tailMarks (a := 166) last]
    cases init with
    | num bad => cases bad <;> rename_i op _ _ _ <;> rcases op with bad | bad <;> contradiction
    | flag bad => cases bad
    | test cmp =>
      cases cmp with | compare _ _ l r =>
      cases r
      rw [localMark l]
      rfl

end Pipeline.Surface.Tr.Fragment.Witness.BlendGuard
