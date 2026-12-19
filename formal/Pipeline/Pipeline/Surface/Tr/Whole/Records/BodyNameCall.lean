import Pipeline.Surface.Tr.Whole.Records.BodyNameArgument

/-! F0019, #440. Stay in the caller through receivers and actuals.
Only the callee block changes the owner of the protected name. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open BodyLimits (ScanCx Problem roots)
open StatementSlot (BlockTarget)
variable {g : Graph} {m : String} {c : ScanCx} {rs : BodyLimits.RequestRoots c.st}
  {i j k n : Nat} {child leaf : Child} {err : Problem}
  {e x : Expr} {f : Ident} {s : Span} {args : List Arg}

def CallInput (c : ScanCx) (e : Expr) (k : Nat) (child : Child) (j : Nat) (leaf : Child) :=
  BlockTarget c.st child ∨
    ∃ y fuel, ChildVisit e y ∧ ChildPath k (.job c fuel (.value y)) j leaf

theorem methodInput
    (edge : ChildEdge i (.job c n (.value (.mk (.method x f args) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ CallInput c (.mk (.method x f args) s) k child j leaf := by
  obtain ⟨rfl,need⟩ := MethodVisit.edgeOf edge
  refine ⟨rfl,?_⟩
  cases Requirements.methodChildren need with
  | receiver => exact .inr ⟨_,_,ChildVisit.receiver,path⟩
  | lower range _ =>
    cases x
    cases range
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inr ⟨_,_,ChildVisit.receiver.trans ChildVisit.range.1,tail⟩
  | upper range _ =>
    cases x
    cases range
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inr ⟨_,_,ChildVisit.receiver.trans ChildVisit.range.2,tail⟩
  | actual hit =>
    obtain ⟨_,_,_,arg,tail⟩ := hit.value path gap
    exact .inr ⟨_,_,ChildVisit.methodArgument arg,tail⟩
  | body _ target => exact .inl (.body target)

theorem namedInput (root : ResolutionRoot c (.mk (.call x args) s))
    (plain : ¬ ActionPredicate.Form (.call x args))
    (edge : ChildEdge i (.job c n (.value (.mk (.call x args) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ CallInput c (.mk (.call x args) s) k child j leaf := by
  have route : ∃ p, i = k+1 ∧ Requirements.NamedChild c p args child ∧
      ∀ {name y}, Arg.mk name y ∈ args → ChildVisit (.mk (.call x args) s) y := by
    cases ValueRecording.resolvedName root plain with
    | ordinary enabled steps =>
      obtain ⟨lt,need⟩ := Arguments.edgeOf enabled steps edge
      exact ⟨_,lt,need,fun hit => ChildVisit.namedArgument enabled steps hit⟩
    | specialized =>
      obtain ⟨lt,need⟩ := Specialized.resolvedEdge root edge
      exact ⟨_,lt,need,fun hit => ChildVisit.specializedArgument hit⟩
  obtain ⟨_,lt,step,recorded⟩ := route
  refine ⟨lt,?_⟩
  cases step with
  | actual hit =>
    obtain ⟨_,_,_,arg,tail⟩ := hit.value path gap
    exact .inr ⟨_,_,recorded arg,tail⟩
  | value arg => exact .inr ⟨_,_,recorded arg,path⟩
  | body _ target => exact .inl (.body target)

/-- A failed path cannot stop at an ordinary or specialized named
call. A method can still require a proof about its dispatch key. -/
inductive CallEnd (c : ScanCx) (cap j : Nat) (leaf : Child) (err : Problem) : Prop where
  | callee {k : Nat} {child : Child} (lt : k < cap) (target : BlockTarget c.st child)
      (path : ChildPath k child j leaf) : CallEnd c cap j leaf err
  | method {n : Nat} {x : Expr} {f : Ident} {args : List Arg} {s : Span}
      (seen : Framed c (.mk (.method x f args) s))
      (atSite : leaf = .job c n (.value (.mk (.method x f args) s)))
      (lookup : CompoundLookup c n (.method x f args) s err) : CallEnd c cap j leaf err
  | other {k fuel : Nat} {y : Expr} (le : k ≤ cap) (out : AfterMatches c j leaf err k fuel y)
      (literal : ¬ ∃ p ts rows base, y.k = .struct p ts rows base)
      (method : ¬ ∃ x f args, y.k = .method x f args)
      (call : ∀ {x args}, y.k = .call x args → ActionPredicate.Form (.call x args)) :
      CallEnd c cap j leaf err

theorem Framed.calls (seen : Framed c e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (registry : BodyStmt.Guard.Registry c.st) (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = [])
    (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    CallEnd c i j leaf err := by
  suffices walk : ∀ {t e n}, Framed c e → ChildPath t (.job c n (.value e)) j leaf →
      t ≤ i → CallEnd c i j leaf err from walk seen path (Nat.le_refl _)
  clear seen path
  let cap := i
  intro i e n seen path limit
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    obtain ⟨k,fuel,⟨kind,pos⟩,le,out,literal⟩ :=
      seen.records hc selected registry ready path gap bad
    have root := (out.framed.recording registry ready).rootSlot
    have descend : ∀ {t child}, k = t+1 → CallInput c (.mk kind pos) t child j leaf →
        ChildPath t child j leaf → CallEnd c cap j leaf err := by
      intro t child depth route rest
      have lt := Nat.lt_of_lt_of_le (show t < k by omega) le
      have lower := Nat.lt_of_lt_of_le lt limit
      rcases route with target | ⟨_,_,visit,tail⟩
      · exact .callee lower target rest
      exact ih t lt (out.framed.child visit) tail (Nat.le_of_lt lower)
    by_cases method : ∃ x f args, kind = .method x f args
    · obtain ⟨_,_,_,rfl⟩ := method
      cases out.path with
      | down edge rest =>
        obtain ⟨depth,route⟩ := methodInput edge rest gap
        exact descend depth route rest
      | here =>
        refine .method out.framed rfl ⟨root,.method,?_,(by intro h; cases h),
          Frontier.compoundIssue .method gap⟩
        intro length
        cases length with
        | range name =>
          obtain ⟨_,_,lt,left | right⟩ := MethodVisit.lengthPath name .here gap
          · exact Nat.not_lt_of_ge left.depthLE lt
          exact Nat.not_lt_of_ge right.depthLE lt
    by_cases ordinary : ∃ x args, kind = .call x args ∧ ¬ ActionPredicate.Form (.call x args)
    case neg =>
      refine .other (Nat.le_trans le limit) out literal method ?_
      intro x args shape
      exact Classical.byContradiction fun h => ordinary ⟨_,_,shape,h⟩
    obtain ⟨x,args,rfl,plain⟩ := ordinary
    cases out.path with
    | down edge rest =>
      obtain ⟨depth,route⟩ := namedInput root.resolution plain edge rest gap
      exact descend depth route rest
    | here =>
      have lookup : CompoundLookup c fuel (.call x args) pos err :=
        ⟨root,.call,(by intro len; cases len),plain,Frontier.compoundIssue .call gap⟩
      exact (Nat.lt_irrefl _ (out.deeper rfl lookup)).elim

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
