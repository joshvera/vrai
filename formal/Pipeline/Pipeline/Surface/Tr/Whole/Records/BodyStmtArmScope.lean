import Pipeline.Surface.Tr.Whole.Records.BodyStmtArmExports

/-! F0019, #440. Pattern tests on later alternatives run inside a
temporary checker scope. Transport the translated bindings across
the caller's outer scopes without inheriting the first arm's locals. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Sibling
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

def header (s : St) := (s.cur,s.within,s.record,s.body.hasSelf,s.body.selfTy)

variable {b z a u : St} {d : Nat} {t : Check.Ty}

theorem patternFrame {p ip}
    (run : (Check.patternAt d p t none).run b = .ok (ip,z)) :
    header z = header b ∧ z.body.scopes.tail = b.body.scopes.tail := by
  have lex := (BodyExpr.Lexical.step d).patternAt p t none b ⟨rfl,rfl⟩ run
  have eff := ((Pass.step d).patternAt p t none).run (b := true) run
  have self := congrArg Check.Body.hasSelf lex.1
  have ty := congrArg Check.Body.selfTy lex.1
  exact ⟨by simp only [header,eff.cur,lex.owner,eff.record,
    show z.body.hasSelf = b.body.hasSelf from self,
    show z.body.selfTy = b.body.selfTy from ty],
    congrArg Check.Body.scopes lex.1⟩

private theorem viewed (x : String) (s : St) :
    BodyBindings.visible s x =
      (locals s :: s.body.scopes.tail).findSome? (fun sc => sc.lookup x) := by
  unfold BodyBindings.visible locals
  cases s.body.scopes <;> rfl

private theorem exportsOf (ctx : header b = header z) (agree : Agrees b z)
    (tail : b.body.scopes.tail = z.body.scopes.tail) : BodyExpr.Exports b z := by
  simp only [header,Prod.mk.injEq] at ctx
  obtain ⟨cur,owner,recFlag,self,selfTy⟩ := ctx
  refine ⟨cur.symm,owner.symm,recFlag.symm,self.symm,selfTy.symm,?_⟩
  intro x ty info hit
  change BodyBindings.visible z x = some (ty,info) at hit
  change ∃ o, BodyBindings.visible b x = some (ty,o)
  have first := agree x
  rw [project,project] at first
  rw [viewed] at hit ⊢
  rw [tail]
  cases left : (locals b).lookup x <;> cases right : (locals z).lookup x <;>
    simp only [left,right,Option.map_some,Option.map_none,List.findSome?_cons] at first hit ⊢
  · exact ⟨info,hit⟩
  · contradiction
  · contradiction
  · cases hit
    cases Option.some.inj first
    exact ⟨_,rfl⟩

theorem installed {p ip}
    (run : (Check.patternAt d p t none).run b = .ok (ip,z))
    (start : header a = header b) (empty : locals a = []) (initial : locals b = [])
    (finish : header u = header z) (agree : Agrees u z) :
    let outer := some b.body.scopes.tail
    BodyExpr.Exports b (Guard.under outer a) ∧ BodyExpr.Exports (Guard.under outer u) z := by
  constructor
  · refine exportsOf (z := Guard.under (some b.body.scopes.tail) a) start.symm ?_ rfl
    intro x
    change (names (locals b)).lookup x = (names (locals a)).lookup x
    rw [initial,empty]
  · exact exportsOf (b := Guard.under (some b.body.scopes.tail) u) finish agree (patternFrame run).2.symm

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Sibling
