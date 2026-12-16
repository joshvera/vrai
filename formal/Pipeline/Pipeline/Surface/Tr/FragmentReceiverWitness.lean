import Pipeline.Surface.Tr.FragmentReceiverTerms

/-! # Experimental F0019 / #248, field reads between scoped and literal guards -/

namespace Pipeline.Surface.Tr.Fragment.Witness.ReceiverGuard
open _root_.Surface LocalTail ReceiverGuards
open Compare (graphWith fileWith stepWith)
open LocalGuards (Recorded)
open CompareGuards (atFuel)

def projection (name : String) (lo : Nat) : SExpr :=
  .mk (.field (.mk .selfValue ⟨lo,lo+4⟩) (ident name (lo+5))) ⟨lo,lo+6⟩

def comparison (rev : Bool) (name : String) : SExpr :=
  let pair := if rev then (Expr.mk (.int 2) ⟨150,151⟩,projection name 155)
    else (projection name 150,Expr.mk (.int 2) ⟨160,161⟩)
  .mk (.binary .lt pair.1 pair.2) ⟨150,161⟩

def guards (rev : Bool) := RootFlag.chain (comparison rev "n")
def graph (rev : Bool) := graphWith (guards rev)

theorem valid (rev : Bool) :
    ∃ src, Valid (graph rev) "demo" src ∧ src.size = ⟨62,10⟩ := by
  suffices h : (bounded (graph rev) "demo").map Source.size = some ⟨62,10⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases rev <;> decide +kernel

/-- The syntactic comparison route does not certify the field name. -/
theorem forms (rev : Bool) (name : String) : Conditions (RootFlag.chain (comparison rev name)) := by
  have tree : ∃ ps flat n, GroupedFormula (comparison rev name) ps flat [] n := by
    cases rev
    · exact ⟨_,_,_,.test _ (.inl rfl)
        (.plain (.field .receiver ⟨150,154⟩ (ident name 155) ⟨150,156⟩)) (.plain (.lit _ _))⟩
    · exact ⟨_,_,_,.test _ (.inl rfl) (.plain (.lit _ _))
        (.plain (.field .receiver ⟨155,159⟩ (ident name 160) ⟨155,161⟩))⟩
  simp only [RootFlag.chain,Conditions,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨⟨_,_,rfl,.inl rfl⟩,⟨_,_,rfl,.inr tree⟩,⟨_,_,rfl,.inl rfl⟩,fun _ bad => bad.elim⟩

theorem coverage (rev : Bool) : Coverage (graph rev) := by
  intro f mem
  obtain rfl : f = fileWith (guards rev) := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepWith (guards rev),FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := FuelCases.coverage false (FuelCases.file false) (.head _)
  exact ⟨.inl ((prev _ (.head _)).resolve_right (by rintro ⟨_,_,bad⟩; contradiction)),
    .inr ⟨rfl,guards rev,⟨180,184⟩,⟨112,233⟩,rfl,forms rev "n"⟩,
    .inl ((prev _ (.tail _ (.tail _ (.head _)))).resolve_right (by rintro ⟨bad,_⟩; contradiction)),
    .inl ((prev _ (.tail _ (.tail _ (.tail _ (.head _))))).resolve_right
      (by rintro ⟨bad,_⟩; contradiction)),fun _ bad => bad.elim⟩

theorem active (rev : Bool) : ¬ Guarded.Prior (stepWith (guards rev)) :=
  Guarded.outside rfl (show (stepWith (guards rev)).2.body =
    .mk (RootFlag.chain (comparison rev "n")) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ from rfl)

theorem outside (rev : Bool) :
    ¬ Annotated.Coverage (graph rev) ∧ ¬ CompareGuards.Coverage (graph rev) := by
  have shape : (stepWith (guards rev)).2.body =
      .mk (guards rev) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  constructor
  · intro old
    obtain ⟨_,_,_,_,body,ok⟩ :=
      (old _ (.head _) (stepWith (guards rev)) (.tail _ (.head _))).resolve_left (active rev)
    cases shape.symm.trans body
    obtain ⟨_,_,_,eq,hit⟩ := ok _ (.tail _ (.head _))
    cases eq
    cases rev <;> contradiction
  · intro old
    obtain ⟨_,_,_,_,body,ok⟩ :=
      (old _ (.head _) (stepWith (guards rev)) (.tail _ (.head _))).resolve_left (active rev)
    cases shape.symm.trans body
    obtain ⟨_,_,_,_,_,eq,tree⟩ := ok _ (.head _)
    cases eq
    cases tree with | neg _ child => cases child

/-- Reverse execution order. Even in the literal-first source form the
checker visits the projection before the literal. -/
def pairMarks (rev : Bool) : TypeWrites :=
  if rev then
    [(⟨150,151⟩,.number),(⟨155,161⟩,.number),(⟨155,159⟩,.state)] else
    [(⟨160,161⟩,.number),(⟨150,156⟩,.number),(⟨150,154⟩,.state)]

def marks (rev : Bool) : Writes :=
  ⟨[(⟨180,184⟩,.state),(⟨173,178⟩,.flag),(⟨150,161⟩,.flag)] ++ pairMarks rev ++
    [(⟨119,139⟩,.flag),(⟨120,139⟩,.flag),(⟨133,134⟩,.flag),(⟨127,131⟩,.flag)],[(⟨133,134⟩,"x")]⟩

theorem order {s h rev w} (plan : Plan s h ⟨180,184⟩ (guards rev) w) : w = marks rev := by
  cases plan with | guard first tail =>
  cases tail with | guard second rest =>
  cases rest with | guard third last =>
  cases last
  rw [first.exact rfl,third.exact rfl]
  have fieldTypes {k p f sp ps qs xs n} (a : GroupedOperand (.mk (.field (.mk k p) f) sp) ps qs xs n) :
      ps = [(sp,.number),(p,.state)] := by cases a with | plain t => cases t; rfl
  have litTypes {v sp ps qs xs n} (a : GroupedOperand (.mk (.int v) sp) ps qs xs n) :
      ps = [(sp,.number)] := by cases a with | plain t => cases t; rfl
  cases second with
  | direct hit => cases rev <;> contradiction
  | grouped _ tree =>
    have pair {b ps flat xs n} (t : GroupedFormula (comparison b "n") ps flat xs n) :
        ps = (⟨150,161⟩,.flag) :: pairMarks b := by
      cases b
      · cases t with | test _ _ l r => rw [fieldTypes l,litTypes r]; rfl
      · cases t with | test _ _ l r => rw [litTypes l,fieldTypes r]; rfl
    rw [pair tree]
    cases rev <;> rfl

theorem rejected (rev : Bool) (collision : Bool) :
    let ss := RootFlag.chain (comparison rev (if collision then "x" else "j"))
    Conditions ss ∧ wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro ss
  refine ⟨forms _ _,?_⟩
  cases rev <;> cases collision <;> decide +kernel

theorem complete (rev : Bool) :
    ∃ src st t, Valid (graph rev) "demo" src ∧ Front.run (graph rev) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph rev) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith (guards rev)) (marks rev) st ∧
      budget (guards rev) ≤ 772 ∧
      (∀ k, budget (guards rev) ≤ k → ∃ u, atFuel (stepWith (guards rev)) st (guards rev) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith (guards rev)) st (guards rev) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := valid rev
  obtain ⟨st,t,run,full,accepted,typed,retained,state,_,_,post⟩ :=
    ReceiverGuards.complete v (coverage rev)
  obtain ⟨ss,sp,⟨outer,w,body,_,_,_,plan,read⟩,cap,fuel,entry⟩ :=
    (post _ (.head _) (stepWith (guards rev)) (.tail _ (.head _))).2 (active rev)
  change _root_.Surface.Block.mk (guards rev) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  rw [order plan] at read
  rw [← Compare.selectedWith v] at entry
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,state,read,cap,fuel,entry⟩

end Pipeline.Surface.Tr.Fragment.Witness.ReceiverGuard
