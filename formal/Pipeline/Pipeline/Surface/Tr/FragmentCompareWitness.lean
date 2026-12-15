import Pipeline.Surface.Tr.FragmentCompareStep
import Pipeline.Surface.Tr.FragmentGuardWitness

/-! # Experimental F0019 / #248, literal comparison and two receiver orders -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Compare
open _root_.Surface
open CompareGuards (Conditions Plan)

inductive Case where
  | literal | first | last

def guards : Case → List SStmt
  | .literal => [.require (.mk (.binary .lt (.mk (.int 1) ⟨128,129⟩)
      (.mk (.int 2) ⟨132,133⟩)) ⟨128,133⟩) ⟨120,134⟩]
  | .first => [.require (.mk (.binary .lt (field 128)
      (.mk (.int 2) ⟨137,138⟩)) ⟨128,138⟩) ⟨120,139⟩,FuelCases.checkAt 150 0]
  | .last => [FuelCases.checkAt 120 0,.require (.mk (.binary .lt (.mk (.int 1) ⟨158,159⟩)
      (field 162)) ⟨158,168⟩) ⟨150,169⟩]

def fileWith (ss : List SStmt) : SourceFile :=
  let f := FuelCases.file false
  let items : List _root_.Surface.Item := f.ast.items.map fun
    | .impl i => _root_.Surface.Item.impl {i with items := i.items.map fun m =>
        if m.name.text == "step" then
          {m with body := .mk ss (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩}
        else m}
    | .spec _ => .spec ⟨ident "behavior" 320, [
        .set (ident "init" 331) (methodRef "start" 338 346) ⟨331,347⟩,
        .set (ident "next" 348) (methodRef "step" 353 363) ⟨348,363⟩], ⟨315,365⟩⟩
    | i => i
  {f with ast := ⟨items⟩}

def graphWith (ss : List SStmt) := {FuelCases.graph false with files := [fileWith ss]}
def stepWith (ss : List SStmt) := ((fileWith ss).ast.items.flatMap headers)[1]'(by change 1 < 4; decide)

def file (c : Case) := fileWith (guards c)
def graph (c : Case) := graphWith (guards c)
def stepHeader (c : Case) := stepWith (guards c)

theorem valid (c : Case) : ∃ src, Valid (graph c) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases c <;> decide +kernel

theorem forms (c : Case) : Conditions (guards c) := by
  cases c <;> simp only [guards,Conditions,List.forall_mem_cons,List.not_mem_nil]
  · exact ⟨⟨_,_,_,_,_,rfl,.test _ (.inl rfl) (.plain (.lit _ _)) (.plain (.lit _ _))⟩,
      fun _ bad => bad.elim⟩
  · exact ⟨⟨_,_,_,_,_,rfl,.test _ (.inl rfl)
      (.plain (.field .receiver ⟨128,132⟩ (ident "n" 133) ⟨128,134⟩)) (.plain (.lit _ _))⟩,
      ⟨_,_,_,_,_,rfl,.lit _ _⟩,fun _ bad => bad.elim⟩
  · exact ⟨⟨_,_,_,_,_,rfl,.lit _ _⟩,⟨_,_,_,_,_,rfl,.test _ (.inl rfl) (.plain (.lit _ _))
      (.plain (.field .receiver ⟨162,166⟩ (ident "n" 167) ⟨162,168⟩))⟩,fun _ bad => bad.elim⟩

theorem coverage (c : Case) : CompareGuards.Coverage (graph c) := by
  intro f mem
  obtain rfl : f = file c := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepHeader c,FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := CompareGuards.previous (FuelCases.coverage false) (FuelCases.file false) (.head _)
  exact ⟨prev _ (.head _),.inr ⟨rfl,guards c,⟨180,184⟩,⟨112,233⟩,rfl,forms c⟩,
    prev _ (.tail _ (.tail _ (.head _))),prev _ (.tail _ (.tail _ (.tail _ (.head _)))),
    fun _ bad => bad.elim⟩

theorem fresh (c : Case) : ¬ Guarded.Prior (stepHeader c) := by
  have shape : (stepHeader c).2.body = .mk (guards c) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  cases c <;> exact Guarded.outside rfl shape

theorem outside (c : Case) : ¬ Guarded.Coverage (graph c) := by
  intro old
  obtain ⟨_,n,cost⟩ :=
    (old (file c) (.head _) (stepHeader c) (.tail _ (.head _))).resolve_left (fresh c)
  cases c <;> contradiction

/-- Chronological order. In last the right projection is checked
before the left literal, even though the translated test is 1 < self.n. -/
def order : Case → TypeWrites
  | .literal => [(⟨128,129⟩,.number),(⟨132,133⟩,.number),(⟨128,133⟩,.flag),(⟨180,184⟩,.state)]
  | .first => [(⟨128,132⟩,.state),(⟨128,134⟩,.number),(⟨137,138⟩,.number),
      (⟨128,138⟩,.flag),(⟨158,162⟩,.flag),(⟨180,184⟩,.state)]
  | .last => [(⟨128,132⟩,.flag),(⟨162,166⟩,.state),(⟨162,168⟩,.number),
      (⟨158,159⟩,.number),(⟨158,168⟩,.flag),(⟨180,184⟩,.state)]

private theorem literal_marks {v sp ps qs xs n}
    (t : GroupedOperand (.mk (.int v) sp) ps qs xs n) :
    ps = [(sp,.number)] := by
  cases t with | plain a => cases a; rfl

private theorem field_marks {k p f sp ps qs xs n}
    (t : GroupedOperand (.mk (.field (.mk k p) f) sp) ps qs xs n) :
    ps = [(sp,.number),(p,.state)] := by
  cases t with | plain a => cases a; rfl

private theorem comparison {l r p ps qs xs n}
    (t : GroupedFormula (.mk (.binary .lt l r) p) ps qs xs n) :
    ∃ ls lf lx a rs rf rx b, GroupedOperand l ls lf lx a ∧ GroupedOperand r rs rf rx b ∧
      ps = (p,.flag) :: orderedPair l r ls rs := by
  cases t with | test _ _ u v => exact ⟨_,_,_,_,_,_,_,_,u,v,rfl⟩

theorem positions {s h ps c} (plan : Plan s h ⟨180,184⟩ (guards c) ps) :
    ps = (order c).reverse := by
  cases c with
  | literal =>
    cases plan with | guard tree _ _ tail =>
    cases tail
    obtain ⟨_,_,_,_,_,_,_,_,x,y,rfl⟩ := comparison tree
    rw [literal_marks x,literal_marks y]
    rfl
  | first =>
    cases plan with | guard tree _ _ tail =>
    cases tail with | guard lit _ _ rest =>
    cases rest
    cases lit
    obtain ⟨_,_,_,_,_,_,_,_,x,y,rfl⟩ := comparison tree
    rw [field_marks x,literal_marks y]
    rfl
  | last =>
    cases plan with | guard lit _ _ tail =>
    cases tail with | guard tree _ _ rest =>
    cases rest
    cases lit
    obtain ⟨_,_,_,_,_,_,_,_,x,y,rfl⟩ := comparison tree
    rw [literal_marks x,field_marks y]
    rfl

end Pipeline.Surface.Tr.Fragment.Witness.Compare
