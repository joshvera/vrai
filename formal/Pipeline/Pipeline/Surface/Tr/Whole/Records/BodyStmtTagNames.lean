import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatInstall

/-! F0019, #440. Constructor names are checked within each declaration.
The direct loop also publishes a global index. A generic instance
builds only a local list, under its own type substitution. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
open _root_.Surface
open _root_.Surface.Check (St M Ctor)
open BodyHistory (bindRun)

abbrev Distinct (cs : List Ctor) := (cs.map Ctor.name).Nodup

private theorem append {cs : List Ctor} {name : String} {fs : List Check.Field}
    (good : Distinct cs) (fresh : ¬ cs.any (·.name == name) = true) :
    Distinct (cs ++ [⟨name,fs⟩]) := by
  rw [Distinct,List.map_append,List.nodup_append]
  refine ⟨good,by simp,?_⟩
  intro x mem y one eq
  obtain ⟨k,hit,rfl⟩ := List.mem_map.mp mem
  have same : k.name = name := eq.trans (by simpa using one)
  exact fresh (List.any_eq_true.mpr ⟨k,hit,beq_iff_eq.mpr same⟩)

def Builds (f : M (List Ctor)) : Prop :=
  ∀ ⦃b z cs⦄, f.run b = .ok (cs,z) → Distinct cs

theorem loop {α : Type} {xs : List α} {init : List Ctor}
    {step : α → List Ctor → M (ForInStep (List Ctor))}
    (initial : Distinct init)
    (add : ∀ x cs b z r, Distinct cs → (step x cs).run b = .ok (r,z) →
      ∃ out, r = .yield out ∧ Distinct out) : Builds (forIn xs init step) := by
  induction xs generalizing init with
  | nil => intro b z cs run; cases run; exact initial
  | cons x xs ih =>
    intro b z cs run
    rw [List.forIn_cons] at run
    obtain ⟨step,u,first,last⟩ := bindRun run
    obtain ⟨out,rfl,good⟩ := add x init b u step initial first
    exact ih good last

theorem direct (owner : Ident) (id : Nat) (ds : List _root_.Surface.CtorDecl) :
    Builds (forIn (ds.zip (List.range ds.length)) ([] : List Ctor) fun (d,i) cs => do
      if cs.any (·.name == d.name.text) then
        Check.err d.name.span s!"{owner.text} has two constructors {d.name.text}"
      let fs ← match d.payload with
        | .none => pure []
        | .named fs => Check.fields fs
        | .positional ts => (ts.zip (List.range ts.length)).mapM fun (te,j) => do
            return (⟨toString j,← Check.ty te⟩ : Check.Field)
      let key ← Check.q d.name.text
      modify fun s => {s with ctors := s.ctors.insert key (s.ctors.getD key [] ++ [(id,i)])}
      return .yield (cs ++ [⟨d.name.text,fs⟩])) := by
  apply loop (by simp [Distinct])
  rintro ⟨d,i⟩ cs b z r good run
  dsimp only at run
  split at run
  · contradiction
  rename_i fresh
  split at run
  all_goals
    obtain ⟨_,_,_,rest⟩ := bindRun run
    obtain ⟨_,_,_,rest⟩ := bindRun rest
    obtain ⟨_,_,_,last⟩ := bindRun rest
    cases last
    exact ⟨_,rfl,append good fresh⟩

theorem specialized (owner : Ident) (d : Nat) (ds : List _root_.Surface.CtorDecl)
    (fields : List _root_.Surface.FieldDecl → M (List Check.Field)) :
    Builds (do
      let mut cs : List Ctor := []
      for x in ds do
        if cs.any (·.name == x.name.text) then
          Check.err x.name.span s!"{owner.text} has two constructors {x.name.text}"
        let fs ← match x.payload with
          | .none => pure []
          | .named fs => fields fs
          | .positional ts => (ts.zip (List.range ts.length)).mapM fun (te,j) => do
              return (⟨toString j,← Check.tyAt d te⟩ : Check.Field)
        cs := cs ++ [⟨x.name.text,fs⟩]
      return cs) := by
  intro b z cs run
  obtain ⟨_,_,built,last⟩ := bindRun run
  cases last
  refine loop (by simp [Distinct]) ?_ built
  intro x cs b z r good first
  dsimp only at first
  split at first
  · contradiction
  rename_i fresh
  split at first
  all_goals
    obtain ⟨_,_,_,last⟩ := bindRun first
    cases last
    exact ⟨_,rfl,append good fresh⟩

/-- The declaration wrappers restore the caller without changing
the value returned by the constructor loop. -/
theorem Builds.inDeclaration {u sub} {f : M (List Ctor)} (good : Builds f) :
    Builds (Check.inDeclaration u sub f) := by
  intro b z cs run
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,first,last⟩ := BodyHistory.bindResult run
  cases last
  obtain ⟨_,inside,rfl⟩ := BodyHistory.Pass.inUnitEffect
    (BodyHistory.Pass.uncatch first (fun _ => ⟨_,rfl⟩))
  have wrapped := inside
  simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at wrapped
  obtain ⟨⟨_,_⟩,checked0,done0⟩ := BodyHistory.bindResult wrapped
  cases done0
  have ok1 := BodyHistory.Pass.uncatch checked0 (fun _ => ⟨_,rfl⟩)
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at ok1
  obtain ⟨⟨_,_⟩,checked1,done1⟩ := BodyHistory.bindResult ok1
  cases done1
  have ok2 := BodyHistory.Pass.uncatch checked1 (fun _ => ⟨_,rfl⟩)
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at ok2
  obtain ⟨⟨_,_⟩,checked2,done2⟩ := BodyHistory.bindResult ok2
  cases done2
  have ok3 := BodyHistory.Pass.uncatch checked2 (fun _ => ⟨_,rfl⟩)
  exact good ok3

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
