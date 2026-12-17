import Pipeline.Surface.Tr.Whole.Records.BodyRecords
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardFields

/-! F0019, #440. Predicate let heads. Only the tuple's component
writes recurse. The whole tuple aliases the fresh scrutinee. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open Pipeline.Surface.Front (CTy)
open BodyStmt (Ready)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty} {t : CTy}
  {b z : St} {p : Pattern} {o : Check.Opaque} {d k : Nat}

def ComponentWrites (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat)
    (ps : List Pattern) (cs : List CTy) (ts : List Ty) : Prop :=
  let x := c.temp "l"
  let whole : Open Φ (Front.tupTy ts) := fun Δ => do
    (← varAt (Γ := Δ) x (Front.tupTy ts)).at? (Front.tupTy ts) "a tuple"
  ∃ parts, ((ps.zip cs).zipIdx.mapM fun ((q,t),i) =>
    let ty := ts.getD i .bool
    bindingWrites k c.deeper none q t ty (fieldO ts i whole ty)) = .ok parts ∧
    Ready (parts.flatten.filterMap BindingWrite.toLet) (Γ.extend x (Front.tupTy ts))

theorem noComponents (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat) :
    ComponentWrites Φ Γ c k [] [] [] :=
  ⟨[],rfl,True.intro⟩

set_option maxHeartbeats 1500000 in
theorem predicatePlan
    (binding : (Check.letPatternAt (d+1) p t o).run b = .ok ((),z))
    (layout : Front.lay c.st Front.layDepth t = some τ)
    (children : ∀ ps s cs ts, p = .mk (.tuple ps) s → t = .tuple cs →
      ps.length = cs.length → τ = Front.tupTy ts → BodyStmt.Guard.Layouts c.deeper cs ts →
      ComponentWrites Φ Γ c k ps cs ts) :
    (∃ x s pos, p = .mk (.path ⟨[x],s⟩) pos) ∨
    ∃ r, matchBinding (Φ := Φ) (k+1) c.deeper false (c.temp "l") p t τ = .ok r ∧
      r.isTrue = true ∧ Ready r.lets (Γ.extend (c.temp "l") τ) ∧
      ∀ name, BodyBindings.SameRead b z c.deeper r.cx (BodyBindings.origins p) name := by
  obtain ⟨kind,pos⟩ := p
  have run := binding
  cases kind <;> rw [Check.letPatternAt] at run <;> try contradiction
  case path q =>
    obtain ⟨xs,s⟩ := q
    split at run
    · rename_i len
      have one : xs.length = 1 := eq_of_beq len
      cases xs with
      | nil => contradiction
      | cons x xs =>
        have empty : xs = [] := by simpa using one
        subst xs
        exact Or.inl ⟨x,s,pos,rfl⟩
    · contradiction
  case wild =>
    let r : PRes Φ := ⟨trueO,true,[⟨c.deeper.name "_",τ,fun _ => varAt (c.temp "l") τ⟩],
      c.deeper.bind "_"⟩
    have plan : matchBinding (Φ := Φ) (k+1) c.deeper false (c.temp "l")
        (.mk .wild pos) t τ = .ok r := by
      simp [matchBinding,bindingWrites,Bind.bind,Except.bind,pure,Except.pure] <;> rfl
    exact Or.inr ⟨r,plan,rfl,⟨freshRead (Φ := Φ) (Γ := Γ) (τ := τ) (c.temp "l"),True.intro⟩,
      BodyBindings.valueReads binding plan⟩
  case tuple ps =>
    split at run
    · rename_i cs ty
      cases t <;> simp only [Check.tupleTys?,Option.some.injEq] at ty <;> try contradiction
      subst cs
      rename_i cs
      split at run
      · contradiction
      · rename_i len
        simp at len
        obtain ⟨ts,rfl,types,fields⟩ := BodyStmt.Guard.tupleLayout (a := c.deeper) layout
        obtain ⟨parts,hit,ready⟩ := children ps pos cs ts rfl rfl len.symm rfl fields
        let ws : List (BindingWrite Φ) := .alias .tuple (c.temp "l") :: parts.flatten
        let r : PRes Φ := ⟨trueO,true,ws.filterMap BindingWrite.toLet,
          { c.deeper with locals := ws.foldl (fun ls w => w.localEntry :: ls) c.deeper.locals }⟩
        have plan : matchBinding (Φ := Φ) (k+1) c.deeper false (c.temp "l")
            (.mk (.tuple ps) pos) (.tuple cs) (Front.tupTy ts) = .ok r := by
          unfold matchBinding
          rw [bindingWrites]
          simp only [len,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,types,
            Bind.bind,Except.bind,pure,Except.pure]
          erw [hit] <;> rfl
        exact Or.inr ⟨r,plan,rfl,ready,BodyBindings.valueReads binding plan⟩
    · obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun run
      contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
