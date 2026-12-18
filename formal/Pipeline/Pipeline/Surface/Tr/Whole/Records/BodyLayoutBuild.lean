import Pipeline.Surface.Tr.Whole.Records.BodyLayoutPath
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutRows

/-! F0019, #440. Construct the generated check at each type visited by
the scanner. The induction decreases the remaining check depth even
when a field refers back to a nominal type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface TypedTLA
open Front (CTy lay layDepth)
open BodyLimits (ScanCx ValueVisit bounds)

variable {c : ScanCx} {visit : ValueVisit} {s : Span} {depth n : Nat} {root t : CTy}
  {g : Graph} {m : String}

/-- The child of a successful layout has one less unit of layout depth.
This budget is independent of the induction on generated checks. -/
private theorem peel : layDepth = (layDepth-1)+1 := rfl

private theorem nominal {i : Nat} (w : BodyHistory.History g m c.st)
    (path : Path c depth root (n+1) (.def_ i))
    (children : ∀ {u}, Path c depth root n u → Builds c n u) :
    Builds c (n+1) (.def_ i) := by
  intro τ layout v
  cases visible : c.st.opaqueTys.contains i with
  | true =>
    rw [tyOk]
    simp only [show natNested (.def_ i) = false from rfl, visible, Bool.false_eq_true, ↓reduceIte]
    exact nothing
  | false =>
    rw [peel,lay] at layout
    cases decl : c.st.types[i]? with
    | none =>
      simp only [visible,decl,Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind] at layout
      contradiction
    | some d =>
      obtain ⟨name,kind⟩ := d
      cases kind with
      | atoms | abstract =>
        rw [tyOk]
        simp only [show natNested (.def_ i) = false from rfl, visible, decl,
          Bool.false_eq_true, ↓reduceIte]
        exact nothing
      | struct fs =>
        obtain ⟨u,home,fields⟩ := path.structFields w visible decl
        rw [tyOk]
        simp only [show natNested (.def_ i) = false from rfl, visible, decl, home,
          Bool.false_eq_true, ↓reduceIte]
        by_cases localUnit : u = c.unit
        · simp only [localUnit,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
          have tuple : lay c.st layDepth (.tuple (fs.map (·.ty))) = some τ := by
            rw [peel,lay]
            simpa only [visible,decl,Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind] using layout
          have rows : ∀ a ∈ fs.map (·.ty), Builds c n a := by
            intro a item
            obtain ⟨f,hit,rfl⟩ := List.mem_map.mp item
            exact children (fields localUnit f hit)
          refine product tuple rows v ?_
          intro ps; cases ps.filterMap id <;> rfl
        · simp only [bne_iff_ne.mpr localUnit,↓reduceIte]
          exact nothing
      | variant cs =>
        simp only [visible,decl,Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind] at layout
        cases rows : Front.layCtors c.st (layDepth-1) cs with
        | none => rw [rows] at layout; contradiction
        | some pts =>
          rw [rows] at layout
          cases layout
          exact variant visible decl (Nat.sub_le layDepth 1) rows
            (fun _ ctor _ hit => children (.child path rfl (.payload visible decl ctor hit))) v

theorem Path.builds (w : BodyHistory.History g m c.st)
    (ok : bounds visit c s depth root = .ok ())
    (ranges : ∀ {k lo hi}, Path c depth root (k+1) (.range lo hi) →
      Builds c (k+1) (.range lo hi))
    (path : Path c depth root n t) : Builds c n t := by
  induction n generalizing t with
  | zero => exact False.elim (Nat.lt_irrefl 0 (path.positive ok))
  | succ n ih =>
    intro τ layout v
    cases active : natNested t with
    | false =>
      have child : ∀ {u}, FieldOf c t u → Builds c n u :=
        fun edge => ih (.child path active edge)
      cases t with
      | def_ i => exact nominal w path ih layout v
      | range lo hi => exact ranges path layout v
      | bool | int | bv => rw [tyOk]; exact nothing
      | rational | float | char | str => rw [peel,lay] at layout; contradiction
      | nat => cases layout; exact natural v
      | tuple ts =>
        rw [tyOk]
        simp only [active,Bool.false_eq_true,↓reduceIte]
        refine product layout (fun _ hit => child (.tuple hit)) v ?_
        intro ps; cases ps.filterMap id <;> rfl
      | set a | seq a | option a =>
        rw [peel,lay] at layout
        cases slot : lay c.st (layDepth-1) a with
        | none => rw [slot] at layout; contradiction
        | some σ =>
          have more := BodyExpr.layoutMore (Nat.sub_le layDepth 1) slot
          rw [slot] at layout
          cases layout
          first
          | exact setCheck more (child .set) active v
          | exact sequenceCheck more (child .seq) active v
          | exact optionCheck more (child .option) active v
      | map k u =>
        rw [peel,lay] at layout
        cases key : lay c.st (layDepth-1) k with
        | none => rw [key] at layout; contradiction
        | some σ =>
          have keys := BodyExpr.layoutMore (Nat.sub_le layDepth 1) key
          rw [key] at layout
          cases val : lay c.st (layDepth-1) u with
          | none => rw [val] at layout; contradiction
          | some υ =>
            have vals := BodyExpr.layoutMore (Nat.sub_le layDepth 1) val
            rw [val] at layout
            cases layout
            exact mapCheck keys vals (child .key) (child .value) active v
    | true =>
      rw [tyOk.eq_def]
      simp only [active,↓reduceIte]
      exact nothing

/-- A map lookup may extend the environment again. None of its keys can
hide the selected state variable. -/
theorem Stable.state (S : Ty) (n : Nat) :
    Stable n (fun _ => Tm.var "self") S (Model.selfTy S) := by
  intro Δ below
  apply Reads.variable
  rw [below _ (fun _ _ => (generated_ne_state _ _).1.symm)]
  simp [Model.selfTy,TyEnv.extend]

theorem generatedCheck {st : Check.St} {main : Nat} {S : Ty}
    (layout : lay st layDepth t = some S)
    (build : Builds (BodyLimits.stateScope st main) 400 t) :
    ∃ gen, typeOkOf st t S main = .ok gen := by
  obtain ⟨q,run,valid⟩ := build layout (fun _ => Tm.var "self")
  unfold typeOkOf
  dsimp only [BodyLimits.stateScope] at run ⊢
  rw [run]
  cases q with
  | none => exact ⟨none,rfl⟩
  | some p =>
    obtain ⟨a,term⟩ := valid p rfl _ (Stable.state S 400)
    exact ⟨some a,by simp only [Bind.bind,Except.bind,term]; rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
