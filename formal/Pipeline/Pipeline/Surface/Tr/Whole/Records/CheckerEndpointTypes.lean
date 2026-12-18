import Pipeline.Surface.Tr.Whole.Records.CheckerResolution
import Pipeline.Surface.Tr.Whole.Records.BodyExprRuns

/-! F0019, #440. Follow an expression type at its physical address.
A clean later slot retains its checked type, except for the checker's
in-place narrowing of a nonnegative literal to Nat. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St V)
open Pass (NameSite)

local instance : LawfulBEq Check.TypeSite where
  rfl := by intro x; cases x <;> rfl
  eq_of_beq := by intro a b; cases a <;> cases b <;> intro h <;> first | rfl | contradiction

abbrev Cells := Option String → NameSite → Option Check.Ty × Bool

def cells (s : St) : Cells
  | none, p => (s.tyAt.get? p,s.typeClash.contains (.expression,none,p))
  | some k, p => (s.monoTy.get? (k,p),
      s.typeClash.contains (.expression,some k,p) || s.monoClash.contains (k,p))

def Agrees (a : Check.Ty) (b : Option Check.Ty) : Prop :=
  b = some a ∨ Check.narrowsToNat a .nat = true ∧ b = some .nat

def PreservesTypes (a b : Cells) : Prop :=
  ∀ o p, (b o p).2 = false →
    (a o p).2 = false ∧ ∀ t, (a o p).1 = some t → Agrees t (b o p).1

namespace PreservesTypes

variable {a b c : Cells} {s z : St} {sp : Span} {t v : Check.Ty} {k : String}

theorem refl (a : Cells) : PreservesTypes a a := fun _ _ ok => ⟨ok,fun _ h => .inl h⟩

theorem trans (left : PreservesTypes a b) (right : PreservesTypes b c) :
    PreservesTypes a c := by
  intro o p clear
  obtain ⟨middle,finish⟩ := right o p clear
  obtain ⟨early,start⟩ := left o p middle
  refine ⟨early,?_⟩
  intro ty read
  rcases start _ read with same | ⟨narrow,nat⟩
  · exact finish _ same
  rcases finish _ nat with same | ⟨bad,_⟩
  · exact .inr ⟨narrow,same⟩
  contradiction

private theorem after {site owner val key}
    (clean : (s.afterType site owner sp val).contains key = false) :
    s.typeClash.contains key = false := by
  cases site <;> cases owner <;> simp only [St.afterType] at clean <;>
    split at clean <;> first | exact clean | exact (Bool.or_eq_false_iff.mp
      (by rwa [Std.HashSet.contains_insert] at clean)).2

private theorem prior {o p} (eq : z.typeClash = s.afterType .expression o sp t)
    (key : p = (s.cur,sp.lo,sp.hi)) (clear : z.typeClash.contains (.expression,o,p) = false)
    (old : (cells s o p).1 = some v) : v = t := by
  subst p
  rw [eq] at clear
  apply Classical.byContradiction
  intro ne
  have diff : (v != t) = true := by simp [ne]
  cases o <;> simp only [cells,Std.HashMap.get?_eq_getElem?] at old <;>
    simp [St.afterType,old,diff,Std.HashMap.get?_eq_getElem?] at clear

theorem plain {value : Check.Ty} (observed : Agrees t (some value))
    (write : z.tyAt = s.tyAt.insert (s.cur,sp.lo,sp.hi) value)
    (keep : z.monoTy = s.monoTy) (same : z.monoClash = s.monoClash)
    (flags : z.typeClash = s.afterType .expression none sp t) :
    PreservesTypes (cells s) (cells z) := by
  intro owner p clean
  cases owner with
  | some f =>
    simp only [cells,flags,same,Bool.or_eq_false_iff] at clean
    exact ⟨Bool.or_eq_false_iff.mpr ⟨after clean.1,clean.2⟩,fun _ h => .inl (by
      simp only [cells,keep]; exact h)⟩
  | none =>
    refine ⟨after (by rw [← flags]; exact clean),?_⟩
    intro ty old
    by_cases eq : p = (s.cur,sp.lo,sp.hi)
    · cases prior flags eq clean old
      simpa only [cells,write,eq,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert_self] using observed
    left
    simp only [cells,write,Std.HashMap.get?_insert] at old ⊢
    simpa [Ne.symm eq,eq] using old

theorem specialized {value : Check.Ty} (observed : Agrees t (some value))
    (write : z.monoTy = s.monoTy.insert (k,s.cur,sp.lo,sp.hi) value)
    (keep : z.tyAt = s.tyAt) (same : z.monoClash = s.monoClash)
    (flags : z.typeClash = s.afterType .expression (some k) sp t) :
    PreservesTypes (cells s) (cells z) := by
  intro owner p clean
  cases owner with
  | none => exact ⟨after (by rw [← flags]; exact clean),fun _ h => .inl (by
      simp only [cells,keep]; exact h)⟩
  | some f =>
    simp only [cells,same,Bool.or_eq_false_iff] at clean
    refine ⟨Bool.or_eq_false_iff.mpr ⟨after (by rw [← flags]; exact clean.1),clean.2⟩,?_⟩
    intro ty old
    by_cases eq : (k,s.cur,sp.lo,sp.hi) = (f,p)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      cases prior flags rfl clean.1 old
      simpa only [cells,write,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert_self] using observed
    left
    simp only [cells,write,Std.HashMap.get?_insert] at old ⊢
    simpa [eq] using old

theorem flags {site owner}
    (keep : z.tyAt = s.tyAt) (mono : z.monoTy = s.monoTy) (same : z.monoClash = s.monoClash)
    (changed : z.typeClash = s.afterType site owner sp t) :
    PreservesTypes (cells s) (cells z) := by
  intro o p clear
  cases o with
  | none => exact ⟨after (by rw [← changed]; exact clear),fun _ h => .inl (by
      simp only [cells,keep]; exact h)⟩
  | some f =>
    simp only [cells,changed,same,Bool.or_eq_false_iff] at clear
    exact ⟨Bool.or_eq_false_iff.mpr ⟨after clear.1,clear.2⟩,fun _ h => .inl (by
      simp only [cells,mono]; exact h)⟩

theorem chain {p site owner value}
    (keep : z.tyAt = s.tyAt) (write : z.monoTy = s.monoTy.insertIfNew p value)
    (same : z.monoClash = s.monoClash) (changed : z.typeClash = s.afterType site owner sp t) :
    PreservesTypes (cells s) (cells z) := by
  intro o j clear
  cases o with
  | none => exact ⟨after (by rw [← changed]; exact clear),fun _ h => .inl (by
      simp only [cells,keep]; exact h)⟩
  | some f =>
    simp only [cells,changed,same,Bool.or_eq_false_iff] at clear
    refine ⟨Bool.or_eq_false_iff.mpr ⟨after clear.1,clear.2⟩,?_⟩
    intro ty old
    left
    simp only [cells,write,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew] at old ⊢
    split
    · rename_i insert
      exfalso
      apply insert.2
      rw [eq_of_beq insert.1,Std.HashMap.mem_iff_isSome_getElem?,old]
      rfl
    exact old

theorem clash {p} (plain : z.tyAt = s.tyAt) (mono : z.monoTy = s.monoTy)
    (same : z.typeClash = s.typeClash) (added : z.monoClash = s.monoClash.insert p) :
    PreservesTypes (cells s) (cells z) := by
  intro o j ok
  cases o with
  | none =>
    simp only [cells,plain,same] at ok ⊢
    exact ⟨ok,fun _ h => .inl h⟩
  | some f =>
    simp only [cells,mono,same,added,Std.HashSet.contains_insert,Bool.or_eq_false_iff] at ok ⊢
    exact ⟨⟨ok.1,ok.2.2⟩,fun _ h => .inl h⟩

theorem stamp {p} (mono : z.monoTy = s.monoTy)
    (write : z.tyAt = s.tyAt.insert p t)
    (same : z.typeClash = s.typeClash) (clear : z.monoClash = s.monoClash)
    (check : ∀ ty, s.tyAt.get? p = some ty → ty = t) :
    PreservesTypes (cells s) (cells z) := by
  intro o j ok
  cases o with
  | some f =>
    simp only [cells,mono,same,clear] at ok ⊢
    exact ⟨ok,fun _ h => .inl h⟩
  | none =>
    simp only [cells,same,write,Std.HashMap.get?_insert] at ok ⊢
    refine ⟨ok,?_⟩
    intro ty old
    left
    split
    · rename_i eq
      cases eq_of_beq eq
      rw [check ty old]
    exact old

theorem fresh {p} (plain : z.tyAt = s.tyAt)
    (write : z.monoTy = s.monoTy.insert p t)
    (same : z.typeClash = s.typeClash) (clear : z.monoClash = s.monoClash)
    (empty : s.monoTy.get? p = none) :
    PreservesTypes (cells s) (cells z) := by
  intro o j ok
  cases o with
  | none =>
    simp only [cells,plain,same] at ok ⊢
    exact ⟨ok,fun _ h => .inl h⟩
  | some f =>
    simp only [cells,write,same,clear,Std.HashMap.get?_insert] at ok ⊢
    refine ⟨ok,?_⟩
    intro ty old
    left
    split
    · rename_i eq
      cases eq_of_beq eq
      rw [empty] at old
      contradiction
    exact old

set_option maxHeartbeats 2000000 in
theorem inner {d e w b r} (body : (Check.exprBodyAt d e w).run b = .ok (r,s))
    (run : (Check.exprInnerAt (d+1) e w).run b = .ok (r,z)) :
    PreservesTypes (cells s) (cells z) := by
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  cases mono : s.inMono <;> cases syn : s.synthetic
  all_goals
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.and_false,Bool.and_true,
          Bool.false_eq_true,↓reduceIte] at run
      | split at run
      | contradiction
      | cases run
  all_goals first
    | exact refl _
    | exact clash rfl rfl rfl rfl
    | exact fresh rfl rfl rfl rfl (by assumption)
    | refine stamp rfl rfl rfl rfl ?_; intro ty h; simp_all [bne]

private theorem narrow {target}
    (yes : Check.narrowsToNat t target = true) : Agrees t (some .nat) :=
  .inr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp yes).1,rfl⟩,rfl⟩

set_option maxHeartbeats 1500000 in
theorem expected {e w r y} (run : (Check.expectedV e r w).run s = .ok (y,z)) :
    PreservesTypes (cells s) (cells z) := by
  cases w with
  | none => cases run; exact refl _
  | some ty =>
    have ok := (BodyExpr.expectedResult run).1 ty rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      clear run
      cases own : s.within <;> simp only [own] at final <;>
        repeat' first | cases final | split at final
    all_goals try exact refl _
    all_goals try
      refine flags (site := .coercion) (sp := e.sp) (t := ty) (owner := some (s.within.getD "")) rfl rfl rfl ?_
      rw [own]; rfl
    all_goals try exact flags (site := .coercion) (sp := e.sp) (t := ty) (owner := none) rfl rfl rfl rfl
    all_goals
      have lit : (Check.narrowsToNat r.ty ty &&
        (r.lit.map fun n => decide (n ≥ 0)).getD false) = true := by assumption
      have h := narrow (Bool.and_eq_true_iff.mp lit).1
      first
        | exact plain (sp := e.sp) h rfl rfl rfl rfl
        | refine specialized (k := s.within.getD "") (sp := e.sp) h ?_ rfl rfl ?_ <;> rw [own] <;> rfl

end PreservesTypes
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
