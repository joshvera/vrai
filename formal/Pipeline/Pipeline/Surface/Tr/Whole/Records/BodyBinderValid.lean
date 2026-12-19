import Pipeline.Surface.Tr.Whole.Records.BodyConstantPattern

/-! F0019, #440. Both pattern tables contain types allocated by the
checker. Every endpoint demanded while sizing such a type belongs to
a checked range, even under a product or a variant payload. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory.Index (Good extent State Nominal)
open BodyLimits (ScanCx)
variable {c : ScanCx} {t : Check.Ty}

theorem recordedPattern (inv : State (extent c.st) c.st) {s : Span}
    (read : c.patTyRec c.unit s = some t) : Good (extent c.st) t := by
  unfold Cx.patTyRec at read
  cases h : c.st.monoPat.get? (c.key,c.unit,s.lo,s.hi) with
  | some u =>
    rw [h] at read
    cases read
    exact inv.monoPat _ _ h
  | none =>
    rw [h] at read
    exact inv.patTy _ _ read

namespace Sizing

/-- Preserve all visits, not just the last target in a failed traversal. -/
def Retained (c : ScanCx) (a : Sizing) : Prop :=
  ∀ ⦃key fuel⦄, (key,fuel) ∈ a.targets → c.st.boundExprs.get? key ≠ none

private theorem counted {n} : Retained c (count n) := by intro _ _ h; cases h
private theorem stopped {tag} : Retained c (fault tag) := by intro _ _ h; cases h

private theorem Retained.bind {a : Sizing} {f : Nat → Sizing} (left : Retained c a)
    (right : ∀ n, Retained c (f n)) : Retained c (a.next f) := by
  unfold next
  split
  · exact left
  rename_i n _
  intro key fuel hit
  exact (List.mem_append.mp hit).elim (fun h => left h) (fun h => right n h)

private theorem foldRetained {α} [BodyHistory.Index.Bound α] {f : α → Sizing}
    (each : ∀ x, Good (extent c.st) x → Retained c (f x))
    (op : Nat → Nat → Nat) {xs : List α} (valid : Good (extent c.st) xs) (n : Nat) :
    Retained c (fold f op xs n) := by
  induction xs generalizing n with
  | nil => exact counted
  | cons x xs ih =>
    obtain ⟨hd,tl⟩ := Good.uncons valid
    exact (each _ hd).bind fun _ => ih tl _

private theorem productRetained {f : Check.Ty → Sizing}
    (each : ∀ x, Good (extent c.st) x → Retained c (f x))
    {xs : List Check.Ty} (valid : Good (extent c.st) xs) :
    Retained c (product f xs) := by
  unfold product
  apply (foldRetained each _ valid _).bind
  intro n
  split
  · exact stopped
  exact counted

private theorem intervalRetained {lo hi : String} (fuel : Nat)
    (valid : Good (extent c.st) (Check.Ty.range lo hi)) : Retained c (interval c fuel lo hi) := by
  cases (show Nominal _ _ from valid) with
  | scalar bad => contradiction
  | range src =>
    obtain ⟨_,_,_,_,_,_,_,run,rest⟩ := src
    have one : ∀ k ∈ [lo,hi], Retained c (bound c fuel k) := by
      intro k side key n hit
      cases List.mem_singleton.mp hit
      exact intervalRecorded run rest side
    unfold interval
    refine (one lo (by simp)).bind fun _ => (one hi (by simp)).bind fun _ => ?_
    split
    · exact counted
    exact stopped

private theorem fieldTypes {fs : List Check.Field} (valid : Good (extent c.st) fs) :
    Good (extent c.st) (fs.map (·.ty)) := by
  intro t hit
  obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hit
  exact Good.field (valid f mem)

theorem constructors (rows : Good (extent c.st) c.st.types)
    (valid : Good (extent c.st) t) : Good (extent c.st) (BodyLimits.ctors c t) := by
  cases t <;> try exact Good.nil
  case option =>
    exact Good.cons (Good.makeCtor Good.nil) (Good.cons
      (Good.makeCtor (Good.cons (Good.makeField (Good.optTy valid)) Good.nil)) Good.nil)
  case def_ i =>
    unfold BodyLimits.ctors
    cases decl : c.st.types[i]? with
    | none => exact Good.nil
    | some row =>
      obtain ⟨_,kind⟩ := row
      cases kind <;> try exact Good.nil
      exact Good.variants (Good.kind (Good.unsome (Good.rewrite decl (Good.arrayIndex rows))))

theorem retained (rows : Good (extent c.st) c.st.types) (n : Nat)
    (step : BodyLimits.DomainStep) (t : Check.Ty) (valid : Good (extent c.st) t) :
    Retained c (ofType c n step t) := by
  induction n generalizing step t with
  | zero => exact stopped
  | succ n ih =>
    cases step with
    | typeDom => exact ih _ _ valid
    | tyDom =>
      cases t <;> try first | exact counted | exact stopped | exact intervalRetained _ valid
      case set => exact (ih .typeDom _ (Good.setTy valid)).bind fun _ => counted
      case map =>
        exact (ih .typeDom _ (Good.mapTy valid).1).bind fun _ =>
          (ih .typeDom _ (Good.mapTy valid).2).bind fun _ => counted
      case def_ i =>
        unfold ofType
        dsimp only
        cases c.st.types[i]? with
        | none => exact stopped
        | some row =>
          obtain ⟨_,kind⟩ := row
          cases kind <;> first | exact counted | exact stopped
    | tyVals =>
      cases t <;> try exact ih _ _ valid
      case tuple => exact productRetained (ih .tyVals) (Good.tupleTy valid)
      case def_ i =>
        unfold ofType
        dsimp only
        cases decl : c.st.types[i]? with
        | none => exact ih _ _ valid
        | some row =>
          obtain ⟨_,kind⟩ := row
          cases kind <;> try exact ih _ _ valid
          have ok := Good.unsome (Good.rewrite decl (Good.arrayIndex rows))
          exact productRetained (ih .tyVals) (fieldTypes (Good.records (Good.kind ok)))
    | variantVals =>
      unfold ofType
      exact foldRetained (fun _ h => productRetained (ih .tyVals) (fieldTypes (Good.fields h)))
        _ (constructors rows valid) _

end Sizing

/-- After the checked binder writes, only a failure inside pattern
checking can still be a local missing record. -/
theorem NamedDispatch.BinderPath.Present.patternOnly {bs : List Binder} {pos : Span}
    {goal : Prop} (sites : NamedDispatch.BinderPath.Present c bs)
    (inv : State (extent c.st) c.st) (gap : Requirements.BinderGap c bs pos)
    (pattern : ∀ {p dom loc t depth}, Binder.mk p dom loc ∈ bs →
      c.patTyRec c.unit p.sp = some t → Good (extent c.st) t →
      PatternIssue c true depth t p pos .missingRecord → goal) : goal := by
  refine sites.resolve gap ?_ ?_ ?_
  · intro p dom loc t _ read why
    rcases why with fault | ⟨eq,_⟩
    · exact False.elim (fault.allocated inv.types (recordedPattern inv read) rfl)
    · contradiction
  · intro p dom loc t depth hit read why
    exact pattern hit read (recordedPattern inv read) why
  · intro p dom t depth step before key fuel _ read order miss
    have keep := Sizing.retained (c := c) inv.types depth step t (recordedPattern inv read)
    exact False.elim (keep (key := key) (fuel := fuel) (by rw [order]; simp) miss)

theorem NamedDispatch.BinderPath.Recorded.patternOnly {bs : List Binder} {pos : Span}
    {goal : Prop} (sites : NamedDispatch.BinderPath.Recorded c bs)
    (inv : State (extent c.st) c.st) (gap : Requirements.BinderGap c bs pos)
    (pattern : ∀ {p dom loc t depth}, Binder.mk p dom loc ∈ bs →
      c.patTyRec c.unit p.sp = some t → Good (extent c.st) t →
      PatternIssue c true depth t p pos .missingRecord → goal) : goal :=
  NamedDispatch.BinderPath.Present.patternOnly (fun _ _ _ hit => (sites hit).present) inv gap pattern

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
