import Pipeline.Surface.Tr.Whole.Records.BodyDomainSize

/-! F0019, #440. A missing recording during a type cardinality
calculation ends at an absent range endpoint. Preserve its key
and budget even under products, variants, sets and maps. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Sizing
open _root_.Surface
open BodyLimits (ScanCx)
variable {c : ScanCx} {a : Sizing}

def MissingSource (c : ScanCx) (a : Sizing) : Prop :=
  a.result = .error .missingRecord →
    ∃ before key fuel, a.targets = before ++ [(key,fuel)] ∧ c.st.boundExprs.get? key = none

private theorem counted {n} : MissingSource c (count n) := by intro bad; cases bad
private theorem stopped {tag} : MissingSource c (fault tag) := by intro bad; cases bad

private theorem MissingSource.bind {f : Nat → Sizing} (left : MissingSource c a)
    (right : ∀ n, MissingSource c (f n)) : MissingSource c (a.next f) := by
  unfold next
  split
  · exact left
  rename_i n _
  intro bad
  obtain ⟨before,key,fuel,order,miss⟩ := right n bad
  exact ⟨a.targets ++ before,key,fuel,by simp only [order,List.append_assoc],miss⟩

private theorem foldSource {α} {f : α → Sizing} (each : ∀ x, MissingSource c (f x))
    (op : Nat → Nat → Nat) (xs : List α) (n : Nat) : MissingSource c (fold f op xs n) := by
  induction xs generalizing n with
  | nil => exact counted
  | cons x xs ih => exact (each x).bind (fun _ => ih _)

private theorem productSource {f : Check.Ty → Sizing} (each : ∀ x, MissingSource c (f x))
    (xs : List Check.Ty) : MissingSource c (product f xs) := by
  unfold product
  apply (foldSource each _ _ _).bind
  intro n
  split
  · exact stopped
  exact counted

private theorem boundSource (fuel : Nat) (key : String) : MissingSource c (bound c fuel key) := by
  intro bad
  refine ⟨[],key,fuel-2,rfl,?_⟩
  simp only [bound] at bad
  cases h : c.st.boundExprs.get? key with
  | none => rfl
  | some => rw [h] at bad; contradiction

private theorem intervalSource (fuel : Nat) (lo hi : String) :
    MissingSource c (interval c fuel lo hi) := by
  unfold interval
  refine (boundSource _ _).bind fun _ => (boundSource _ _).bind fun _ => ?_
  split
  · exact counted
  exact stopped

theorem missingSource (c : ScanCx) (n : Nat) (step : BodyLimits.DomainStep) (t : Check.Ty) :
    MissingSource c (ofType c n step t) := by
  induction n generalizing step t with
  | zero => exact stopped
  | succ n ih =>
    cases step with
    | typeDom => exact ih _ _
    | tyDom =>
      cases t <;> try first | exact counted | exact stopped | exact intervalSource _ _ _
      case set a => exact (ih .typeDom a).bind fun _ => counted
      case map k v => exact (ih .typeDom k).bind fun _ => (ih .typeDom v).bind fun _ => counted
      case def_ i =>
        unfold ofType
        dsimp only
        cases c.st.types[i]? with
        | none => exact stopped
        | some defn =>
          obtain ⟨_,kind⟩ := defn
          cases kind <;> first | exact counted | exact stopped
    | tyVals =>
      cases t <;> try first | exact ih _ _ | exact productSource (ih .tyVals) _
      case def_ i =>
        unfold ofType
        dsimp only
        cases c.st.types[i]? with
        | none => exact ih _ _
        | some defn =>
          obtain ⟨_,kind⟩ := defn
          cases kind <;> first | exact ih _ _ | exact productSource (ih .tyVals) _
    | variantVals =>
      unfold ofType
      exact foldSource (fun (k : Check.Ctor) => productSource (ih .tyVals) (k.fields.map (·.ty))) _ _ _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Sizing
