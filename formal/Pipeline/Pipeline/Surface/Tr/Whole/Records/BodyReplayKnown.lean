import Pipeline.Surface.Tr.Whole.Records.BodyArmSource

/-! F0019, #440. Replay precedes flat and ordered matching, including
inside a bound checked before later constructors were declared. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx replayPattern replaySite constructorFields)

private theorem structNotCtor {a : Cx} {t fs} (row : a.structFields t = .ok fs)
    (path : _root_.Surface.Path) : constructorFields a t path = none := by
  cases t <;> try contradiction
  dsimp only [Cx.structFields] at row
  split at row <;> try contradiction
  rename_i hit
  simp only [constructorFields,Cx.lookupCtor,Cx.ctorInfo,hit]
  rfl

/-- Missing constructors cannot survive a successful replay. The
recursive checks use the payload types at the scanner's own lookup,
so this proof does not require declaration tables to remain fixed. -/
theorem PatternKnown.ofReplay {a : Cx} {t : Check.Ty} {q : Pattern} {d : Nat}
    (clean : replayPattern a d t q = none) : PatternKnown a q t := by
  induction d generalizing t q with
  | zero => contradiction
  | succ d ih =>
    obtain ⟨k,s⟩ := q
    cases k <;> try exact PatternKnown.simple rfl
    all_goals rw [replayPattern] at clean
    case tuple ps =>
      apply PatternKnown.tuple
      rintro ts rfl ⟨p,u⟩ hit
      exact ih (List.findSome?_eq_none_iff.mp clean (p,u) hit)
    case positional path ps =>
      dsimp only at clean
      cases read : a.lookupCtor t path with
      | none => rw [read] at clean; contradiction
      | some row =>
        obtain ⟨i,name,fs⟩ := row
        rw [read] at clean
        dsimp only at clean
        split at clean <;> try contradiction
        apply PatternKnown.positional (fs := fs) (by rw [constructorFields,read]; rfl)
        rw [List.zip_map_right]
        intro child hit
        obtain ⟨⟨p,f⟩,mem,rfl⟩ := List.mem_map.mp hit
        exact ih (List.findSome?_eq_none_iff.mp clean (p,f) mem)
    case named path ps rest =>
      cases row : a.structFields t with
      | ok fs => exact PatternKnown.struct (structNotCtor row path) (by rw [row]; rfl)
      | error =>
        dsimp only at clean
        rw [row] at clean
        dsimp only at clean
        cases read : a.lookupCtor t path with
        | none => rw [read] at clean; contradiction
        | some data =>
          obtain ⟨i,name,fs⟩ := data
          rw [read] at clean
          dsimp only at clean
          split at clean <;> try contradiction
          apply PatternKnown.named (fs := fs) (by rw [constructorFields,read]; rfl)
          intro child hit
          obtain ⟨⟨x,v⟩,mem,found⟩ := List.mem_filterMap.mp hit
          have pass := List.findSome?_eq_none_iff.mp clean (x,v) mem
          cases field : fs.find? (·.name == x.text) <;>
            simp only [field,Option.bind_none,Option.bind_some,Bind.bind,pure] at found pass
          · contradiction
          cases found
          intro _ _ _ why
          exact ih pass why

namespace ArmPlan
variable {c : ScanCx} {t : Check.Ty} {d n : Nat} {p : Pattern} {s z : Span}
  {xs : List Arm} {step : Bool}

theorem AlternativesKnown.ofReplay (clean : replayPattern c d t p = none) :
    AlternativesKnown c t p := by
  intro q alt
  induction alt generalizing d with
  | here => exact PatternKnown.ofReplay clean
  | or item _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [replayPattern] at clean
      exact ih (List.findSome?_eq_none_iff.mp clean _ item)

theorem Issue.noMissing (gap : Issue c t (plan c s step t n xs) z .missingRecord) : False := by
  cases replay : replaySite c t xs with
  | some =>
    rw [plan,replay] at gap
    cases gap
  | none =>
    obtain ⟨q,y,_,⟨pat,site,mem,alt⟩,why⟩ := gap.source
    have clean := List.findSome?_eq_none_iff.mp replay (.mk pat y site) mem
    exact AlternativesKnown.ofReplay (c := c) clean q alt why rfl

end ArmPlan

/-- Once the scrutinee type is present, a local match failure must
be a named limit. All missing records lie strictly inside children. -/
theorem Frontier.matchRecorded {c : ScanCx} {p : BodyLimits.Problem} {i n s x xs t}
    (more : Frontier p i (.job c n (.value (.mk (.match_ x xs) s))))
    (read : BodyLimits.typed c x.sp = some t) : False := by
  generalize eq : ExprKind.match_ x xs = k at more
  cases more with
  | missing _ _ why =>
    subst k
    cases why with
    | scrutinee miss => exact nomatch miss.symm.trans read
    | arm _ why => exact why.noMissing
  | path form | nonValue form | compound form => subst k; cases form
  | record => contradiction
  | emptyType =>
    have ne : ∀ a : CollectionLiteral, ExprKind.match_ x xs ≠ a.kind := by
      rintro (⟨t,_⟩ | _) h
      · cases t <;> cases h
      cases h
    exact False.elim (ne _ eq)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
