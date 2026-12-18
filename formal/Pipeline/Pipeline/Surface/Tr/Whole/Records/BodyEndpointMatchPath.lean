import Pipeline.Surface.Tr.Whole.Records.BodyReplayKnown
import Pipeline.Surface.Tr.Whole.Records.BodyEndpointMatch
import Pipeline.Surface.Tr.Whole.Records.BodyReplayMatch

/-! F0019, #440. Follow the actual failing match path. A later
narrowing to Nat cannot introduce a constructor lookup failure. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory
open BodyLimits (ScanCx Problem constructorFields)

variable {cut : Check.St} {c : ScanCx} {x : Expr} {xs : List Arm} {s : Span}
  {g : Graph} {m : String} {i n j : Nat} {leaf : Child} {err : Problem}

/-- Int and range have the same empty constructor and struct lookups
as Nat. In particular, a positional miss cannot arise from narrowing. -/
theorem PatternKnown.narrowed {a : Cx} {t : Check.Ty} {p : Pattern}
    (known : PatternKnown a p t) (narrows : Check.narrowsToNat t .nat = true) :
    PatternKnown a p .nat := by
  have no : ∀ path, constructorFields a t path = none := by
    intro path
    cases t <;> first | contradiction | rfl
  have flat : (a.structFields t).isOk = false := by
    cases t <;> first | contradiction | rfl
  intro fuel loc kind why eq
  cases why <;> try contradiction
  case positional => exact known (n := 1) (.positional (no _)) rfl
  case named => exact known (n := 1) (.named rfl (no _)) (by rw [flat]; rfl)

/-- A failure at the match itself must concern an alternative of a
checked arm. Retain the actual checker type and local table interval,
even when the scan reads Nat after a narrowing write. -/
def EndpointPatternGap (c : ScanCx) (d : Nat) (xs : List Arm) (z : Check.St) : Prop :=
  ∃ t p e loc, Arm.mk p e loc ∈ xs ∧ ValueArms.Visit {c with st := z} d t p e ∧
    ¬ ArmPlan.AlternativesKnown c t p

theorem EndpointPatternGap.excludes {d z} (failure : EndpointPatternGap c d xs z)
    (hc : Check.checkModel g m true = .ok c.st)
    {rs} (selected : BodyLimits.roots c.st = .ok rs)
    (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = []) (tables : Pass.Tables z c.st) :
    False := by
  obtain ⟨_,_,_,_,_,visit,miss⟩ := failure
  obtain ⟨_,_,_,_,_,_,pat,_,start,valid,home,post,_⟩ := visit
  obtain ⟨history⟩ := checkedHistory hc
  exact miss (PatternReplay.alternatives (BodyStmt.Guard.registered history selected)
    start valid pat home (post.trans tables) ready)

theorem EndpointRegion.matchGap {d b z w v} (reg : EndpointRegion c cut b z)
    (body : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) w).run b = .ok (v,z))
    (dest : Index.Good (Index.extent b) w)
    (hc : Check.checkModel g m true = .ok c.st)
    (gap : Frontier err i (.job c n (.value (.mk (.match_ x xs) s))))
    (bad : Child.run i (.job c n (.value (.mk (.match_ x xs) s))) = .error err) :
    EndpointPatternGap c d xs z := by
  obtain ⟨sv,_,first,child,arms⟩ := reg.matchVisits body dest
  have read := child.inferredType first hc (StatementSlot.scrutineeSite hc gap bad)
  cases gap.valueMatch with
  | scrutinee _ miss =>
    obtain ⟨_,hit⟩ := (child.full first Index.Good.none).checked.recorded
    exact nomatch miss.symm.trans hit
  | pattern saved _ source why =>
    obtain ⟨_,_,hit,alt⟩ := source
    refine ⟨sv.ty,_,_,_,hit,(arms hit).2,?_⟩
    intro known
    have pat : PatternKnown c _ sv.ty := known _ alt
    rcases read with exactType | ⟨narrow,nat⟩
    · cases Option.some.inj (exactType.symm.trans saved)
      exact pat why rfl
    cases Option.some.inj (nat.symm.trans saved)
    exact (pat.narrowed narrow) why rfl

/-- Follow the source arm selected by the flat probe or ordered retry.
Only a local constructor failure needs further declaration evidence. -/
theorem EndpointValue.matchPath (seen : EndpointValue c cut (.mk (.match_ x xs) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (bad : Child.run i (.job c n (.value (.mk (.match_ x xs) s))) = .error err)
    (path : ChildPath i (.job c n (.value (.mk (.match_ x xs) s))) j leaf)
    (gap : Frontier err j leaf) :
    (∃ k f y, k < i ∧ EndpointValue c cut y ∧ ChildPath k (.job c f (.value y)) j leaf) ∨
    ∃ d b w v z, (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) w).run b = .ok (v,z) ∧
      EndpointRegion c cut b z ∧ EndpointPatternGap c d xs z := by
  by_cases stop : Frontier err i (.job c n (.value (.mk (.match_ x xs) s)))
  · obtain ⟨_,_,_,_,_,body,dest,reg⟩ := seen.body
    exact .inr ⟨_,_,_,_,_,body,reg,reg.matchGap body dest hc stop bad⟩
  obtain ⟨input,arms⟩ := seen.matching
  exact .inl (StatementSlot.matchDescent (P := EndpointValue c cut) input
    (fun hit => arms hit) stop path gap)

/-- Pattern replay now discharges the local gap even during type
declaration. No final-table agreement or exact pre-narrowing type is
needed to descend to a strictly smaller recorded endpoint visit. -/
theorem EndpointValue.matchDescent (seen : EndpointValue c cut (.mk (.match_ x xs) s))
    (path : ChildPath i (.job c n (.value (.mk (.match_ x xs) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ EndpointValue c cut y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  obtain ⟨input,arms⟩ := seen.matching
  obtain ⟨_,read⟩ := input.checked.recorded
  exact StatementSlot.matchDescent (P := EndpointValue c cut) input
    (fun hit => arms hit) (fun stop => stop.matchRecorded read) path gap

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
