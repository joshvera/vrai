import Pipeline.Surface.Tr.Whole.Records.BodyBinderValid

/-! F0019, #440. The checker supplied a type for each binder and
checked every tuple component as a binding. Local lookup failures
are impossible at such a visit, including a repeated visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx RequestRoots roots)
open NamedDispatch
variable {c : ScanCx} {g : Graph} {m : String} {rs : RequestRoots c.st}
  {bs : List Binder} {s loc : Span} {x : Expr}

theorem NamedDispatch.BinderPath.CheckedPatterns.noGap
    (ok : BinderPath.CheckedPatterns c bs) (hc : Check.checkModel g m true = .ok c.st)
    (gap : Requirements.BinderGap c bs loc) : False := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  exact ok.sites.patternOnly (BodyHistory.Index.recorded history) gap
    (fun hit _ _ why => ok.known hit why)

/-- Covers the action-choice alternative of RecursiveSite directly,
without requiring the original action entry again. -/
theorem Choices.Trace.noGap {body : AnyBody} (trace : Choices.Trace c bs body s)
    (hc : Check.checkModel g m true = .ok c.st)
    (gap : Requirements.BinderGap c bs loc) : False := by
  obtain ⟨_,_,loop,_⟩ := BinderPath.choice trace
  exact loop.checkedPatterns.noGap hc gap

namespace NamedDispatch

theorem Framed.noCollectionGap {seq filter}
    (seen : Framed c (.mk (BinderVisit.collect seq x bs filter) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (gap : Requirements.BinderGap c bs loc) : False := by
  obtain ⟨_,_,_,_,path,known,later⟩ := seen.comprehensionPath
  exact (path.loop known later).checkedPatterns.noGap hc gap

theorem Framed.noQuantifierGap {q body} (seen : Framed c (.mk (.quant q bs body) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (gap : Requirements.BinderGap c bs loc) : False := by
  obtain ⟨_,_,_,_,path,known,later⟩ := seen.quantifierPath
  exact (path.loop known later).checkedPatterns.noGap hc gap

/-- The seven compound forms share a single elimination rule. Ordinary
calls need the clean frontier site to rule out inherited resolutions.
The binder cases need only checker history. -/
theorem Framed.noLookup {kind i n err} (seen : Framed c (.mk kind s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (lookup : CompoundLookup c n kind s err)
    (gap : Frontier err i (.job c n (.value (.mk kind s))))
    (bad : Child.run i (.job c n (.value (.mk kind s))) = .error err) : False := by
  obtain ⟨_,_,source⟩ := lookup.source
  cases source with
  | field => exact seen.noField hc selected lookup
  | method => exact seen.noMethod hc selected lookup
  | call head =>
    rcases head with ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩
    · exact seen.noCall hc selected lookup gap bad
    · exact lookup.noSpecialized hc selected
  | setOf miss => exact Framed.noCollectionGap (seq := false) seen hc miss
  | seqOf miss => exact Framed.noCollectionGap (seq := true) seen hc miss
  | mapOf miss => exact seen.checkedMap.noGap hc miss
  | quant miss => exact seen.noQuantifierGap hc miss

/-- A failed child of a framed value must leave the current visit.
Continue at a smaller child depth with either a callee or the checker
that supplied a range endpoint. -/
theorem Framed.exit {hist : BodyHistory.History g m c.st} {idx q i n j leaf err}
    (seen : Framed c x)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (caller : BodyHistory.At hist idx q) (owner : c.key = q.key)
    (valid : c.unit < c.st.units.size) (path : ChildPath i (.job c n (.value x)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    (∃ k child, k < i ∧ StatementSlot.BlockTarget c.st child ∧ ChildPath k child j leaf) ∨
    ∃ a : ScanCx, ∃ k code unit y adj fuel, k < i ∧ a.st = c.st ∧ a.key = q.key ∧
      c.st.boundExprs.get? code = some (y,unit,adj) ∧
      CheckedEndpoint (endpoint a code unit) y ∧
      ChildPath k (.job (endpoint a code unit) fuel (.value y)) j leaf := by
  cases seen.binders hc selected caller rfl owner valid path gap bad with
  | callee lt target tail => exact .inl ⟨_,_,lt,target,tail⟩
  | @lookup a _ _ _ state _ _ localVisit atSite _ lookup =>
    subst leaf
    obtain ⟨_,chosen⟩ := show ∃ r : RequestRoots a.st, roots a.st = .ok r from by
      rw [state]
      exact ⟨_,selected⟩
    exact False.elim (localVisit.noLookup (state.symm ▸ hc) chosen lookup gap bad)
  | bound lt state key hit writer tail =>
    exact .inr ⟨_,_,_,_,_,_,_,lt,state,key,hit,writer,tail⟩

end NamedDispatch
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
