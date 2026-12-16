import Pipeline.Surface.Tr.Preservation.PureSurround

/-! # Experimental #249, changing only the named integer bound

Literal payloads affect neither placement nor the independent size
calculation once checked. Re-read the request to select its new invariant.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open _root_.Surface BlockAt

private theorem predicate_size (h : Surround) (s : Schema) (req : Requests)
    (k : Int) (fit : i64 k = true) :
    functionSize s req true (h.safeAt k).2 = functionSize s req true h.safe.2 := by
  have same (env : Env) (want : Option SortTy) :
      expr s true 16 env false want ((h.testAt k).term .selfValue) =
      expr s true 16 env false want (h.test.term .selfValue) := by
    have lit (w : Option SortTy) :
        expr s true 15 env false w (.mk (.int k) h.two) =
        expr s true 15 env false w (.mk (.int 2) h.two) := by
      rw [expr]
      change (do guard (i64 k); return ⟨.int,leaf⟩ : Option Typed) = _
      rw [fit]
      rfl
    unfold FieldLt.term Surround.testAt Surround.test
    conv => lhs; rw [expr]
    conv => rhs; rw [expr]
    simp only [lit]
    rfl
  simp only [functionSize,Surround.safeAt,Surround.safe,PredicateSites.header,
    Witness.receiver,block,List.forIn_nil,
    show (_root_.Surface.FnKind.fn == _root_.Surface.FnKind.action) = false from rfl,same]
  rfl

theorem ThresholdAgreement.predicates {d o h m u z x stmt ps e es w src t limit}
    (a : ThresholdAgreement limit d o h m u z x stmt ps e es w src t)
    (v : Valid (d.graph (m.threshold limit o h u [bindSite x stmt e]
      (ChoiceList.anyAt z es))) d.selection.key src) (n : Int) :
    predicate src.layout src.invariant (row "n" n) = some (decide (n < limit)) ∧
    t.model.M.invs.map (t.model.M.ev (targetEnv n)) = [.ok (.bool (decide (n < limit)))] := by
  obtain ⟨_,_,_,preds⟩ := MethodSites.threshold_fixed v
  obtain ⟨next,model⟩ := a.exactModel
  refine ⟨(preds n).2,?_⟩
  rw [model]
  exact congrArg (fun result => [result]) (MethodSites.threshold_eval (MethodSites.threshold_fits v) next n)

namespace Returns
variable {d : Outer} {o : Nat} {h : Surround} {m : MethodSites}
  {u z : Span} {p : ActionSites} {r : Returns} {c q b : Int} {src}

/-- Independent validity at the original threshold supplies the structural
checks for every replacement, including both signed endpoints. -/
theorem threshold_window (v : Valid (r.atFile d o h m u z p c q b) d.selection.key src) (limit : Int) :
    (∃ a, Valid (r.atThreshold limit d o h m u z p c q b) d.selection.key a) ↔ i64 limit = true := by
  constructor
  · rintro ⟨_,a⟩
    exact MethodSites.threshold_fits a
  · intro fit
    have wf : wellFormed (r.atThreshold limit d o h m u z p c q b) := v.2.1
    have ok : (bounded (r.atThreshold limit d o h m u z p c q b) d.selection.key).isSome =
        (bounded (r.atFile d o h m u z p c q b) d.selection.key).isSome := by
      have methods (k : Int) (ss e) : (m.threshold k o h u ss e).items =
          [h.start.2,(m.header u ss e).2,h.allowed.2,(h.safeAt k).2] := rfl
      change _ = (bounded (r.atThreshold 2 d o h m u z p c q b) d.selection.key).isSome
      unfold bounded
      rw [wf,show wellFormed (r.atThreshold 2 d o h m u z p c q b) = true from v.2.1]
      unfold atThreshold
      rw [d.read_eq,d.read_eq]
      unfold Witness.withMethods read
      simp only [List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
        List.mapM_cons,List.mapM_nil,Option.bind_some,pure,methods,predicate_size h _ _ limit fit,
        Option.isSome_filter,Option.any_bind,Function.comp_def,Option.any_some]
      rfl
    obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp (ok.trans (by rw [bounded_iff.mpr v]; rfl))
    exact ⟨a,bounded_iff.mp hit⟩

end Returns
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
