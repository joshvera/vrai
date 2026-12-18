import Pipeline.Surface.Tr.Whole.Records.BodyEndpointHeader
import Pipeline.Surface.Tr.Whole.Records.CheckerIndexHeaders

/-! F0019, #440. A reused signature can revisit a bound without
writing a name. Locate its first ordinary entry before reasoning
about a later read, including when the visits straddle installation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
open _root_.Surface
open _root_.Surface.Check (St Res)
open BodyHistory
open BodyHistory.Pass (During NameSite HeaderTypes HeaderWalk Unique)

variable {s a t : St} {p : NameSite} {r : Res}

/-- A receiver check or an explicit parameter or result check, in
the actual state inside the temporary Self scope. -/
inductive Read : St → St → Prop where
  | receiver {s t n ty} (run : (Check.namedType n).run s = .ok (ty,t)) : Read s t
  | annotation {s t te ty} (run : (Check.ty te).run s = .ok (ty,t)) : Read s t

def First (s t : St) (p : NameSite) (r : Res) : Prop :=
  ∃ b z, During s b ∧ Read b z ∧ During z t ∧
    b.resAt.get? p = none ∧ z.resAt.get? p = some r

structure Segment (s t : St) : Prop where
  during : During s t
  first : ∀ p r, Pass.Uncontested t none p → s.resAt.get? p = none →
    t.resAt.get? p = some r → First s t p r

namespace Segment

theorem same (frame : During s t) (names : t.resAt = s.resAt) : Segment s t := by
  refine ⟨frame,?_⟩
  intro p r _ miss hit
  rw [names,miss] at hit
  contradiction

theorem trans (x : Segment s a) (y : Segment a t) : Segment s t := by
  refine ⟨x.during.trans y.during,?_⟩
  intro p r clean miss hit
  obtain ⟨mid,keep⟩ := y.during.resolutions none p clean
  cases old : a.resAt.get? p with
  | none =>
    obtain ⟨b,z,pre,read,post,absent,found⟩ := y.first p r clean old hit
    exact ⟨b,z,x.during.trans pre,read,post,absent,found⟩
  | some val =>
    have eq : some r = some val := hit.symm.trans (keep _ old)
    cases Option.some.inj eq
    obtain ⟨b,z,pre,read,post,absent,found⟩ := x.first p _ mid miss old
    exact ⟨b,z,pre,read,post.trans y.during,absent,found⟩

theorem one (read : Read s t) : Segment s t := by
  refine ⟨?_,fun _ _ _ miss hit => ⟨s,t,.refl _,read,.refl _,miss,hit⟩⟩
  cases read with
  | @receiver n ty run =>
    exact (((Pass.step checkDepth).namedTypeAt n).progress (b := true) run).during
  | @annotation te ty run =>
    exact (((Pass.step checkDepth).tyAt te).progress (b := true) run).during

local macro "header_meta" : tactic =>
  `(tactic| exact Segment.same ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,
    .same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl,
    .same rfl rfl,.same rfl rfl rfl⟩ rfl)

theorem selfType {o te ty}
    (run : (Check.withSelfTy o (Check.ty te)).run s = .ok (ty,t)) : Segment s t := by
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  have actual := Pass.uncatch good (fun _ => ⟨_,rfl⟩)
  have inner := one (.annotation (te := te) actual)
  exact (Segment.trans (s := s) (by header_meta) inner).trans (by header_meta)

theorem parameters {o xs init ps}
    (ok : (Pass.paramTypes (fun te => Check.withSelfTy o (Check.ty te)) xs init).run s =
      .ok (ps,t)) : Segment s t := by
  unfold Pass.paramTypes at ok
  induction xs generalizing init s with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact .same (.refl _) rfl
  | cons p xs ih =>
    cases p with
    | mk n pt sp =>
      rw [List.forIn_cons] at ok
      obtain ⟨v,a,first,rest⟩ := bindRun ok
      obtain ⟨x,y,run,last⟩ := bindRun first
      cases last
      exact (selfType run).trans (ih rest)

theorem header (typed : HeaderTypes s t row) : Segment s t := by
  induction typed with
  | formula => exact .same (.refl _) rfl
  | @typed x y z o owner init ps rt f row own start params result shape =>
    have recv : Segment s x := by
      cases o with
      | none => cases own; exact .same (.refl _) rfl
      | some id =>
        rw [Option.mapM_some, ← bind_pure_comp] at own
        obtain ⟨_,_,hit,last⟩ := bindRun own
        cases last
        exact one (.receiver hit)
    exact recv.trans ((parameters params).trans (selfType result))
  | @fields z t row ty fs _ query ih =>
    have eq : t = z := by
      cases ty <;> simp [Check.structFields,Check.defOf,StateT.run_bind,StateT.run_get,
        pure_bind,StateT.run_pure] at query <;> try (cases query; rfl)
      split at query <;> cases query <;> rfl
    subst t
    exact ih

private theorem trail (h : HeaderWalk s t) : Pass.Trail s t := by
  induction h with
  | metadata same =>
    unfold Pass.HeaderMeta at same
    rw [same]
    exact ⟨⟨rfl,rfl,rfl⟩,List.suffix_refl _⟩
  | append _ _ left right => exact left.trans right
  | install _ _ _ _ _ stage => exact stage.trail

theorem walk (h : HeaderWalk s t) (distinct : Unique t) : Segment s t := by
  induction h with
  | metadata same =>
    unfold Pass.HeaderMeta at same
    rw [same]
    header_meta
  | append _ later left right =>
    exact (left ((trail later).unique distinct)).trans (right distinct)
  | @install s z j k row v eq fresh types pre stage =>
    have last : Pass.Trail z (Pass.putCall z k row) := ⟨⟨rfl,rfl,rfl⟩,List.suffix_refl _⟩
    have miss := Index.headerFresh v eq fresh pre (last.unique distinct)
    have calls : Pass.CallFrame z (Pass.putCall z k row) := by
      refine ⟨last.order,?_⟩
      intro _ name value read
      have ne : k ≠ name := by intro eq; rw [← eq,miss] at read; contradiction
      simp only [Pass.putCall,Std.HashMap.get?_insert,beq_iff_eq,ne,↓reduceIte,read]
    have getters : Pass.GetterFrame z (Pass.putCall z k row) :=
      ⟨List.Subset.refl _,fun nd h => h.transfer (t := Pass.putCall z k row) rfl (calls.read nd)⟩
    have after : Segment z (Pass.putCall z k row) := Segment.same
      ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,calls,
        .same rfl,getters,.same rfl rfl rfl⟩ rfl
    exact (Segment.trans (s := s) (by header_meta) (header types)).trans after

theorem register (run : Check.declareCallables.run s = .ok ((),t))
    (distinct : Unique t) : Segment s t :=
  walk (Pass.declareWalk run).2 distinct

theorem origin (h : Segment s t) (clean : Pass.Uncontested t none p)
    (hit : t.resAt.get? p = some r) :
    s.resAt.get? p = some r ∨ First s t p r := by
  cases old : s.resAt.get? p with
  | none => exact .inr (h.first _ _ clean old hit)
  | some val =>
    exact .inl (((h.during.resolutions none p clean).2 val old).symm.trans hit)

end Segment

/-- Even a reader in a different specialization uses the ordinary
entry from the first check. The scanner's own clash test suffices. -/
theorem Source.preserve {c : BodyLimits.ScanCx} {roots : BodyLimits.RequestRoots c.st}
    {u f sp g m key} (src : Source c.st u f sp) (hist : History g m c.st)
    (selected : BodyLimits.roots c.st = .ok roots)
    (clean : BodyLimits.Failure.resolutionClash (endpoint c key u) sp = false)
    (checks : Segment s t) (later : Pass.ResFrame t c.st)
    (hit : t.resAt.get? (u,sp.lo,sp.hi) = some r) :
    BodyLimits.resolved (endpoint c key u) sp = some r ∧
      (s.resAt.get? (u,sp.lo,sp.hi) = some r ∨ First s t (u,sp.lo,sp.hi) r) := by
  have absent := src.ordinary hist selected (c.st.boundOwner key)
  have clear : Pass.Uncontested c.st none (u,sp.lo,sp.hi) := by
    left
    simpa only [BodyLimits.Failure.resolutionClash,endpoint,Std.HashMap.contains_eq_isSome_getElem?,
      ← Std.HashMap.get?_eq_getElem?,absent,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using clean
  obtain ⟨mid,keep⟩ := later none _ clear
  rw [src.read hist selected]
  exact ⟨keep r hit,checks.origin mid hit⟩
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
