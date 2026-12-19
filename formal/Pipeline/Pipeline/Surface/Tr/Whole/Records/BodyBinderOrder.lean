import Pipeline.Surface.Tr.Whole.Records.BodyRecordLookup

/-! F0019, #440. A comprehension or quantifier checks each domain
before introducing that binder. Retain the actual expression visit
and the effects of pattern binding before the next domain. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory BodyHistory.Slots Arguments
open BodyLimits.Occurrence (Node)
open Conditions (Part)

namespace NamedDispatch
variable {b z : St}

/-- Scope, binding and context operations preserve both roles. A
type-only frame can still include a dispatch resolution. -/
structure Quiet (b z : St) : Prop where
  frame : Arguments.Frame b z
  names : ∀ {k : FocusAt true}, State k b → State k z

theorem quiet {α} [Support α] {p : Check.M α} {out}
    (progress : Pass.Safe p) (safe : ∀ {names} {k : FocusAt names}, Slots.Safe k p)
    (run : p.run b = .ok (out,z)) : Quiet b z :=
  ⟨Arguments.frame progress (fun {_} => safe) run,fun start => (safe start run).1⟩

end NamedDispatch

namespace BinderVisit
open NamedDispatch (Quiet)
variable {b a z : St} {bs : List Binder} {p : Pattern} {s : Span} {e : Expr}
  {w : Option Check.Ty} {d : Nat} {t : Check.Ty} {seq : Bool} {dom : Domain}

/-- Scope and pattern operations occur between value visits. Preserve
the actual recording tables as well as the two protected source slots. -/
structure Passage (b z : St) : Prop extends Quiet b z where
  trail : Index.TypeTrail b z
  unchanged : z.tyAt = b.tyAt

theorem Passage.enter (run : Check.enter.run b = .ok ((),a)) : Passage b a := by
  refine ⟨NamedDispatch.quiet Pass.Safe.enter (fun {_ _} => Safe.enter) run,?_,?_⟩
  all_goals cases run
  · exact Index.Extent.trail (Index.Extent.refl (Index.extent b))
  rfl

theorem Passage.leave (run : Check.leave.run b = .ok ((),a)) : Passage b a := by
  refine ⟨NamedDispatch.quiet Pass.Safe.leave (fun {_ _} => Safe.leave) run,?_,?_⟩
  all_goals cases run
  · exact Index.Extent.trail (Index.Extent.refl (Index.extent b))
  rfl

inductive Step : St → Node → St → Prop where
  | part {b a d w x v} (run : (Part.run d w x).run b = .ok (v,a))
      (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) w) :
      Step b x.node a
  | value {b a d w e v p s} (run : (Check.exprAt d e w).run b = .ok (v,a))
      (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) w) :
      Step b (.binder (.mk p (.in_ e) s)) a
  | type {b a d w t te p s} (run : (Check.domainWantAt d (.type te) w).run b = .ok (t,a))
      (valid : Index.State (Index.extent b) b) (trail : Index.TypeTrail b a) :
      Step b (.binder (.mk p (.type te) s)) a

inductive Visits : St → List Node → St → Prop where
  | nil {b : St} : Visits b [] b
  | skip {b a z xs} (frame : Passage b a) (rest : Visits a xs z) : Visits b xs z
  | cons {b a z x xs} (first : Step b x a) (rest : Visits a xs z) : Visits b (x :: xs) z

theorem Visits.append {xs ys} (left : Visits b xs a) (right : Visits a ys z) :
    Visits b (xs ++ ys) z := by
  induction left with
  | nil => exact right
  | skip h _ ih => exact .skip h (ih right)
  | cons h _ ih => exact .cons h (ih right)

theorem Visits.finish {xs} (left : Visits b xs a) (right : Passage a z) : Visits b xs z := by
  simpa using left.append (.skip right .nil)

def inputs (bs : List Binder) := bs.map Node.binder

theorem valueDomain (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) w)
    (run : (Check.valueDomainAt d e w seq).run b = .ok (t,a)) :
    Step b (.binder (.mk p (.in_ e) s)) a := by
  cases d with
  | zero => rw [Check.valueDomainAt] at run; contradiction
  | succ d =>
    rw [Check.valueDomainAt.eq_def] at run
    dsimp only at run
    obtain ⟨v,_,hit,rest⟩ := bindRun run
    have good : Index.Good (Index.extent b) (if seq then none else w.map Check.Ty.set) := by
      cases seq <;> cases w <;> simp only [Option.map,Bool.false_eq_true,↓reduceIte] <;> checker_index
    split at rest
    · cases rest; exact .value hit valid good
    · split at rest
      · cases rest; exact .value hit valid good
      · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction

theorem domainWant (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) w)
    (run : (Check.domainWantAt d dom w).run b = .ok (t,a)) :
    Step b (.binder (.mk p dom s)) a := by
  cases dom with
  | type =>
    have grow := (Index.step d).domainWantAt _ _ dest (Index.Extent.refl _) valid run
    exact .type run valid (Index.Extent.trail grow.1)
  | in_ e =>
    cases d with
    | zero => rw [Check.domainWantAt] at run; contradiction
    | succ d =>
      rw [Check.domainWantAt.eq_def] at run
      exact valueDomain valid dest run

private abbrev Acc := List Check.Ty × List String

private def One (x : Binder) (acc : Acc) (f : M (ForInStep Acc)) :=
  ∀ ⦃b⦄, Index.Good (Index.extent b) acc → Index.State (Index.extent b) b → ∀ ⦃out a⦄, f.run b = .ok (out,a) →
    (∃ next, out = .yield next ∧ Index.Good (Index.extent a) next) ∧ Index.State (Index.extent a) a ∧ Visits b [.binder x] a

private theorem many {out acc : Acc} {f : Binder → Acc → M (ForInStep Acc)}
    (valid : Index.State (Index.extent b) b) (loop : (forIn bs acc f).run b = .ok (out,a))
    (init : Index.Good (Index.extent b) acc) (step : ∀ x acc, One x acc (f x acc)) : Visits b (inputs bs) a := by
  induction bs generalizing b acc with
  | nil => cases loop; exact .nil
  | cons x xs ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨_,_,first,rest⟩ := bindRun loop
    obtain ⟨⟨_,rfl,ready⟩,next,head⟩ := step x acc init valid first
    exact head.append (ih next rest ready)

private def Finish (acc : Acc) (t : Check.Ty) (f : M (ForInStep Acc)) :=
  ∀ ⦃b⦄, Index.State (Index.extent b) b → Index.Good (Index.extent b) acc → Index.Good (Index.extent b) t →
    ∀ ⦃out a⦄, f.run b = .ok (out,a) →
      (∃ next, out = .yield next ∧ Index.Good (Index.extent a) next) ∧ Index.State (Index.extent a) a ∧ Passage b a

private theorem finishStep {acc : Acc} {f : M (ForInStep Acc)}
    (index : ∀ {n}, Index.Good n acc → Index.Good n t → Index.Safe n f)
    (eff : Pass.Safe f) (slots : ∀ {names} {k : FocusAt names}, Slots.Safe k f)
    (same : ∀ {r : St}, BodyExpr.Lexical.Keeps (fun s => s.tyAt = r.tyAt) f)
    (yielded : ∀ b a result, f.run b = .ok (result,a) → ∃ acc, result = .yield acc) :
    Finish acc t f := by
  intro b valid init good out a run
  obtain ⟨le,ready,hit⟩ := index init good (Index.Extent.refl _) valid run
  obtain ⟨_,rfl⟩ := yielded _ _ _ run
  exact ⟨⟨_,rfl,hit⟩,ready,NamedDispatch.quiet eff (@slots) run,Index.Extent.trail le,same rfl run⟩

private theorem oneValue {acc : Acc} {g : Check.Ty → M (ForInStep Acc)}
    (next : ∀ t, Finish acc t (g t)) :
    One (.mk p (.in_ e) s) acc (Check.valueDomainAt d e none seq >>= g) := by
  intro b init valid out a run
  obtain ⟨t,_,first,last⟩ := bindRun run
  have dest : Index.Good (Index.extent b) (none : Option Check.Ty) := by checker_index
  obtain ⟨le,ready,good⟩ := (Index.step d).valueDomainAt _ _ _ dest (Index.Extent.refl _) valid first
  obtain ⟨eq,final,post⟩ := next t ready (Index.Bound.more le init) good last
  exact ⟨eq,final,.cons (valueDomain valid dest first) (.skip post .nil)⟩

private theorem oneType {acc : Acc} {g : Check.Ty → M (ForInStep Acc)} {te}
    (next : ∀ t, Finish acc t (g t)) :
    One (.mk p (.type te) s) acc (Check.domainWantAt d (.type te) none >>= g) := by
  intro b init valid out a run
  obtain ⟨t,_,first,last⟩ := bindRun run
  have dest : Index.Good (Index.extent b) (none : Option Check.Ty) := by checker_index
  obtain ⟨le,ready,good⟩ := (Index.step d).domainWantAt _ _ dest (Index.Extent.refl _) valid first
  obtain ⟨eq,final,post⟩ := next t ready (Index.Bound.more le init) good last
  exact ⟨eq,final,.cons (.type first valid (Index.Extent.trail le)) (.skip post .nil)⟩

set_option maxHeartbeats 2500000 in
theorem binders {out} (valid : Index.State (Index.extent b) b)
    (run : (Check.bindersAt d bs seq).run b = .ok (out,a)) :
    Visits b (inputs bs) a := by
  cases d with
  | zero => rw [Check.bindersAt] at run; contradiction
  | succ d =>
    rw [Check.bindersAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,loop,done⟩ := bindRun run
    cases done
    apply many valid loop
    · checker_index
    rintro ⟨q,dom,pos⟩ acc
    have _ih := Index.step d
    have _eff := Pass.step d
    have _slots := Slots.step d
    cases dom <;> dsimp only
    all_goals
      first | apply oneValue | apply oneType
      intro t
      apply finishStep (acc := acc) (t := t)
      · intro n init good; checker_index
      · checker_effect
      · intro names k; checker_slots
      · intro r; early_type_effect
      intro b a result checked
      repeat' first | split at checked | (obtain ⟨_,_,_,checked⟩ := bindRun checked)
      all_goals first | contradiction | cases checked; exact ⟨_,rfl⟩

end BinderVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
