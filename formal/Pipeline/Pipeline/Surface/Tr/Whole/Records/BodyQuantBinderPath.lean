import Pipeline.Surface.Tr.Whole.Records.BodyNameBinder
import Pipeline.Surface.Tr.Whole.Records.BodyQuant

/-! F0019, #440. Retain both type and resolution slots across a
checked binder prefix, its selected domain and the remaining scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory BodyHistory.Slots
open BodyLimits.Occurrence (Node add)
open BinderVisit (inputs Visits collect result)
open BodyQuant (bindersFrom bindersRun bindersCons)
local notation "walk" => BodyLimits.Occurrence.visit

namespace BinderPath
variable {b a u z : St} {xs : List Node} {root : Expr}
  {d : Nat} {seq : Bool} {bs : List Binder} {w : Option Check.Ty} {v : V}
  {acc out : BodyQuant.History} {e : Expr} {s : Span} {g : Option Expr}
  {q : Quant} {body : _root_.Surface.Block}

private theorem nextIndex
    (valid : Index.State (Index.extent b) b) (init : Index.Good (Index.extent b) acc)
    (run : (bindersFrom d seq acc bs).run b = .ok (out,z)) :
    Index.State (Index.extent z) z ∧ Index.Good (Index.extent z) out := by
  have _ih := Index.step d
  have safe : Index.Safe (Index.extent b) (bindersFrom d seq acc bs) := by
    unfold bindersFrom
    checker_index
  exact (safe (Index.Extent.refl _) valid run).2

variable {pat : Pattern} {loc : Span} {prior rest : List Binder}

/-- Recording the pattern and extending the scope do not write either
of the two protected expression slots. This includes tuple patterns. -/
private theorem single {dom : Domain}
    (run : (bindersFrom d seq acc [.mk pat dom loc]).run b = .ok (out,z)) :
    ∃ t a, (match dom with
      | .in_ e => Check.valueDomainAt d e none seq
      | .type ty => Check.domainWantAt d (.type ty) none).run b = .ok (t,a) ∧ Quiet a z := by
  cases dom <;> simp only [bindersFrom,List.forIn_cons,List.forIn_nil,bind_assoc] at run
  all_goals
    obtain ⟨t,a,domain,last⟩ := bindRun run
    refine ⟨t,a,domain,quiet ?_ ?_ last⟩
    · have _eff := Pass.step d
      checker_effect
    intro names k
    have _slots := Slots.step d
    checker_slots

/-- Unlike the top-level binder pass, the suffix starts with the
types and forbidden tuple names accumulated by the prefix. -/
private theorem suffix (valid : Index.State (Index.extent b) b)
    (init : Index.Good (Index.extent b) acc)
    (run : (bindersFrom d seq acc bs).run b = .ok (out,z)) :
    Visits b (inputs bs) z := by
  induction bs generalizing acc b with
  | nil => cases run; exact .nil
  | cons x xs ih =>
    obtain ⟨pat,dom,loc⟩ := x
    obtain ⟨_,_,head,tail⟩ := bindersCons run
    obtain ⟨ready,good⟩ := nextIndex valid init head
    obtain ⟨_,_,domain,post⟩ := single head
    refine .cons ?_ (.skip post (ih ready good tail))
    cases dom with
    | type => exact .type domain
    | in_ => exact BinderVisit.valueDomain valid Index.Good.none domain

/-- The checked binder list is bracketed by entry to its scope
and the remaining body visits. The checker and walk may disagree
about the order of the filter and result. -/
structure Path (d : Nat) (seq : Bool) (bs : List Binder) (b z : St) (root : Expr)
    (start : St) (xs : List Node) : Prop where
  enter : Check.enter.run b = .ok ((),start)
  valid : Index.State (Index.extent start) start
  checked : ∃ out last, (Check.bindersAt (d+1) bs seq).run start = .ok (out,last) ∧
    Visits last xs z
  order : ∃ source : List Node, source.Perm (inputs bs ++ xs) ∧ ∀ m,
    walk (m+1) (.expr root) = (do add .expression root.sp; source.forM (walk m))

variable {start : St}

/-- Select by the actual checked prefix. Equal-looking later domains
cannot supply the state or action of the selected one. -/
theorem Path.atDomain
    (path : Path d seq (prior ++ .mk pat (.in_ e) loc :: rest) b z root start xs) :
    ∃ acc a t u, (bindersFrom d seq ([],[]) prior).run start = .ok (acc,a) ∧
      (Check.valueDomainAt d e none seq).run a = .ok (t,u) ∧
      PartSlice b z root a u (.expr e) := by
  obtain ⟨_,_,checked,tail⟩ := path.checked
  rw [bindersRun] at checked
  obtain ⟨acc,a,pre,more⟩ := BodyQuant.bindersAppend checked
  obtain ⟨_,_,head,last⟩ := bindersCons more
  obtain ⟨t,u,run,bind⟩ := single head
  obtain ⟨valid,good⟩ := nextIndex path.valid (by checker_index) pre
  obtain ⟨ready,next⟩ := nextIndex valid good head
  have before : Visits b (inputs prior) a :=
    .skip (quiet Pass.Safe.enter (fun {_ _} => Safe.enter) path.enter) (BinderVisit.binders (d := d+1) (seq := seq) path.valid
      (by rw [bindersRun]; exact pre))
  have after : Visits u (inputs rest ++ xs) z := .skip bind ((suffix ready next last).append tail)
  obtain ⟨source,perm,order⟩ := path.order
  have rearrange : source.Perm ((inputs prior ++ Node.binder (.mk pat (.in_ e) loc) ::
      (inputs rest ++ xs)) ++ []) := by
    simpa only [inputs,List.map_append,List.map_cons,List.append_nil,List.append_assoc,
      List.cons_append] using perm
  exact ⟨acc,a,t,u,pre,run,PartSlice.binder
    (before.segment.window after.segment valid .domain rearrange order)
    ⟨_,_,_,_,_,before,.domain,after,rearrange,order⟩⟩

/-- An induction already carrying the prefix and domain runs can keep
their endpoints unchanged. -/
theorem Path.along {t : Check.Ty}
    (path : Path d seq bs b z root start xs)
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (pre : (bindersFrom d seq ([],[]) prior).run start = .ok (acc,a))
    (hit : (Check.valueDomainAt d e none seq).run a = .ok (t,u)) :
    PartSlice b z root a u (.expr e) := by
  subst bs
  obtain ⟨_,_,_,_,first,run,part⟩ := path.atDomain
  rw [pre] at first
  cases first
  rw [hit] at run
  cases run
  exact part

/-- Both roles at the actual domain endpoints. The enclosing walk
has not yet committed the parent's final expression stamp. -/
theorem namesAt (part : PartSlice b z root a u (.expr e)) :
    NameSlice b z root a u e :=
  ⟨part.window.slice,fun hole => part.names ⟨hole.cost,hole.keep⟩⟩

end BinderPath
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
