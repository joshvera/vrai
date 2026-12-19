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

private theorem afterDomain {α} [Index.Bound α] {f : M α} {out}
    (valid : Index.State (Index.extent a) a) (run : f.run a = .ok (out,z))
    (safe : Index.Safe (Index.extent a) f) : Index.TypeTrail a z :=
  Index.Extent.trail (safe (Index.Extent.refl _) valid run).1

/-- Recording the pattern and extending the scope do not write either
of the two protected expression slots. This includes tuple patterns. -/
private theorem single {dom : Domain}
    (valid : Index.State (Index.extent b) b) (init : Index.Good (Index.extent b) acc)
    (run : (bindersFrom d seq acc [.mk pat dom loc]).run b = .ok (out,z)) :
    ∃ t a, (match dom with
      | .in_ e => Check.valueDomainAt d e none seq
      | .type ty => Check.domainWantAt d (.type ty) none).run b = .ok (t,a) ∧ BinderVisit.Passage a z := by
  cases dom <;> simp only [bindersFrom,List.forIn_cons,List.forIn_nil,bind_assoc] at run
  all_goals
    obtain ⟨t,a,domain,last⟩ := bindRun run
    have _ih := Index.step d
    obtain ⟨le,ready,ty⟩ := by
      first
      | exact _ih.valueDomainAt _ _ _ Index.Good.none (Index.Extent.refl _) valid domain
      | exact _ih.domainWantAt _ _ Index.Good.none (Index.Extent.refl _) valid domain
    have good : Index.Good (Index.extent a) acc := Index.Bound.more le init
    refine ⟨t,a,domain,⟨quiet ?_ ?_ last,?_,?_⟩⟩
    · have _eff := Pass.step d
      checker_effect
    · intro names k
      have _slots := Slots.step d
      checker_slots
    · obtain ⟨_,_,note,more⟩ := bindRun last
      obtain ⟨grow,mid,_⟩ := Index.Safe.notePat _ _ ty (Index.Extent.refl _) ready note
      obtain ⟨step,_,bind,done⟩ := bindRun more
      have elem : Index.Good _ t := Index.Bound.more grow ty
      have prev : Index.Good _ acc := Index.Bound.more grow good
      cases step <;> cases done
      all_goals exact (Index.Extent.trail grow).trans (afterDomain mid bind (by checker_index))
    exact (show BodyExpr.Lexical.Keeps (fun s => s.tyAt = a.tyAt) _ from
      by early_type_effect) rfl last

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
    obtain ⟨_,_,domain,post⟩ := single valid init head
    refine .cons ?_ (.skip post (ih ready good tail))
    cases dom with
    | type => exact BinderVisit.domainWant valid Index.Good.none domain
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
  obtain ⟨valid,good⟩ := nextIndex path.valid (by checker_index) pre
  obtain ⟨t,u,run,bind⟩ := single valid good head
  obtain ⟨ready,next⟩ := nextIndex valid good head
  have before : Visits b (inputs prior) a :=
    .skip (.enter path.enter) (BinderVisit.binders (d := d+1) (seq := seq) path.valid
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

private theorem scopePath {f : BodyQuant.History → M V}
    (valid : Index.State (Index.extent b) b)
    (enter : Check.enter.run b = .ok ((),start))
    (run : (Check.scope (Check.bindersAt (d+1) bs seq >>= f)).run b = .ok (v,z))
    (order : ∃ source : List Node, source.Perm (inputs bs ++ xs) ∧ ∀ m,
      walk (m+1) (.expr root) = (do add .expression root.sp; source.forM (walk m)))
    (tail : ∀ res a u, Index.extent b ≤ Index.extent a → Index.State (Index.extent a) a →
      (f res).run a = .ok (v,u) → Visits a xs u) :
    Path d seq bs b z root start xs := by
  obtain ⟨_,_,first,hit,leave⟩ := scopeRun run
  rw [enter] at first
  cases first
  obtain ⟨le,ok,_⟩ := Index.Safe.enter (Index.Extent.refl _) valid enter
  obtain ⟨res,a,binders,rest⟩ := bindRun hit
  obtain ⟨later,good,_⟩ := (Index.step (d+1)).bindersAt _ _ (Index.Extent.refl _) ok binders
  exact ⟨enter,ok,⟨res,a,binders,(tail res a _ (Index.Extent.trans le later) good rest).finish
    (.leave leave)⟩,order⟩

def sequence : Quant → Bool
  | .sum => true
  | _ => false

/-- All quantified blocks, including choose and sum, share the same
binder entry. Only a successful return can supply the final visits. -/
theorem quantified (valid : Index.State (Index.extent b) b)
    (enter : Check.enter.run b = .ok ((),start))
    (run : (Check.exprBodyAt (d+2) (.mk (.quant q bs body) s) w).run b = .ok (v,z)) :
    Path d (sequence q) bs b z (.mk (.quant q bs body) s) start [.block body] := by
  cases q <;> rw [Check.exprBodyAt.eq_def] at run <;> dsimp only [Expr.k] at run
  all_goals
    apply scopePath valid enter run
    · refine ⟨inputs bs ++ [.block body],.refl _,?_⟩
      intro m
      rw [BodyLimits.Occurrence.visit]
      simp [Expr.sp,inputs,List.forM_append,List.forM_map]
    intro res a u _ good rest
    clear run
    cases res
    try dsimp only at rest
    obtain ⟨_,_,item,last⟩ := bindRun rest
    try split at last
    all_goals first
      | (cases last; exact .cons (.part (d := d+1) (x := .block body) item good (by checker_index)) .nil)
      | (obtain ⟨_,_,_,bad⟩ := bindRun last; obtain ⟨_,_,bad,_⟩ := bindRun bad; contradiction)

/-- The filter runs before the value even though the source starts
with the value. Preserve both visits after the selected domain. -/
theorem collection (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) w) (enter : Check.enter.run b = .ok ((),start))
    (run : (Check.exprBodyAt (d+2) (.mk (collect seq e bs g) s) w).run b = .ok (v,z)) :
    Path d seq bs b z (.mk (collect seq e bs g) s) start (result g e) := by
  cases seq <;> rw [Check.exprBodyAt.eq_def] at run <;>
    dsimp only [collect,Expr.k,Bool.false_eq_true,↓reduceIte] at run
  all_goals
    apply scopePath valid enter run
    · refine ⟨.expr e :: (inputs bs ++ g.toList.map Node.expr),?_,?_⟩
      · simp only [result,← List.append_assoc]
        exact List.perm_append_comm (l₁ := [Node.expr e])
      intro m
      cases g <;> simp only [collect,Bool.false_eq_true,↓reduceIte] <;>
        rw [BodyLimits.Occurrence.visit] <;> simp [Expr.sp,inputs,List.forM_append,List.forM_map]
    intro res a u le good rest
    clear run
    cases g <;> dsimp only at rest
    case some f =>
      obtain ⟨_,_,test,rest⟩ := bindRun rest
      have bool : Index.Good (Index.extent a) (some Check.Ty.bool) := by checker_index
      obtain ⟨more,next,_⟩ := (Index.step (d+1)).exprAt _ _ bool (Index.Extent.refl _) good test
      obtain ⟨_,_,item,last⟩ := bindRun rest
      cases last
      refine .cons (.part (d := d+1) (x := .expr f) test good bool) (.cons (.part (d := d+1) (x := .expr e) item next ?_) .nil)
      split <;> checker_index
    obtain ⟨_,_,item,last⟩ := bindRun rest
    cases last
    refine .cons (.part (d := d+1) (x := .expr e) item good ?_) .nil
    split <;> checker_index

/-- Sum allows both sequence and set domains. Locate the expression
write before the scanner has ruled out a sequence. -/
theorem Path.atValue {i : Nat}
    (path : Path (i+1) seq bs b z root start xs)
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (pre : (bindersFrom (i+1) seq ([],[]) prior).run start = .ok (acc,a))
    (checked : (Check.exprAt i e none).run a = .ok (v,u)) :
    NameSlice b z root a u e := by
  subst bs
  obtain ⟨_,_,_,_,first,domain,part⟩ := path.atDomain
  rw [pre] at first
  cases first
  rw [Check.valueDomainAt.eq_def] at domain
  obtain ⟨_,_,hit,last⟩ := bindRun domain
  have same : (if seq then none else (none : Option Check.Ty).map Check.Ty.set) = none := by
    cases seq <;> rfl
  rw [same,checked] at hit
  cases hit
  split at last
  · cases last; exact namesAt part
  · split at last
    · cases last; exact namesAt part
    · obtain ⟨_,_,_,bad⟩ := bindRun last; contradiction
  · obtain ⟨_,_,_,bad⟩ := bindRun last; contradiction

end BinderPath
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
