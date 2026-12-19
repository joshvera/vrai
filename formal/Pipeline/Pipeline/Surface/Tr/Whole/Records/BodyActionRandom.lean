import Pipeline.Surface.Tr.Whole.Records.BodyActionMatch

/-! F0019, #440. A random outcome checks a value block under one
additional binding. Reuse the domain and block visit schedule to
separate the two recordings across that scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots Arguments
open BodyLimits (ScanCx)
open Conditions (Part)

variable {c : ScanCx} {d : Nat} {r : Check.Ty} {b z : St} {x : Expr}
  {s : Span} {name : Ident} {body : _root_.Surface.Block}

namespace BinderVisit

theorem random (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) r)
    (run : (Check.stepAt (d+1) (.mk (.random name x body) s) r).run b = .ok ((),z)) :
    Schedule b z (.mk (.random name x body) s) [.expr x,.block body] := by
  refine ⟨?_,[.expr x,.block body],[],by simp,?_⟩
  · rw [Check.stepAt.eq_def] at run
    dsimp only [Expr.k] at run
    obtain ⟨elem,a,domain,rest⟩ := bindRun run
    obtain ⟨le,mid,good⟩ := (Index.step d).valueDomainAt _ _ _ Index.Good.none
      (Index.Extent.refl _) valid domain
    have input := valueDomain (p := .mk .wild s) (s := s) valid Index.Good.none domain
    obtain ⟨_,_,_,read,_,want⟩ := input.extract .domain
    refine .cons (.part (x := .expr x) read valid want) ?_
    apply inScope mid rest
    intro u v grow start inner
    obtain ⟨_,_,bound,after⟩ := bindRun inner
    obtain ⟨_,_,check,last⟩ := bindRun after
    cases last
    obtain ⟨more,entry,_⟩ := Index.Safe.bind _ _ _ (Index.Bound.more grow good)
      (Index.Extent.refl _) start bound
    have ty := Index.Bound.more more (Index.Bound.more grow (Index.Bound.more le dest))
    exact .skip ⟨NamedDispatch.quiet (Pass.Safe.bind _ _ _) (fun {_ _} => Safe.bind _ _ _) bound,
      Index.Extent.trail more,by cases bound; rfl⟩
      (.cons (.part (x := .block body) check entry (Index.Good.some ty)) .nil)
  intro m
  rw [BodyLimits.Occurrence.visit]
  simp [Expr.sp]

end BinderVisit

theorem ActionSlot.random (ok : ActionSlot c (.mk (.random name x body) s)) :
    ValueRecording c x ∧ Conditions.BlockRecording c body := by
  obtain ⟨_,_,_,_,run,_,dest,reg⟩ := ok
  have order := BinderVisit.random reg.valid dest run
  obtain ⟨_,_,_,_,_,input,read,want,_⟩ := order.select List.mem_cons_self .expr
  obtain ⟨_,_,_,_,_,out,check,ret,_⟩ := order.select (List.mem_cons_of_mem _ List.mem_cons_self) .block
  exact ⟨(input.operand reg).checked read want,_,_,_,_,_,out.region
    ⟨reg.registry,reg.ready,reg.valid,reg.home,reg.tables,
      fun site => reg.keep ⟨site.later,site.cost,site.protect⟩ (by simp)⟩,check,ret⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
