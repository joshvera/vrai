import Pipeline.Surface.Tr.Whole.Records.BodyEndpointReceiverWrite

/-! F0019, #440. A named call can visit a constructor alias or an actual
argument. It does not run an expression check on the callee path. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory BodyHistory.Slots Operand
open _root_.Surface.Check (St V)
open BodyHistory.Index (extent)
local notation "walk" => BodyLimits.Occurrence.visit

variable {b z : St} {u d : Nat} {s t sp : Span} {p : _root_.Surface.Path}
  {w : Option Check.Ty} {v : V} {args : List Arg}

/-- The two action predicates take a different checker path. For every
other named call the only setup write is a terminal alias body. -/
theorem Written.namedInputs (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w)
    (enabled : Check.pathText p ≠ "enabled") (steps : Check.pathText p ≠ "steps_to")
    (body : (Check.exprBodyAt (d+2) (.mk (.call (.mk (.path p) sp) args) s) w).run b = .ok (v,z)) :
    (∃ k, k + 2 ≤ d ∧ AliasWrite u t k b) ∨
      ∃ y ∈ Arguments.values args, ChildWrite u t b z (.mk (.call (.mk (.path p) sp) args) s) y := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  have schedule := Arguments.namedSchedule (d := d) (args := args) (sp := sp) (s := s)
    enabled steps good (Index.Extent.refl _) valid body
  rcases hit.arguments valid (.refl _) schedule with alias | ⟨_,_,before,ok,ord,write,after⟩
  · exact .inl alias
  obtain ⟨ls,y,rs,_,_,_,_,_,eq,pre,run,dest,first,post⟩ := write.ordered ord
  obtain ⟨_,visit⟩ := ValueRun.full run
  refine .inr ⟨y,by rw [eq]; simp,_,_,_,_,?_,dest,visit,first⟩
  refine Conditions.Window.slice (Arguments.window
    (head := fun m => walk m (.expr (.mk (.path p) sp))) ?_ (fun _ => growsVisit)
    eq (pre.indices ok) (before.progress.trans pre.progress)
    (post.progress.trans after.progress) ?_ ?_)
  · intro m
    rw [BodyLimits.Occurrence.visit]
    dsimp only
    rw [← Arguments.walks]
    rfl
  · exact fun _ left state => pre.safe left (before.safe state)
  exact fun right state => after.safe (post.safe right state)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
