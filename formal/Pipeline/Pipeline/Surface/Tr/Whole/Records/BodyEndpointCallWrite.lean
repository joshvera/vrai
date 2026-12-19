import Pipeline.Surface.Tr.Whole.Records.BodyEndpointReceiverWrite

/-! F0019, #440. Named calls can force an alias. Generic calls can
instantiate types and register methods. Both can check arguments
without running an expression check on the callee path. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory BodyHistory.Slots Operand
open _root_.Surface.Check (St V)
open BodyHistory.Index (extent)
local notation "walk" => BodyLimits.Occurrence.visit

variable {b z : St} {u d : Nat} {s t sp : Span} {p : _root_.Surface.Path}
  {w : Option Check.Ty} {v : V} {args : List Arg}

/-- The head can spend type occurrences before argument checking.
Transport the frame only for a slot outside that particular head. -/
theorem Written.callArgument {x : Expr} {k m : St} (hit : Written u t k m)
    (before : Pass.Progress true b k)
    (keep : ∀ {focus : Focus}, Good focus x → State focus b → State focus k)
    (ok : Valid k) (ord : Order k (Arguments.values args) m)
    (after : Arguments.Frame m z) :
    ∃ y ∈ Arguments.values args, ChildWrite u t b z (.mk (.call x args) s) y := by
  obtain ⟨ls,y,rs,_,_,_,_,_,eq,pre,run,dest,first,post⟩ := hit.ordered ord
  obtain ⟨_,visit⟩ := ValueRun.full run
  refine ⟨y,by rw [eq]; simp,_,_,_,_,?_,dest,visit,first⟩
  refine Conditions.Window.slice (Arguments.window (head := fun n => walk n (.expr x))
    ?_ (fun _ => growsVisit) eq (pre.indices ok) (before.trans pre.progress)
    (post.progress.trans after.progress) ?_ ?_)
  · intro n
    rw [BodyLimits.Occurrence.visit]
    dsimp only
    rw [← Arguments.walks]
    rfl
  · exact fun clean left state => pre.safe left (keep clean.expr state)
  exact fun right state => after.safe (post.safe right state)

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
  exact .inr (write.callArgument before.progress (fun _ h => before.safe h) ok ord after)

variable {ts : List TypeExpr} {mem : Ident}

/-- Qualification does not write a type. An instantiation write can
come from the type arguments even when the instance is cached. -/
theorem Written.instantiated (hit : Written u t b z) (valid : Valid b)
    (inst : Arguments.Instantiated d p ts sp b z) : Source u t b d := by
  obtain ⟨_,h,_,lookup,run⟩ := inst
  have same : h.tyAt = b.tyAt := Safe.qualify (r := b) _ rfl lookup
  have write : Written u t h z := ⟨by rw [same]; exact hit.1,hit.2⟩
  have ready := ((Index.Safe.qualify p) (Index.Extent.refl _) valid lookup).2.1
  exact write.generic ready ((Environment.refl b).advance ((Pass.Safe.qualify p).progress lookup)) run

theorem Written.genericSchedule (hit : Written u t b z) (valid : Valid b)
    (steps : Arguments.GenericSchedule d p ts sp args b z) :
    Source u t b d ∨ RegistrationWrite u t d b ∨
      ∃ y ∈ Arguments.values args, ChildWrite u t b z
        (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s) y := by
  obtain ⟨a,inst,schedule⟩ := steps
  rcases hit.cut a with early | late
  · exact .inl (early.instantiated valid inst)
  obtain ⟨pre,ready,keep⟩ := inst.frame valid
  rcases late.arguments ready pre schedule with reg | ⟨_,_,before,ok,ord,write,after⟩
  · exact .inr (.inl reg)
  exact .inr (.inr (write.callArgument (pre.trans before.progress)
    (fun clean state => before.safe (keep clean.ofExpr.2 state)) ok ord after))

theorem Written.genericInputs (hit : Written u t b z) (valid : Valid b)
    (body : (Check.exprBodyAt (d+2) (.mk (.call (.mk (.genericPath p ts (some mem)) sp)
      args) s) w).run b = .ok (v,z)) :
    Source u t b d ∨ RegistrationWrite u t d b ∨
      ∃ y ∈ Arguments.values args, ChildWrite u t b z
        (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s) y := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  exact hit.genericSchedule valid (Arguments.genericSchedule body valid)

/-- A negative probe can be the first writer in instantiation or
registration, but cannot be the first writer inside a value argument. -/
theorem Written.genericProbe {call} (hit : Written u t b z) (valid : Valid b)
    (run : (Check.actionCallAt (d+1) (.mk (.call (.mk (.genericPath p ts (some mem)) sp)
      args) s)).run b = .ok (call,z)) :
    Source u t b d ∨ RegistrationWrite u t d b ∨
      (call.isSome = true ∧ ∃ y ∈ Arguments.values args, ChildWrite u t b z
        (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s) y) := by
  rcases ActionPredicate.specializedSchedule run valid with ⟨_,same⟩ | schedule
  · exact (hit.changed same).elim
  rcases hit.genericSchedule (s := s) (mem := mem) valid schedule with source | reg | child
  · exact .inl source
  · exact .inr (.inl reg)
  cases call with
  | none => obtain ⟨_,bad,_⟩ := child; cases bad
  | some _ => exact .inr (.inr ⟨rfl,child⟩)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
