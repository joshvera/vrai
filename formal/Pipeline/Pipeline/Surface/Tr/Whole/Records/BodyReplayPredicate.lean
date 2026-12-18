import Pipeline.Surface.Tr.Whole.Records.BodyReplayCall

/-! F0019, #440. Repeated enabled and steps_to calls. A successful
action probe has no value slot. Pair its intervals directly, using
the enclosing predicate's resolution owner for final dispatch. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory ActionPredicate
open BodyLimits (ScanCx Problem)
open BodyLimits.Failure (CallForm)
variable {c : ScanCx} {b u a z h m : St} {x root : Expr} {s : Span}
  {d i j n : Nat} {leaf : Child} {err : Problem}

/-- The two actions need not have the same inferred state type.
Each steps_to target is checked against its own probe result. -/
def ReplayedProbe (c : ScanCx) (x : Expr) : Prop :=
  ∃ d b u r a z call call',
    (Check.actionCallAt d x).run b = .ok (some call,u) ∧
    (Check.actionCallAt r x).run a = .ok (some call',z) ∧ ReplayRegion c b u a z x

theorem ReplayRegion.probe {r w w' v v'}
    (reg : ReplayRegion c b u a z root)
    (one : ValueRun d b root w u) (two : ValueRun r a root w' z)
    (body : (Check.exprBodyAt d root w).run b = .ok (v,h))
    (body' : (Check.exprBodyAt r root w').run a = .ok (v',m))
    (early : ActionPredicate.Probed b h root x) (late : ActionPredicate.Probed a m root x) : ReplayedProbe c x := by
  obtain ⟨_,_,_,first,left⟩ := early
  obtain ⟨_,_,_,second,right⟩ := late
  exact ⟨_,_,_,_,_,_,_,_,first,second,
    reg.slice (left.slice.finish one body) (right.slice.finish two body')⟩

private theorem pairInput (reg : ReplayRegion c b u a z root)
    (early : Conditions.Entered b u (.expr root) x)
    (late : Conditions.Entered a z (.expr root) x) : Replayed c x := by
  obtain ⟨_,_,_,_,_,left,one,good⟩ := early
  obtain ⟨_,_,_,_,_,right,two,dest⟩ := late
  exact reg.piece (Piece.full left.slice one good) (Piece.full right.slice two dest)

theorem ReplayedProbe.inputs {pos recv args} (twice : ReplayedProbe c x)
    (form : CallForm x pos recv args) :
    (∀ {e}, recv = some e → Replayed c e) ∧
    (∀ {id e}, Arg.mk id e ∈ args → Replayed c e) := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,reg⟩ := twice
  obtain ⟨base,actual⟩ := Probe.inputs one reg.priorValid form
  obtain ⟨base',actual'⟩ := Probe.inputs two reg.valid form
  exact ⟨fun eq => pairInput reg (base eq) (base' eq),
    fun hit => pairInput reg (actual hit) (actual' hit)⟩

theorem Replayed.predicateFrom {parent : Expr → Prop} {kind} (twice : Replayed c (.mk kind s))
    (ok : parent (.mk kind s)) (form : Form kind)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f e, k < i ∧ ((OriginFrom parent e ∧ ReplayedProbe c e ∧ ChildPath k (.job c f (.action e)) j leaf) ∨
      (Replayed c e ∧ ChildPath k (.job c f (.value e)) j leaf)) := by
  cases form with
  | predicate name =>
    obtain ⟨_,_,_,_,_,_,_,_,one,two,_,_,reg⟩ := twice
    obtain ⟨_,_,_,early,body,_⟩ := checkedBody one
    obtain ⟨_,_,_,late,body',_⟩ := checkedBody two
    refine routeFrom name ok ?_ ?_ path gap
    · intro en
      obtain ⟨_,_,eq,left⟩ := first en reg.priorValid body
      obtain ⟨_,_,eq',right⟩ := first en reg.valid body'
      cases eq.symm.trans eq'
      exact ⟨_,_,eq,reg.probe early late body body' left right⟩
    intro st
    obtain ⟨_,_,_,_,eq,left,dest⟩ := both st reg.priorValid body
    obtain ⟨_,_,_,_,eq',right,dest'⟩ := both st reg.valid body'
    cases eq.symm.trans eq'
    exact ⟨_,_,_,_,eq,reg.probe early late body body' left right,
      reg.piece (dest.piece (.refl _) early body) (dest'.piece (.refl _) late body')⟩

theorem Replayed.predicate {kind} (twice : Replayed c (.mk kind s))
    (ok : RootRecording c (.mk kind s)) (form : Form kind)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f e, k < i ∧ ((Origin c e ∧ ReplayedProbe c e ∧ ChildPath k (.job c f (.action e)) j leaf) ∨
      (Replayed c e ∧ ChildPath k (.job c f (.value e)) j leaf)) :=
  twice.predicateFrom ok form path gap

/-- Only arguments, the receiver and the optional target are caller
values. An inlined action restarts at the selected declaration. -/
theorem Replayed.predicatePath {rs kind} (twice : Replayed c (.mk kind s))
    (selected : BodyLimits.roots c.st = .ok rs) (form : Form kind)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (gap : Frontier err j leaf) :
      (∃ k f e, k < i ∧ Replayed c e ∧ ChildPath k (.job c f (.value e)) j leaf) ∨
      ∃ k a f block, k < i ∧ Requirements.CallTarget c.st (.job a f (.block true block)) ∧
        ChildPath k (.job a f (.block true block)) j leaf := by
  obtain ⟨_,_,_,lt,step⟩ := twice.predicateFrom twice.resolution form path gap
  rcases step with ⟨origin,probe,tail⟩ | ⟨hit,tail⟩
  · have ⟨_,_,_,_,_,_,_,_,_,run,_⟩ := probe
    obtain ⟨_,_,_,rfl,rfl,edge,rest⟩ := dispatchOf run tail gap
    have smaller := Nat.lt_of_succ_lt lt
    rcases followInputs (P := Replayed c) (fun form => probe.inputs form) edge rest gap with
      ⟨miss,_⟩ | ⟨_,_,val,more⟩ | ⟨_,_,_,target,more⟩
    · exact (ResolutionOrigin.noFallback origin selected miss).elim
    · exact .inl ⟨_,_,_,smaller,val,more⟩
    exact .inr ⟨_,_,_,_,smaller,target,more⟩
  exact .inl ⟨_,_,_,lt,hit,tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
