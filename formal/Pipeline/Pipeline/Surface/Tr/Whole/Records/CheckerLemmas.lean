import Pipeline.Surface.Tr.Whole.Records.CheckerSetup

/-! F0019, #440. Checker invariants for a successful recording run. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St)

variable {g : Graph} {m : String} {st : St} {w : History g m st}
  {rs : BodyLimits.RequestRoots st}

/-- Match declareCallables to fnItems in each unit of the ordinary pass.
This compares the actual direct jobs with the table *before* their bodies
run. Specializations created during setup must still be in pending. -/
private theorem setupEffects (p : Phases w) :
    Stable w.source p.declared ∧
    (BodyLimits.Declaration.Distinct st → Account p.declared p.direct) := by
  exact Pass.setup p

/-- Both defineCallable and defineMono can instantiate more methods.
Use the completed job at this position. The queue pop is outside the job.
Show freshness at registration after checking the signature types. -/
private theorem visitEffects (w : History g m st) (v : Visit) (mem : v ∈ w.visits) :
    Stable v.before v.after ∧
    (BodyLimits.Declaration.Distinct st → Growth v.before v.after) := by
  obtain ⟨p⟩ := phases w
  have effect := Pass.completed w v mem
  exact ⟨effect.input,fun d =>
    effect.growth (((Pass.logs p).2.2 v mem).sublist.nodup (Pass.unique d).order)⟩

/-- A model or spec can refer to a generic callable for the first time.
The job added by ensureMono is still pending at this boundary. -/
private theorem loweringEffects (p : Phases w) :
    Stable p.defined p.lowered ∧
    (BodyLimits.Declaration.Distinct st → Growth p.defined p.lowered) := by
  have effect := Pass.model p
  exact ⟨effect.input,fun d =>
    effect.growth ((Pass.logs p).2.1.unique (Pass.unique d)).order⟩

private theorem completedAccount (w : History g m st)
    (selected : BodyLimits.roots st = .ok rs) :
    w.final.pending = [] ∧ Account w.final w.visits := by
  obtain ⟨p⟩ := phases w
  have keys := BodyLimits.roots_distinctDeclarations selected
  exact p.finishAccount ((setupEffects p).2 keys)
    (fun v mem => (visitEffects w v mem).2 keys) ((loweringEffects p).2 keys)

/-- Every selected-run function or action has a committed position.
Temporal formulas have no such signature. -/
theorem callableCoverage (w : History g m st) (selected : BodyLimits.roots st = .ok rs)
    {k a} (found : signature (st.callables.get? k) = some a) :
    ∃ i p, At w i p ∧ p.key = k := by
  obtain ⟨empty,all⟩ := completedAccount w selected
  exact coverageOfAccount empty all found

/-- At every position the item, unit and full signature agree with the
final lookups. The receiver counts toward the arity, including when
the list of named parameters is empty. -/
theorem declarationPreservation (selected : BodyLimits.roots st = .ok rs)
    {i p} (visit : At w i p) :
    Declaration st p.key p.item p.start.cur p.sig :=
  declarationOfAccount (completedAccount w selected).2 visit

/-- The input triple survives the successful recording run independently
of root selection. Apply recordingStartOfStable to recover the exact
recording start, including its default fields. -/
theorem resolvedInputStability (w : History g m st) :
    BodyLimits.Cache.source w.final = BodyLimits.Cache.source w.source := by
  obtain ⟨p⟩ := phases w
  exact p.stable (setupEffects p).1 (fun v mem => (visitEffects w v mem).1)
    (loweringEffects p).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
