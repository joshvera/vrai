import Pipeline.Surface.Tr.Whole.Records.BodyReplayIf

/-! F0019, #440. A repeated block may stop at an unpack only after
scanning the input. A conflict on that slot would have stopped it earlier. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open BodyLimits (ScanCx Problem typed)
open BodyLimits.Failure (visit expected rhs ordinary operands operandsRun)
variable {g : Graph} {m : String} {c : ScanCx} {err : Problem} {n i j d : Nat}
  {x : Expr} {s : Span} {w : Option Check.Ty} {leaf : Child}

/-- A missing recording can only follow a successful site check. -/
theorem cleanBeforeMissing (hc : Check.checkModel g m true = .ok c.st)
    (miss : err.kind = .missingRecord)
    (run : visit d c n (.value x) = .error err ∨ visit d c n (.value x) = .ok ()) :
    BodyLimits.site c x.sp = .ok () := by
  cases d with
  | zero =>
    rw [depthZero] at run
    rcases run with bad | ok
    · cases bad; contradiction
    contradiction
  | succ d =>
    rcases run with bad | ok
    · rcases valueFailure hc bad with ⟨_,_,tag,_⟩ | good
      · rw [miss] at tag; contradiction
      exact good.clean
    exact (BodyLimits.Failure.valueSite ok).1

theorem conflictBeforeMissing (hc : Check.checkModel g m true = .ok c.st)
    (miss : err.kind = .missingRecord) (conflict : SiteLimit c x.sp 64 .siteConflict)
    (run : visit d c n (.value x) = .error err ∨ visit d c n (.value x) = .ok ()) : False :=
  conflict.rejects (cleanBeforeMissing hc miss run)

private theorem conflictFirst (hc : Check.checkModel g m true = .ok c.st)
    (miss : err.kind = .missingRecord) (conflict : SiteLimit c x.sp 64 .siteConflict)
    (absent : typed c x.sp = none)
    (out : rhs d c n w x = .error err ∨ rhs d c n w x = .ok ()) : False := by
  cases w with
  | none => exact conflictBeforeMissing hc miss conflict out
  | some t =>
    simp only [rhs] at out
    split at out
    · simp only [BodyLimits.Failure.destinationRun,absent] at out
      have pass : expected d c (n-1) x = .error err ∨ expected d c (n-1) x = .ok () := by
        split at out <;> exact out
      generalize n-1 = k at pass
      cases k with
      | zero =>
        obtain ⟨_,eq⟩ := BodyLimits.Failure.expectedZero (c := c) (e := x) (d := d)
        rw [eq] at pass
        rcases pass with bad | ok
        · cases bad; contradiction
        contradiction
      | succ k =>
        simp only [BodyLimits.Failure.expectedSucc,BodyLimits.Failure.immediate,absent,
          Bool.false_eq_true,↓reduceIte] at pass
        exact conflictBeforeMissing hc miss conflict pass
    exact conflictBeforeMissing hc miss conflict out

theorem Replayed.noUnpackGap {pat ann pos loc req}
    (twice : Replayed c x) (known : BindingKnown pat)
    (hc : Check.checkModel g m true = .ok c.st) (miss : err.kind = .missingRecord)
    (plan : Requirements.StatementPlan c n false (.let_ pat ann x pos) req)
    (why : req.issue loc .missingRecord) (stop : Stops d c n false (.let_ pat ann x pos) err) :
    False := by
  cases plan with
  | rejected => exact nomatch why.2
  | let_ ready fit how =>
    cases how
    obtain ⟨_,absent,_⟩ := Requirements.unpackMissing known why
    rcases twice.atSite with clash | hit
    · have fail := stop.failed hc fun _ _ => operandsRun ready fit
      simp only [operands,Bool.false_eq_true,↓reduceIte,ordinary] at fail
      rcases failedBind fail with bad | ⟨_,pass,_⟩
      · exact conflictFirst hc miss clash absent (.inl bad)
      exact conflictFirst hc miss clash absent (.inr pass)
    obtain ⟨_,record⟩ := hit.recorded
    exact nomatch absent.symm.trans record

theorem ReplayedBlock.descend {block : Block} (both : ReplayedBlock c block)
    (hc : Check.checkModel g m true = .ok c.st)
    (path : ChildPath i (.job c n (.block false block)) j leaf) (gap : Frontier err j leaf) :
    ∃ k fuel y, k < i ∧ Replayed c y ∧ ChildPath k (.job c fuel (.value y)) j leaf := by
  obtain ⟨ss,t,pos⟩ := block
  obtain ⟨tail,lets⟩ := both
  cases path with
  | here =>
    cases gap with
    | statement miss _ plan why _ stop =>
      obtain ⟨_,_,_,_,rfl,known,input⟩ := lets _ (List.mem_append_right _ List.mem_cons_self)
      exact False.elim (input.noUnpackGap known hc miss plan why stop)
  | down edge rest =>
    cases edge with
    | tail => exact ⟨_,_,_,Nat.lt_succ_self _,tail,rest⟩
    | statement plan need _ =>
      obtain ⟨_,_,_,_,rfl,_,input⟩ := lets _ (List.mem_append_right _ List.mem_cons_self)
      cases plan with
      | rejected => exact False.elim need
      | let_ _ _ how =>
        cases how
        obtain ⟨_,more⟩ := Conditions.assignmentPath need rest gap
        exact ⟨_,_,_,Nat.lt_succ_self _,input,more⟩

theorem Replayed.branchPath {kind} (twice : Replayed c (.mk kind s))
    (form : Conditions.Form kind) (hc : Check.checkModel g m true = .ok c.st)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf) (gap : Frontier err j leaf) :
    ∃ k fuel y, k < i ∧ Replayed c y ∧ ChildPath k (.job c fuel (.value y)) j leaf := by
  have endpoint : ∃ k, k < i ∧ Conditions.Endpoint (Replayed c) (ReplayedBlock c) c j leaf k := by
    apply form.follow _ _ path gap
    · rintro t rfl; exact twice.block
    · rintro a t y rfl; exact twice.conditional
  obtain ⟨_,lt,hit⟩ := endpoint
  cases hit with
  | value input rest => exact ⟨_,_,_,lt,input,rest⟩
  | block body rest =>
    obtain ⟨_,_,_,less,input,more⟩ := body.descend hc rest gap
    exact ⟨_,_,_,Nat.lt_trans less lt,input,more⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
