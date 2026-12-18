import Pipeline.Surface.Tr.Whole.Records.BodyRecordProbeFuel

/-! F0019, #440. The scan and the translator select the same flat
branch. The scan needs only a Boolean for each payload slot, while
the translator also records projections and local names. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open BodyLimits (probePattern ScanCx)
open BodyLayout (ArmPlan)

variable {name : String} {fields : List PatternField} {k : Nat} {p : Pattern}
  {xs : Arms} {α β : Type}

private theorem mapPass {ys : List α} {f : α → E β} :
    (∃ bs, ys.mapM f = .ok bs) ↔ ∀ a ∈ ys, ∃ b, f a = .ok b := by
  induction ys with
  | nil => exact ⟨fun _ => by simp,fun _ => ⟨_,rfl⟩⟩
  | cons y ys ih =>
    rw [List.mapM_cons,List.forall_mem_cons,← ih]
    cases f y <;> cases ys.mapM f <;> simp [Bind.bind,Except.bind,pure,Except.pure]

private theorem filterPass {ys : List α} {f : α → E (Option (Nat × String))} :
    (∃ bs, (do let vs ← ys.mapM f; pure (vs.filterMap id) : E _) = .ok bs) ↔
      ∀ a ∈ ys, ∃ b, f a = .ok b := by
  rw [← mapPass]
  cases ys.mapM f <;> simp [Bind.bind,Except.bind,pure,Except.pure]

private theorem positionalPass {ys : List α} {test : α → Bool}
    {f : α × Nat → E (Option (Nat × String))}
    (same : ∀ a i, test a = true ↔ ∃ b, f (a,i) = .ok b) :
    ys.all test = true ↔
      ∃ bs, (do let vs ← ys.zipIdx.mapM f; pure (vs.filterMap id) : E _) = .ok bs := by
  rw [List.all_eq_true,filterPass]
  constructor
  · rintro every ⟨a,i⟩ mem
    exact (same a i).mp (every a (List.mem_iff_getElem?.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mp mem⟩))
  · intro every a mem
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
    exact (same a i).mpr (every _ (List.mk_mem_zipIdx_iff_getElem?.mpr found))

private theorem namedPass {ys : List α} {test : α → Bool}
    {f : α → E (Option (Nat × String))}
    (same : ∀ a, test a = true ↔ ∃ b, f a = .ok b) :
    ys.all test = true ↔
      ∃ bs, (do let vs ← ys.mapM f; pure (vs.filterMap id) : E _) = .ok bs := by
  simp only [List.all_eq_true,filterPass,same]

private theorem fieldLookup (key : String) (i : Nat) :
    ((fields.zipIdx i).find? (·.1.1 == key)).map (·.1.2) = fields.lookup key := by
  induction fields generalizing i with
  | nil => rfl
  | cons field fields ih =>
    obtain ⟨x,test⟩ := field
    simp only [List.zipIdx_cons,List.find?_cons,List.lookup_cons]
    by_cases h : x = key
    · subst x; simp
    rw [show (x == key) = false by simp [h],show (key == x) = false by simp [Ne.symm h]]
    exact ih _

private theorem selectedIf (ok : Bool) :
    (if ok then BodyLimits.FlatProbe.selected else .retry) = .selected ↔ ok = true := by
  cases ok <;> simp

private theorem bindPass (test : Path → Bool) (i : Nat) (x : Ident) :
    (!test ⟨[x],x.span⟩) = true ↔ ∃ b, (do
      if test ⟨[x],x.span⟩ then throw "translator: nested constructor pattern"
      pure (some (i,x.text)) : E _) = .ok b := by
  cases test ⟨[x],x.span⟩ <;> simp [Bind.bind,Except.bind,pure,Except.pure,throw]

private theorem nestedRefusal : false = true ↔
    ∃ b, (throw "translator: not yet a nested pattern" : E (Option (Nat × String))) = .ok b := by
  simp [throw]

set_option maxHeartbeats 1600000 in
theorem selectedPattern :
    probePattern name fields k p = some .selected ↔
      ∃ binds, patBinds name fields k p = some (.ok binds) := by
  induction k generalizing p with
  | zero => simp [probePattern,patBinds,fuelErr,throw]
  | succ k ih =>
    obtain ⟨kind,s⟩ := p
    cases kind <;> simp only [probePattern,patBinds,probeName]
    case or =>
      constructor
      · intro found
        obtain ⟨pre,q,rest,eq,hit,miss⟩ := List.findSome?_eq_some_iff.mp found
        obtain ⟨binds,selected⟩ := ih.mp hit
        exact ⟨binds,List.findSome?_eq_some_iff.mpr
          ⟨pre,q,rest,eq,selected,fun a h => probeMiss.mp (miss a h)⟩⟩
      · rintro ⟨binds,found⟩
        obtain ⟨pre,q,rest,eq,hit,miss⟩ := List.findSome?_eq_some_iff.mp found
        exact List.findSome?_eq_some_iff.mpr
          ⟨pre,q,rest,eq,ih.mpr ⟨binds,hit⟩,fun a h => probeMiss.mpr (miss a h)⟩
    case positional q ps =>
      split
      · simp
      by_cases len : ps.length = fields.length
      · simp only [len,beq_self_eq_true,Bool.true_and,bne_self_eq_false,Bool.false_eq_true,
          ↓reduceIte,Option.some.injEq,selectedIf]
        apply positionalPass
        rintro ⟨⟨kind,sp⟩,key,test⟩ i
        cases kind
        case path q =>
          obtain ⟨segs,s⟩ := q
          match segs with
          | [x] => exact bindPass test i x
          | [] | _::_::_ => exact nestedRefusal
        case wild => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
        all_goals exact nestedRefusal
      · simp [len,Bind.bind,Except.bind,throw]
    case named =>
      split
      · simp
      simp only [Option.some.injEq,selectedIf]
      apply namedPass
      rintro ⟨x,q⟩
      rw [← fieldLookup x.text 0]
      cases found : fields.zipIdx.find? (·.1.1 == x.text) with
      | none => simp [throw]
      | some pair =>
        obtain ⟨⟨label,test⟩,i⟩ := pair
        cases q with
        | none => exact bindPass test i x
        | some q =>
          obtain ⟨kind,sp⟩ := q
          cases kind
          case path q =>
            obtain ⟨segs,s⟩ := q
            match segs with
            | [v] => exact bindPass test i v
            | [] | _::_::_ => exact nestedRefusal
          case wild => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
          all_goals exact nestedRefusal
    case path => split <;> simp [pure,Except.pure]
    all_goals simp [pure,Except.pure,throw]

variable {sc : ScanCx} {ctor : Check.Ctor} {body : SExpr}

/-- The first matching arm supplies the same expression, even if two
different arms or alternatives share a body. -/
theorem probeSelected :
    ArmPlan.probe sc k xs ctor = some (.selected,body) ↔
      ∃ binds, ctorArm ctor.name (ctor.fields.map sc.toCx.patternField) k xs = .ok (binds,body) := by
  let fs := ctor.fields.map sc.toCx.patternField
  let f := fun (.mk p e _ : _root_.Surface.Arm) =>
    (patBinds ctor.name fs k p).map (·,e)
  unfold ArmPlan.probe ctorArm
  constructor
  · intro found
    obtain ⟨pre,⟨q,e,pos⟩,rest,eq,hit,miss⟩ := List.findSome?_eq_some_iff.mp found
    obtain ⟨result,run,same⟩ := Option.map_eq_some_iff.mp hit
    cases same
    obtain ⟨binds,ok⟩ := selectedPattern.mp run
    have target : xs.findSome? f = some (.ok binds,body) := by
      refine List.findSome?_eq_some_iff.mpr ⟨pre,_,rest,eq,?_,?_⟩
      · exact Option.map_eq_some_iff.mpr ⟨_,ok,rfl⟩
      rintro ⟨a,b,s⟩ mem
      exact Option.map_eq_none_iff.mpr (probeMiss.mp (Option.map_eq_none_iff.mp (miss _ mem)))
    refine ⟨binds,?_⟩
    erw [target]
    rfl
  · rintro ⟨binds,hit⟩
    split at hit <;> try contradiction
    rename_i result picked found
    obtain ⟨pre,⟨q,e,pos⟩,rest,eq,one,miss⟩ := selectedProbe found hit
    obtain ⟨res,run,same⟩ := Option.map_eq_some_iff.mp one
    cases same
    refine List.findSome?_eq_some_iff.mpr ⟨pre,_,rest,eq,?_,?_⟩
    · exact Option.map_eq_some_iff.mpr ⟨_,selectedPattern.mpr ⟨_,run⟩,rfl⟩
    rintro ⟨a,b,s⟩ mem
    exact Option.map_eq_none_iff.mpr (probeMiss.mpr (Option.map_eq_none_iff.mp (miss _ mem)))

/-- Missing arms and nonflat payloads retry the original queue.
Exhaustion cannot take that path. -/
theorem probeRetry :
    (ArmPlan.probe sc k xs ctor = none ∨
      ∃ e, ArmPlan.probe sc k xs ctor = some (.retry,e)) ↔
    ∃ msg, ctorArm ctor.name (ctor.fields.map sc.toCx.patternField) k xs = .error msg ∧
      msg ≠ exhausted := by
  constructor
  · intro retry
    cases hit : ctorArm ctor.name (ctor.fields.map sc.toCx.patternField) k xs with
    | ok pair =>
      obtain ⟨binds,e⟩ := pair
      have chosen := (probeSelected (sc := sc) (ctor := ctor)).mpr ⟨binds,hit⟩
      rcases retry with miss | ⟨_,miss⟩ <;> rw [miss] at chosen <;> cases chosen
    | error msg =>
      refine ⟨msg,rfl,?_⟩
      intro eq
      subst msg
      obtain ⟨loc,e,spent⟩ := (probeExhausted (sc := sc) (ctor := ctor)).mp hit
      rcases retry with miss | ⟨_,miss⟩ <;> rw [miss] at spent <;> cases spent
  · rintro ⟨msg,hit,paid⟩
    cases found : ArmPlan.probe sc k xs ctor with
    | none => exact .inl rfl
    | some pair =>
      obtain ⟨choice,e⟩ := pair
      cases choice with
      | retry => exact .inr ⟨e,rfl⟩
      | selected =>
        obtain ⟨binds,ok⟩ := probeSelected.mp found
        rw [hit] at ok
        contradiction
      | exhausted loc =>
        have spent := probeExhausted.mpr ⟨loc,e,found⟩
        rw [hit] at spent
        exact False.elim (paid (Except.error.inj spent))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
