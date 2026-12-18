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

open Families.Matching (Constructor)

theorem scannedCtors {c : Cx} {t : Check.Ty} {cs : List Constructor}
    (known : c.ctorInfo t = .ok cs) :
    (BodyLimits.ctors c t).map (fun a => (a.name,a.fields)) = cs := by
  cases t <;> simp only [Cx.ctorInfo,BodyLimits.ctors] at known ⊢ <;> try contradiction
  case option => cases known; rfl
  case def_ =>
    split at known <;> try contradiction
    rename_i h
    cases known
    rw [h]

/-- All earlier selected bodies are retained in order before the
current constructor. A retry never drops this prefix from the plan. -/
private theorem prefixPlan {pre rest : List (Constructor × Nat)} {a : Constructor}
    {i j : Nat} {retry : ArmPlan} {cs : List Check.Ctor}
    (split : (cs.map (fun x => (x.name,x.fields))).zipIdx j = pre ++ (a,i) :: rest)
    (earlier : ∀ pair ∈ pre, ∃ v, ctorProbe sc k xs pair = .ok v) :
    ∃ bodies : List SExpr, ∃ tail,
      ArmPlan.flat sc k xs retry cs = bodies.foldr (ArmPlan.arm k)
        (ArmPlan.flat sc k xs retry (⟨a.1,a.2⟩ :: tail)) := by
  induction pre generalizing cs j with
  | nil =>
    cases cs with
    | nil => contradiction
    | cons x cs =>
      simp only [List.map_cons,List.zipIdx_cons,List.nil_append,List.cons.injEq,Prod.mk.injEq] at split
      obtain ⟨⟨rfl,_⟩,_⟩ := split
      exact ⟨[],cs,rfl⟩
  | cons pair pre ih =>
    cases cs with
    | nil => contradiction
    | cons x cs =>
      simp only [List.map_cons,List.zipIdx_cons,List.cons_append,List.cons.injEq] at split
      obtain ⟨rfl,later⟩ := split
      obtain ⟨⟨binds,e⟩,hit⟩ := earlier _ (.head _)
      obtain ⟨bodies,tail,eq⟩ := ih later (fun y h => earlier y (List.mem_cons_of_mem _ h))
      have one : ArmPlan.probe sc k xs x = some (.selected,e) := probeSelected.mpr ⟨binds,hit⟩
      refine ⟨e::bodies,tail,?_⟩
      rw [ArmPlan.flat,one,List.foldr_cons,eq]

variable {cs : List Constructor} {t : Check.Ty} {s : Span} {a : Constructor} {i : Nat}

/-- The shared scanner rejects a changed role before flat selection or ordered retry. -/
theorem scannedReplay {step : Bool} {n depth : Nat}
    (ok : (ArmPlan.plan sc s step t n xs).run depth sc step t = .ok ()) :
    BodyLimits.replaySite sc.toCx t xs = none := by
  cases hit : BodyLimits.replaySite sc.toCx t xs with
  | none => rfl
  | some z => exact False.elim ((ArmPlan.replayIssue hit).rejects ok)

/-- A successful plan checks every source alternative, including those
skipped by a flat probe. Each expansion consumes one replay level. -/
theorem ArmLeaf.replayed {step : Bool} {n depth : Nat} {arm : _root_.Surface.Arm}
    (leaf : ArmLeaf xs arm)
    (ok : (ArmPlan.plan sc s step t n xs).run depth sc step t = .ok ()) :
    ∃ j, j < checkDepth ∧ BodyLimits.replayPattern sc.toCx (j+1) t (headPattern arm) = none := by
  induction leaf with
  | @source arm mem =>
    obtain ⟨p,e,pos⟩ := arm
    have clear := scannedReplay ok
    unfold BodyLimits.replaySite at clear
    exact ⟨checkDepth-1,by decide,List.findSome?_eq_none_iff.mp clear _ mem⟩
  | @expand ps loc body pos p _ mem ih =>
    obtain ⟨j,lt,pass⟩ := ih
    rw [headPattern,BodyLimits.replayPattern] at pass
    have child : BodyLimits.replayPattern sc.toCx j t p = none :=
      List.findSome?_eq_none_iff.mp pass p mem
    cases j with
    | zero => rw [BodyLimits.replayPattern] at child; contradiction
    | succ j => exact ⟨j,by omega,child⟩

section
local instance : LawfulBEq Check.PatternRole where
  rfl := by
    intro role
    cases role with
    | binding => rfl
    | ctor t i => change ((t == t) && (i == i)) = true; simp
  eq_of_beq := by
    intro x y
    cases x <;> cases y <;> intro h <;> first | rfl | contradiction | skip
    rename_i t i u j
    change ((t == u) && (i == j)) = true at h
    obtain ⟨rfl,rfl⟩ := (by simpa using h : t = u ∧ i = j)
    rfl

/-- Replay identifies an actual recording. An ordinary recording is
usable only when the specialized key is absent. -/
theorem roleRecording {c : Cx} {role : Check.PatternRole}
    (pass : BodyLimits.roleAgrees c s t role = true) :
    c.st.patternRoles.get? (some c.key,c.unit,s.lo,s.hi) = some (t,role) ∨
    (c.st.patternRoles.get? (some c.key,c.unit,s.lo,s.hi) = none ∧
      c.st.patternRoles.get? (none,c.unit,s.lo,s.hi) = some (t,role)) := by
  unfold BodyLimits.roleAgrees at pass
  simpa using (eq_of_beq pass)

end

/-- Compare the final lookup to the recorded decision at the pattern
span. A binding is distinct from every constructor index. -/
theorem replayPathRole {c : Cx} {p : _root_.Surface.Path}
    (pass : BodyLimits.replayPattern c k t (.mk (.path p) s) = none) :
    BodyLimits.roleAgrees c s t (match c.lookupCtor t p with
      | some (i,_,_) => .ctor t i
      | none => .binding) = true := by
  cases k with
  | zero => rw [BodyLimits.replayPattern] at pass; contradiction
  | succ k =>
    rw [BodyLimits.replayPattern] at pass
    split <;> rename_i eq <;> rw [eq] at pass <;> simpa using pass

theorem ArmLeaf.pathRole {step : Bool} {n depth : Nat} {p : _root_.Surface.Path} {loc pos}
    (leaf : ArmLeaf xs (.mk (.mk (.path p) loc) body pos))
    (ok : (ArmPlan.plan sc s step t n xs).run depth sc step t = .ok ()) :
    BodyLimits.roleAgrees sc.toCx loc t (match sc.toCx.lookupCtor t p with
      | some (i,_,_) => .ctor t i
      | none => .binding) = true := by
  obtain ⟨_,_,pass⟩ := leaf.replayed ok
  exact replayPathRole pass

/-- A struct has no constructor role, but all supplied fields still
require replay. A named variant also checks its own constructor index. -/
theorem replayNamed {c : Cx} {path : _root_.Surface.Path} {ps rest}
    (ok : BodyLimits.replayPattern c (k+1) t (.mk (.named path ps rest) s) = none) :
    ∃ fs, (c.structFields t = .ok fs ∨
      ∃ msg i name, c.structFields t = .error msg ∧ c.lookupCtor t path = some (i,name,fs) ∧
        BodyLimits.roleAgrees c s t (.ctor t i) = true) ∧
      ∀ x v, (x,v) ∈ ps → ∃ f, fs.find? (·.name == x.text) = some f ∧
        BodyLimits.replayPattern c k f.ty (BodyStmt.Guard.shorthand x v) = none := by
  rw [BodyLimits.replayPattern] at ok
  dsimp only at ok
  split at ok
  case' h_1 fs hit => refine ⟨fs,.inl hit,?_⟩
  case' h_2 msg miss =>
    split at ok
    · contradiction
    split at ok
    case isFalse => contradiction
    rename_i i name fs found agree
    refine ⟨fs,.inr ⟨msg,i,name,miss,found,agree⟩,?_⟩
  all_goals
    intro x v mem
    have child := List.findSome?_eq_none_iff.mp ok (x,v) mem
    dsimp only at child
    split at child
    · contradiction
    exact ⟨_,by assumption,child⟩

/-- Positional replay pairs each supplied pattern with its field in
declaration order. It also verifies the enclosing constructor role. -/
theorem replayPositional {c : Cx} {path : _root_.Surface.Path} {ps}
    (ok : BodyLimits.replayPattern c (k+1) t (.mk (.positional path ps) s) = none) :
    ∃ i name fs, c.lookupCtor t path = some (i,name,fs) ∧
      BodyLimits.roleAgrees c s t (.ctor t i) = true ∧
      ∀ q f, (q,f) ∈ ps.zip fs → BodyLimits.replayPattern c k f.ty q = none := by
  rw [BodyLimits.replayPattern] at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · rename_i i name fs hit agree
    exact ⟨i,name,fs,hit,agree,fun q f mem => List.findSome?_eq_none_iff.mp ok (q,f) mem⟩
  contradiction

private theorem structNoPayload {c : Cx} {path : _root_.Surface.Path} {fs}
    (row : c.structFields t = .ok fs) : BodyLimits.constructorFields c t path = none := by
  cases t <;> simp only [Cx.structFields] at row <;> try contradiction
  split at row <;> try contradiction
  rename_i hit
  simp [BodyLimits.constructorFields,Cx.lookupCtor,Cx.ctorInfo,hit,throw]

/-- Use the same child list as the shared pattern scan. Replay depth
drops once, independent of the field index and the translation cost. -/
theorem replayField {c : Cx} {kind fee items bind u}
    (fields : BodyLayout.PatternFields c bind t kind fee items)
    (ok : BodyLimits.replayPattern c (k+1) t (.mk kind s) = none)
    (member : (p,u) ∈ items) : BodyLimits.replayPattern c k u p = none := by
  cases fields with
  | bare => cases member
  | tuple =>
    rw [BodyLimits.replayPattern] at ok
    exact List.findSome?_eq_none_iff.mp ok (p,u) member
  | positional found =>
    obtain ⟨i,name,fs,hit,_,children⟩ := replayPositional ok
    simp only [BodyLimits.constructorFields,hit,Option.map_some,Option.some.injEq] at found
    subst fs
    rw [List.zip_map_right] at member
    obtain ⟨⟨q,f⟩,mem,eq⟩ := List.mem_map.mp member
    cases eq
    exact children q f mem
  | named found =>
    obtain ⟨fs,source,children⟩ := replayNamed ok
    rcases source with row | ⟨_,_,_,_,hit,_⟩
    · rw [structNoPayload row] at found; contradiction
    simp only [BodyLimits.constructorFields,hit,Option.map_some,Option.some.injEq] at found
    subst fs
    obtain ⟨⟨x,v⟩,mem,eq⟩ := List.mem_filterMap.mp member
    obtain ⟨f,read,child⟩ := children x v mem
    simp only [read,Option.bind_eq_bind,Option.bind] at eq
    cases eq
    exact child

/-- Flat value probes run one unit below the retry budget. Step probes
use the full budget. Both retain each earlier selected expression. -/
theorem ProbeAt.planPrefix {step : Bool} {n : Nat}
    (visit : ProbeAt (ctorProbe sc k xs) cs.zipIdx (a,i))
    (known : sc.toCx.ctorInfo t = .ok cs) (flat : flatNames sc.toCx t xs = true)
    (clearRoles : BodyLimits.replaySite sc.toCx t xs = none)
    (budget : (if step then n else n-1) = k) :
    ∃ bodies : List SExpr, ∃ tail, ArmPlan.plan sc s step t n xs = bodies.foldr (ArmPlan.arm k)
      (ArmPlan.flat sc k xs (ArmPlan.ordered sc s t n xs) (⟨a.1,a.2⟩ :: tail)) := by
  obtain ⟨pre,rest,split,prior⟩ := visit
  rw [← scannedCtors known] at split
  have nonempty : (BodyLimits.ctors sc.toCx t).isEmpty = false := by
    cases h : BodyLimits.ctors sc.toCx t with
    | nil => rw [h] at split; simp at split
    | cons => rfl
  simp only [ArmPlan.plan,clearRoles,flat,nonempty,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte,budget]
  exact prefixPlan split prior

theorem ProbeAt.stepReaches {binds} (visit : ProbeAt (ctorProbe sc k xs) cs.zipIdx (a,i))
    (known : sc.toCx.ctorInfo t = .ok cs) (flat : flatNames sc.toCx t xs = true)
    (clearRoles : BodyLimits.replaySite sc.toCx t xs = none)
    (hit : ctorProbe sc k xs (a,i) = .ok (binds,body)) :
    ArmPlan.Reaches (ArmPlan.plan sc s true t k xs) k body := by
  obtain ⟨bodies,tail,eq⟩ := visit.planPrefix (step := true) (s := s) (n := k) known flat clearRoles rfl
  have chosen : ArmPlan.probe sc k xs ⟨a.1,a.2⟩ = some (.selected,body) :=
    probeSelected.mpr ⟨binds,hit⟩
  rw [eq,ArmPlan.flat,chosen]
  clear eq
  induction bodies with
  | nil => exact .here
  | cons _ _ ih => exact .arm ih

/-- The checked step witness identifies a named fuel limit in the
enclosing plan, even after earlier payload branches were selected. -/
theorem StepSpent.issue {d : Nat} {state : Check.Ty} {b : Check.St} {loc : Span}
    (spent : StepSpent sc.toCx k xs cs d t state b loc)
    (known : sc.toCx.ctorInfo t = .ok cs) (flat : flatNames sc.toCx t xs = true)
    (clearRoles : BodyLimits.replaySite sc.toCx t xs = none) :
    ArmPlan.Issue sc t (ArmPlan.plan sc s true t k xs) loc (.limit .bodyFuel) := by
  obtain ⟨a,i,p,e,pos,visit,hit,_,rfl⟩ := spent
  have stop : ArmPlan.probe sc k xs ⟨a.1,a.2⟩ = some (.exhausted p.sp,e) :=
    scannedExhaustion.mpr ⟨p,pos,hit,rfl⟩
  obtain ⟨bodies,tail,eq⟩ :=
    ProbeAt.planPrefix (sc := sc) (step := true) (s := s) (n := k) visit known flat clearRoles rfl
  rw [eq,ArmPlan.flat,stop]
  clear eq
  induction bodies with
  | nil => exact .spent
  | cons _ _ ih => exact .arm ih

open TypedTLA

variable {Φ : FnTyEnv} {Γ : TyEnv} {F : TyEnv → Type} {alg : Alg Φ F}
  {out : Out Φ F} {pts : List Ty} {msg : String} {c : Cx}

/-- Earlier action translations keep their target context. Only their
constructor tests are needed to recover the scanner's prefix. -/
private theorem FirstRefusal.orderedWith
    (failed : FirstRefusal Γ c alg out k xs pts cs msg) (fields : c.patternField = sc.toCx.patternField)
    (paid : msg ≠ exhausted)
    (known : sc.toCx.ctorInfo t = .ok cs) (flat : flatNames sc.toCx t xs = true)
    (clearRoles : BodyLimits.replaySite sc.toCx t xs = none) :
    ∃ bodies : List SExpr, ArmPlan.plan sc s true t k xs =
      bodies.foldr (ArmPlan.arm k) (ArmPlan.ordered sc s t k xs) := by
  obtain ⟨pre,name,fs,i,rest,split,prior,refused⟩ := failed
  have path : ProbeAt (ctorProbe sc k xs) cs.zipIdx ((name,fs),i) := by
    refine ⟨pre,rest,split,?_⟩
    rintro ⟨ctor,j⟩ mem
    obtain ⟨binds,e,_,hit,_⟩ := prior ctor j mem
    rw [fields] at hit
    exact ⟨(binds,e),hit⟩
  obtain ⟨bodies,tail,eq⟩ :=
    path.planPrefix (sc := sc) (step := true) (s := s) (n := k) known flat clearRoles rfl
  refine ⟨bodies,?_⟩
  rw [eq,ArmPlan.flat]
  rw [fields] at refused
  rcases (probeRetry (sc := sc) (ctor := ⟨name,fs⟩)).mpr ⟨msg,refused,paid⟩ with h | ⟨e,h⟩
  all_goals rw [h]

/-- A completed refusal resumes the full ordered plan with the
original budget after the earlier flat bodies. -/
theorem FirstRefusal.ordered {Φ : FnTyEnv} {Γ : TyEnv} {F : TyEnv → Type} {alg : Alg Φ F}
    {out : Out Φ F} {pts : List Ty} {msg : String}
    (failed : FirstRefusal Γ sc.toCx alg out k xs pts cs msg) (paid : msg ≠ exhausted)
    (known : sc.toCx.ctorInfo t = .ok cs) (flat : flatNames sc.toCx t xs = true)
    (clearRoles : BodyLimits.replaySite sc.toCx t xs = none) :
    ∃ bodies : List SExpr, ArmPlan.plan sc s true t k xs =
      bodies.foldr (ArmPlan.arm k) (ArmPlan.ordered sc s t k xs) :=
  failed.orderedWith rfl paid known flat clearRoles

theorem orderedSuffix {depth n : Nat} {step : Bool} {bodies : List SExpr}
    (ok : (bodies.foldr (ArmPlan.arm k) (ArmPlan.ordered sc s t n xs)).run
      depth sc step t = .ok ()) :
    (ArmPlan.ordered sc s t n xs).run depth sc step t = .ok () := by
  induction bodies with
  | nil => exact ok
  | cons e es ih =>
    rw [List.foldr_cons,ArmPlan.run] at ok
    exact ih (BodyLimits.splitRun ok).choose_spec.2

theorem FirstRefusal.scan {depth : Nat}
    (failed : FirstRefusal Γ c alg out k xs pts cs msg) (same : sc.toCx = ValueScan.scanCx c)
    (paid : msg ≠ exhausted) (known : sc.toCx.ctorInfo t = .ok cs)
    (flat : flatNames sc.toCx t xs = true)
    (ok : (ArmPlan.plan sc s true t k xs).run depth sc true t = .ok ()) :
    (ArmPlan.ordered sc s t k xs).run depth sc true t = .ok () := by
  obtain ⟨_,eq⟩ := failed.orderedWith (sc := sc) (s := s) (by rw [same]; rfl) paid known flat (scannedReplay ok)
  rw [eq] at ok
  exact orderedSuffix ok

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
