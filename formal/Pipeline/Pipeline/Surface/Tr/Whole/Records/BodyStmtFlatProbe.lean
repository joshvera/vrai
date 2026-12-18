import Pipeline.Surface.Tr.Whole.Records.BodyArmPlan

/-! F0019, #440. The flat scanner must distinguish a miss, a selected
arm, an ordered retry and exhaustion just as the translator does. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface
open BodyLimits (FlatProbe probePattern)

variable {name : String} {fields : List PatternField} {n : Nat}
  {p : Pattern} {s : Span} {arms : List Arm}

namespace Probe

private inductive Fits {α : Type} : Bool → E α → Prop where
  | yes {x} : Fits true (.ok x)
  | no {msg} (finished : msg ≠ exhausted) : Fits false (.error msg)

private theorem fieldsFit {α β : Type} {accept : α → Bool} {bind : α → E β}
    (each : ∀ x, Fits (accept x) (bind x)) (xs : List α) :
    Fits (xs.all accept) (xs.mapM bind) := by
  induction xs with
  | nil => exact .yes
  | cons x xs ih =>
    rw [List.all_cons,List.mapM_cons]
    have h := each x
    generalize accept x = yes, bind x = v at h ⊢
    generalize xs.all accept = ok, xs.mapM bind = res at ih ⊢
    cases h with
    | no done => exact .no done
    | yes =>
      cases ih with
      | no done => exact .no done
      | yes => exact .yes

private def child (test : Path → Bool) : Pattern → Bool
  | .mk .wild _ => true
  | .mk (.path ⟨[x],_⟩) _ => !test ⟨[x],x.span⟩
  | _ => false

private def bindField (i : Nat) (test : Path → Bool) (x : Ident) :
    E (Option (Nat × String)) := do
  if test ⟨[x],x.span⟩ then throw "translator: nested constructor pattern"
  pure (some (i,x.text))

private theorem field (i : Nat) (test : Path → Bool) (x : Ident) :
    Fits (!test ⟨[x],x.span⟩) (bindField i test x) := by
  unfold bindField
  cases test ⟨[x],x.span⟩
  · exact .yes
  · exact .no (by decide)

private def positional : ((Pattern × PatternField) × Nat) → E (Option (Nat × String))
  | ((.mk .wild _, _), _) => pure none
  | ((.mk (.path ⟨[v], _⟩) _, (_, test)), i) => bindField i test v
  | _ => throw "translator: not yet a nested pattern"

private theorem positionalFit (row : (Pattern × PatternField) × Nat) :
    Fits (child row.1.2.2 row.1.1) (positional row) := by
  obtain ⟨⟨⟨kind,pos⟩,key,test⟩,i⟩ := row
  cases kind <;> try exact .no (by decide)
  case wild => exact .yes
  case path p =>
    obtain ⟨_|⟨x,_|xs⟩,sp⟩ := p
    · exact .no (by decide)
    · exact field i test x
    · exact .no (by decide)

private theorem lookup (key : String) (i : Nat) :
    ((fields.zipIdx i).find? (·.1.1 == key)).map (·.1.2) = fields.lookup key := by
  induction fields generalizing i with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨label,test⟩ := f
    simp only [List.zipIdx_cons,List.find?_cons,List.lookup_cons]
    by_cases eq : label = key
    · simp [eq]
    simp only [beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr (Ne.symm eq),ih]

private def named (name : String) (fields : List PatternField) :
    Ident × Option Pattern → E (Option (Nat × String)) := fun (f, pat) => do
  let some ((_, test), i) := fields.zipIdx.find? (·.1.1 == f.text)
    | throw s!"translator: pattern {name}: no field {f.text}"
  match pat with
  | none => bindField i test f
  | some (.mk .wild _) => pure none
  | some (.mk (.path ⟨[v], _⟩) _) => bindField i test v
  | some _ => throw "translator: not yet a nested pattern"

private theorem finished (start suffix : String)
    (distinct : exhausted.toList.take start.toList.length ≠ start.toList) :
    start ++ suffix ≠ exhausted := by
  intro same
  apply distinct
  rw [← same,String.toList_append,List.take_left]

private theorem namedFit (row : Ident × Option Pattern) :
    Fits ((fields.lookup row.1.text).any fun test =>
      child test (row.2.getD (.mk (.path ⟨[row.1],row.1.span⟩) row.1.span)))
      (named name fields row) := by
  obtain ⟨x,q⟩ := row
  rw [← lookup _ 0]
  unfold named
  dsimp only
  cases fields.zipIdx.find? (·.1.1 == x.text) with
  | none => exact .no (by
      simp only [String.append_assoc]
      exact finished "translator: pattern " _ (by decide))
  | some found =>
    obtain ⟨⟨_,test⟩,i⟩ := found
    cases q with
    | none => exact field i test x
    | some q =>
      obtain ⟨kind,pos⟩ := q
      cases kind <;> try exact .no (by decide)
      case wild => exact .yes
      case path p =>
        obtain ⟨_|⟨v,_|xs⟩,sp⟩ := p
        · exact .no (by decide)
        · exact field i test v
        · exact .no (by decide)

/-- The error for an ordered retry is finished. Exhaustion retains
its separate translation error, even inside a nested alternative. -/
inductive Agrees : Option FlatProbe → Option (E (List (Nat × String))) → Prop where
  | miss : Agrees none none
  | selected {bs} : Agrees (some .selected) (some (.ok bs))
  | retry {msg} (done : msg ≠ exhausted) : Agrees (some .retry) (some (.error msg))
  | spent {pos} : Agrees (some (.exhausted pos)) (some (.error exhausted))

private theorem collect {ok : Bool} {bs : E (List (Option (Nat × String)))}
    (h : Fits ok bs) :
    Agrees (some (if ok then .selected else .retry))
      (some (do let xs ← bs; pure (xs.filterMap id))) := by
  cases h with
  | yes => exact .selected
  | no done => exact .retry done

private theorem zipAll (rows : List (Pattern × PatternField)) (i : Nat) :
    (rows.zipIdx i).all (fun row => child row.1.2.2 row.1.1) =
    rows.all (fun (q,f) => child f.2 q) := by
  induction rows generalizing i with
  | nil => rfl
  | cons a rows ih =>
    obtain ⟨q,f⟩ := a
    simp only [List.zipIdx_cons,List.all_cons,ih]

private theorem hit (path : Path) :
    path.segments.getLast?.any (·.text == name) =
    (path.segments.getLast?.map (·.text) == some name) := by
  cases path.segments.getLast? <;> rfl

private theorem positions (ps : List Pattern) (path : Path) :
    Agrees (probePattern name fields (n+1) (.mk (.positional path ps) s))
      (patBinds name fields (n+1) (.mk (.positional path ps) s)) := by
  rw [probePattern,patBinds]
  dsimp only
  simp only [hit]
  split
  · exact .miss
  by_cases len : ps.length = fields.length
  · have each := fieldsFit (accept := fun row : (Pattern × PatternField) × Nat =>
      child row.1.2.2 row.1.1) (bind := positional) positionalFit ((ps.zip fields).zipIdx)
    rw [zipAll] at each
    simp only [len,beq_self_eq_true,bne_self_eq_false,Bool.true_and,Bool.false_eq_true,↓reduceIte]
    exact collect each
  · simp only [beq_eq_false_iff_ne.mpr len,bne_iff_ne.mpr len,Bool.false_and,↓reduceIte]
    exact .retry (by
      simp only [String.append_assoc]
      exact finished "translator: pattern " _ (by decide))

private theorem names (fs : List (Ident × Option Pattern)) (path : Path) (rest : Bool) :
    Agrees (probePattern name fields (n+1) (.mk (.named path fs rest) s))
      (patBinds name fields (n+1) (.mk (.named path fs rest) s)) := by
  rw [probePattern,patBinds]
  dsimp only
  simp only [hit]
  split
  · exact .miss
  exact collect (fieldsFit (accept := fun row : Ident × Option Pattern =>
    (fields.lookup row.1.text).any fun test =>
      child test (row.2.getD (.mk (.path ⟨[row.1],row.1.span⟩) row.1.span)))
    (bind := named name fields) namedFit fs)

private theorem alternatives {ps : List Pattern}
    (each : ∀ p, Agrees (probePattern name fields n p) (patBinds name fields n p)) :
    Agrees (ps.findSome? (probePattern name fields n)) (ps.findSome? (patBinds name fields n)) := by
  induction ps with
  | nil => exact .miss
  | cons p rest ih =>
    rw [List.findSome?,List.findSome?]
    have h := each p
    generalize probePattern name fields n p = tag, patBinds name fields n p = out at h ⊢
    cases h with
    | miss => exact ih
    | selected => exact .selected
    | retry done => exact .retry done
    | spent => exact .spent

theorem pattern : Agrees (probePattern name fields n p) (patBinds name fields n p) := by
  induction n generalizing p with
  | zero => exact .spent
  | succ n ih =>
    obtain ⟨kind,sp⟩ := p
    cases kind <;> try exact .retry (by decide)
    case wild => exact .selected
    case positional => exact positions _ _
    case named => exact names _ _ _
    case or =>
      rw [probePattern,patBinds]
      exact alternatives (fun _ => ih)
    case path path =>
      rw [probePattern,patBinds]
      simp only [hit]
      split
      · exact .selected
      exact .miss

/-- The first non-miss fixes the body, including when it was found
inside alternatives. A missing arm, like a retry, permits fallback. -/
def Result (scan : Option (FlatProbe × Expr)) (run : E (List (Nat × String) × Expr)) : Prop :=
  match scan with
  | some (.selected,e) => ∃ bs, run = .ok (bs,e)
  | some (.exhausted _,_) => run = .error exhausted
  | none | some (.retry,_) => ∃ msg, msg ≠ exhausted ∧ run = .error msg

theorem arm {q : BodyLimits.ScanCx} {k : Check.Ctor} :
    Result (BodyLayout.ArmPlan.probe q n arms k)
      (ctorArm k.name (k.fields.map q.toCx.patternField) n arms) := by
  induction arms with
  | nil =>
    refine ⟨s!"translator: a match without an arm for {k.name}",?_,rfl⟩
    exact finished "translator: a match without an arm for " _ (by decide)
  | cons row rest ih =>
    obtain ⟨p,e,sp⟩ := row
    have h := pattern (p := p) (n := n) (name := k.name) (fields := k.fields.map q.toCx.patternField)
    simp only [BodyLayout.ArmPlan.probe,ctorArm,List.findSome?]
    generalize probePattern k.name (k.fields.map q.toCx.patternField) n p = tag,
      patBinds k.name (k.fields.map q.toCx.patternField) n p = out at h ⊢
    cases h with
    | miss => exact ih
    | selected => exact ⟨_,rfl⟩
    | retry done => exact ⟨_,done,rfl⟩
    | spent => rfl

/-- The output list tracks the input length and every selected
element comes from a successful call on an actual input row. -/
theorem mapped {α β : Type} {xs : List α} {ys : List β} {f : α → E β}
    (ok : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    simp only [Bind.bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i v head
    split at ok <;> try contradiction
    rename_i vs tail
    cases ok
    obtain ⟨len,origin⟩ := ih tail
    refine ⟨by simp [len],?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨x,List.mem_cons_self,head⟩
    obtain ⟨a,hit,read⟩ := origin y rest
    exact ⟨a,.tail _ hit,read⟩

private theorem indexOf {α : Type} {xs : List α} {f : α → E (Option (Nat × String))}
    {bs : List (Nat × String)} {b : Nat × String}
    (ok : (do let rows ← xs.mapM f; pure (rows.filterMap id)) = (Except.ok bs : E _))
    (mem : b ∈ bs) : ∃ x ∈ xs, f x = .ok (some b) := by
  simp only [Bind.bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i ys run
  cases ok
  obtain ⟨y,hit,eq⟩ := List.mem_filterMap.mp mem
  change y = some b at eq
  exact (mapped run).2 _ (eq ▸ hit)

private theorem boundField {i : Nat} {test : Path → Bool} {x : Ident} {b : Nat × String}
    (hit : bindField i test x = .ok (some b)) : b.1 = i := by
  unfold bindField at hit
  split at hit <;> cases hit
  rfl

private theorem indexPos {row : (Pattern × PatternField) × Nat} {b : Nat × String}
    (ok : positional row = .ok (some b)) : b.1 = row.2 := by
  unfold positional at ok
  split at ok <;> first | exact boundField ok | cases ok

private theorem indexNamed {row : Ident × Option Pattern} {b : Nat × String}
    (ok : named name fields row = .ok (some b)) : b.1 < fields.length := by
  obtain ⟨key,p⟩ := row
  unfold named at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i x test i hit
  have pos := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  split at ok <;> first | (rw [boundField ok]; exact lt) | cases ok

theorem bound {bs : List (Nat × String)} {b : Nat × String}
    (ok : patBinds name fields n p = some (.ok bs)) (mem : b ∈ bs) :
    b.1 < fields.length := by
  induction n generalizing p with
  | zero => rw [patBinds] at ok; cases ok
  | succ n ih =>
    obtain ⟨kind,sp⟩ := p
    cases kind <;> rw [patBinds] at ok <;> try solve | cases ok
    case wild => cases ok; contradiction
    case path =>
      dsimp only at ok
      split at ok <;> cases ok
      contradiction
    case or =>
      obtain ⟨_,_,_,_,picked,_⟩ := List.findSome?_eq_some_iff.mp ok
      exact ih picked
    case positional path ps =>
      dsimp only at ok
      split at ok <;> try contradiction
      split at ok <;> try solve | cases ok
      obtain ⟨row,h,read⟩ := indexOf (xs := (ps.zip fields).zipIdx) (f := positional)
        (Option.some.inj ok) mem
      rw [indexPos read]
      have pos := List.mem_zipIdx_iff_getElem?.mp h
      have lt := (List.getElem?_eq_some_iff.mp pos).choose
      rw [List.length_zip] at lt
      omega
    case named path fs rest =>
      dsimp only at ok
      split at ok <;> try contradiction
      obtain ⟨row,_,read⟩ := indexOf (xs := fs) (f := named name fields)
        (Option.some.inj ok) mem
      exact indexNamed read

end Probe
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
