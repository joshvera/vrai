import Pipeline.Surface.Tr.Whole.Records.BodyLayoutDiagnosis

/-! F0019, #440. Locate a pattern failure at the source subpattern.
A missing constructor is kept separate from any named limit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem pattern constructorFields budget)

def supplied (ps : List (Ident × Option Pattern)) (fs : List Check.Field) :
    List (Pattern × Check.Ty) :=
  ps.filterMap fun (x,v) => do
    let f ← fs.find? (·.name == x.text)
    return (v.getD (.mk (.path ⟨[x], x.span⟩) x.span), f.ty)

inductive PatternFields (a : Cx) :
    Bool → Check.Ty → PatternKind → Nat → List (Pattern × Check.Ty) → Prop where
  | bare (found : (a.lookupCtor ty path).isSome = true) :
      PatternFields a false ty (.path path) 2 []
  | tuple : PatternFields a b (.tuple ts) (.tuple ps) 1 (ps.zip ts)
  | positional (found : constructorFields a ty path = some fs) :
      PatternFields a b ty (.positional path ps) 2 (ps.zip (fs.map (·.ty)))
  | named (found : constructorFields a ty path = some fs) :
      PatternFields a false ty (.named path ps rest) 2 (supplied ps fs)

variable {a : Cx} {b : Bool} {n cost : Nat} {t : Check.Ty} {k : PatternKind}
  {s z : Span} {xs : List (Pattern × Check.Ty)} {x : Pattern} {p : Problem}

def fieldRun (a : Cx) (b : Bool) (n : Nat) (s : Span) (cost : Nat)
    (xs : List (Pattern × Check.Ty)) : BodyLimits.Result := do
  for ((child,ty),i) in xs.zipIdx do pattern a b (n-cost-i) ty child
  budget a s (n+1-cost-xs.length) "pattern fields"

theorem PatternFields.run (fs : PatternFields a b t k cost xs) :
    pattern a b (n+1) t (.mk k s) = fieldRun a b n s cost xs := by
  cases fs with
  | bare found => simp only [pattern,found,Bool.not_false,Bool.true_and,↓reduceIte]; rfl
  | tuple => rw [pattern]; rfl
  | positional found => rw [pattern]; simp only [found]; rfl
  | named found => rw [pattern]; simp only [found,Bool.false_eq_true,↓reduceIte]; rfl

inductive PatternIssue (a : Cx) (b : Bool) :
    Nat → Check.Ty → Pattern → Span → BodyLimits.Kind → Prop where
  | spent {pat : Pattern} : PatternIssue a b 0 ty pat pat.sp (.limit .bodyFuel)
  | bits : PatternIssue a b (j+1) ty (.mk (.bitVec raw) sp) sp (.limit .bitPattern)
  | alternative : PatternIssue a b (j+1) ty (.mk (.or ps) sp) sp (.limit .nestedAlternative)
  | binding (binds : b = true) :
      PatternIssue a b (j+1) ty (.mk (.named path ps rest) sp) sp (.limit .structPattern)
  | positional (miss : constructorFields a ty path = none) :
      PatternIssue a b (j+1) ty (.mk (.positional path ps) sp) sp .missingRecord
  | named (test : b = false) (miss : constructorFields a ty path = none) :
      PatternIssue a b (j+1) ty (.mk (.named path ps rest) sp) sp
        (if (a.structFields ty).isOk then .limit .structPattern else .missingRecord)
  | fields {items : List (Pattern × Check.Ty)} (fs : PatternFields a b ty kind fee items)
      (short : j+1 ≤ fee + items.length) :
      PatternIssue a b (j+1) ty (.mk kind sp) sp (.limit .bodyFuel)
  | child (fs : PatternFields a b ty kind fee items) (atIndex : ((pat,u),i) ∈ items.zipIdx)
      (why : PatternIssue a b (j-fee-i) u pat loc reason) :
      PatternIssue a b (j+1) ty (.mk kind sp) loc reason

private def fieldCheck (a : Cx) (b : Bool) (n cost : Nat) :
    (Pattern × Check.Ty) × Nat → BodyLimits.Result
  | ((child,ty),i) => pattern a b (n-cost-i) ty child

theorem PatternIssue.rejects {kind} (why : PatternIssue a b n t x z kind) :
    pattern a b n t x ≠ .ok () := by
  intro ok
  induction why with
  | spent | bits | alternative => rw [pattern] at ok; contradiction
  | binding binds => subst b; rw [pattern] at ok; contradiction
  | positional miss =>
    rw [pattern] at ok
    simp only [miss] at ok
    contradiction
  | named test miss =>
    subst b
    rw [pattern] at ok
    simp only [miss,Bool.false_eq_true,↓reduceIte] at ok
    contradiction
  | fields fs short =>
    rw [fs.run] at ok
    unfold fieldRun at ok
    obtain ⟨_,_,paid⟩ := BodyLimits.splitRun ok
    rw [Nat.sub_sub,Nat.sub_eq_zero_of_le short] at paid
    contradiction
  | child fs hit _ ih =>
    rw [fs.run] at ok
    unfold fieldRun at ok
    obtain ⟨_,pass,_⟩ := BodyLimits.splitRun ok
    exact ih (BodyLimits.eachScan (f := fieldCheck a b _ _) pass _ hit)

private theorem fieldsFailure (fs : PatternFields a b t k cost xs)
    (bad : pattern a b (n+1) t (.mk k s) = .error p)
    (ih : ∀ {j u pat}, j < n+1 → pattern a b j u pat = .error p →
      ∃ loc, Located a loc p ∧ PatternIssue a b j u pat loc p.kind) :
    ∃ loc, Located a loc p ∧ PatternIssue a b (n+1) t (.mk k s) loc p.kind := by
  rw [fs.run] at bad
  unfold fieldRun at bad
  rcases failedBind bad with loop | ⟨_,_,short⟩
  · obtain ⟨⟨⟨child,u⟩,i⟩,hit,fail⟩ := failedEach (f := fieldCheck a b n cost) loop
    change pattern a b (n-cost-i) u child = .error p at fail
    obtain ⟨loc,whereAt,why⟩ := ih (by omega) fail
    exact ⟨loc,whereAt,.child fs hit why⟩
  unfold budget at short
  split at short
  · rename_i zero
    have eq := eq_of_beq zero
    cases short
    exact ⟨_,⟨rfl,rfl,rfl⟩,.fields fs (by omega)⟩
  contradiction

theorem patternFailure (bad : pattern a b n t x = .error p) :
    ∃ loc, Located a loc p ∧ PatternIssue a b n t x loc p.kind := by
  induction n using Nat.strongRecOn generalizing t x with
  | ind n ih =>
    cases n with
    | zero => rw [pattern] at bad; cases bad; exact ⟨_,⟨rfl,rfl,rfl⟩,.spent⟩
    | succ j =>
      have descend : ∀ {k fee items s}, PatternFields a b t k fee items →
          pattern a b (j+1) t (.mk k s) = .error p →
          ∃ loc, Located a loc p ∧ PatternIssue a b (j+1) t (.mk k s) loc p.kind :=
        fun fs fail => fieldsFailure fs fail (fun lt => ih _ lt)
      obtain ⟨kind,sp⟩ := x
      cases kind with
      | wild | int | bool => rw [pattern] at bad; contradiction
      | bitVec => rw [pattern] at bad; cases bad; exact ⟨_,⟨rfl,rfl,rfl⟩,.bits⟩
      | or => rw [pattern] at bad; cases bad; exact ⟨_,⟨rfl,rfl,rfl⟩,.alternative⟩
      | path path =>
        cases b with
        | true => rw [pattern] at bad; contradiction
        | false =>
          cases found : (a.lookupCtor t path).isSome with
          | true => exact descend (.bare found) bad
          | false =>
            rw [pattern] at bad
            simp only [found,Bool.and_false,Bool.false_eq_true,↓reduceIte] at bad
            contradiction
      | tuple ps =>
        cases t <;> first | exact descend .tuple bad | (rw [pattern] at bad <;> first | contradiction | simp)
      | positional path ps =>
        cases found : constructorFields a t path with
        | some => exact descend (.positional found) bad
        | none =>
          rw [pattern] at bad
          simp only [found] at bad
          cases bad
          exact ⟨_,⟨rfl,rfl,rfl⟩,.positional found⟩
      | named path ps rest =>
        cases b with
        | true => rw [pattern] at bad; cases bad; exact ⟨_,⟨rfl,rfl,rfl⟩,.binding rfl⟩
        | false =>
          cases found : constructorFields a t path with
          | some => exact descend (.named found) bad
          | none =>
            rw [pattern] at bad
            simp only [found,Bool.false_eq_true,↓reduceIte] at bad
            cases bad
            exact ⟨_,⟨rfl,rfl,rfl⟩,.named rfl found⟩

theorem PatternIssue.kinds {kind} (why : PatternIssue a b n t x z kind) :
    kind = .missingRecord ∨ ∃ tag, kind = .limit tag := by
  induction why with
  | child _ _ _ ih => exact ih
  | positional => exact .inl rfl
  | named => split <;> first | exact .inl rfl | exact .inr ⟨_,rfl⟩
  | _ => exact .inr ⟨_,rfl⟩

section Keys
/-- A path through this pattern cannot end at a missing constructor,
at any budget. This says nothing about named pattern limits. -/
def PatternKnown (a : Cx) (q : Pattern) (t : Check.Ty) : Prop :=
  ∀ {n loc kind}, PatternIssue a false n t q loc kind → kind ≠ .missingRecord

def FieldsKnown (a : Cx) (xs : List (Pattern × Check.Ty)) : Prop :=
  ∀ child ∈ xs, PatternKnown a child.1 child.2

variable {a : Cx} {q : Pattern} {t : Check.Ty} {xs : List (Pattern × Check.Ty)}
  {s : Span} {path : _root_.Surface.Path} {fs : List Check.Field}

theorem FieldsKnown.cons (head : PatternKnown a q t) (tail : FieldsKnown a xs) :
    FieldsKnown a ((q,t)::xs) := by
  intro child mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact head
  exact tail _ later

theorem FieldsKnown.child (children : FieldsKnown a xs) {i : Nat}
    (hit : ((q,t),i) ∈ xs.zipIdx) : PatternKnown a q t := by
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hit
  rw [List.getElem_zipIdx] at eq
  exact children (q,t) (by rw [← (Prod.mk.inj eq).1]; exact List.getElem_mem _)

theorem PatternKnown.simple {k : PatternKind}
    (basic : (match k with | .tuple .. | .positional .. | .named .. => false | _ => true) = true) :
    PatternKnown a (.mk k s) t := by
  intro n loc reason why eq
  cases why <;> try contradiction
  case child _ fields _ => cases fields <;> contradiction

theorem PatternKnown.tuple {ps : List Pattern}
    (children : ∀ ts, t = .tuple ts → FieldsKnown a (ps.zip ts)) :
    PatternKnown a (.mk (.tuple ps) s) t := by
  intro n loc reason why eq
  cases why <;> try contradiction
  case child hit fields bad =>
    cases fields
    exact (children _ rfl).child hit bad eq

theorem PatternKnown.positional {ps : List Pattern}
    (read : BodyLimits.constructorFields a t path = some fs)
    (children : FieldsKnown a (ps.zip (fs.map (·.ty)))) :
    PatternKnown a (.mk (.positional path ps) s) t := by
  intro n loc reason why eq
  cases why <;> try contradiction
  case positional miss => rw [read] at miss; contradiction
  case child hit fields bad =>
    cases fields with
    | positional same =>
      cases Option.some.inj (read.symm.trans same)
      exact children.child hit bad eq

theorem PatternKnown.named {ps rest}
    (read : BodyLimits.constructorFields a t path = some fs)
    (children : FieldsKnown a (supplied ps fs)) :
    PatternKnown a (.mk (.named path ps rest) s) t := by
  intro n loc reason why eq
  cases why <;> try contradiction
  case named _ miss => rw [read] at miss; contradiction
  case child hit fields bad =>
    cases fields with
    | named same =>
      cases Option.some.inj (read.symm.trans same)
      exact children.child hit bad eq

theorem PatternKnown.struct {ps rest}
    (read : BodyLimits.constructorFields a t path = none) (row : (a.structFields t).isOk = true) :
    PatternKnown a (.mk (.named path ps rest) s) t := by
  intro n loc reason why eq
  cases why <;> try contradiction
  case named => rw [ite_eq_left row] at eq; contradiction
  case child _ fields _ =>
    cases fields with
    | named same => rw [read] at same; contradiction

end Keys

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
