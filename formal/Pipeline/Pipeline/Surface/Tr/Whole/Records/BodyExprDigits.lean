import Pipeline.Surface.Tr.Expr

/-! F0019, #440. From the scanner's bitDigits guard to the translator's
decimal parse. The suffix does not contribute to the magnitude. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

/-- A rejected search chunk may contain more than one character.
Every position in the chunk fails to match an underscore. -/
private theorem rejectedChars {s : Slice} {p q : s.Pos} (h : p ≤ q)
    (noHit : ∀ r, p ≤ r → r < q → ¬ MatchesAt "_" r) :
    (s.slice p q h).copy.toList.filter (· != '_') = (s.slice p q h).copy.toList := by
  by_cases lt : p < q
  · have ne := Slice.Pos.ne_endPos_of_lt lt
    have clean : p.get ne ≠ '_' := by
      intro eq
      apply noHit p (Std.le_refl _) lt
      apply ForwardStringSearcher.matchesAt_iff_splits.mpr
      have split := p.splits_next_right ne
      rw [eq] at split
      exact ⟨_,_,split⟩
    have next : p.next ne ≤ q := by simpa
    have rest := rejectedChars next (fun r hr => noHit r (Std.le_trans (by simp) hr))
    rw [Slice.copy_slice_eq_append_of_lt lt]
    simp [clean,rest]
  · have eq := Std.le_antisymm h (Std.not_lt.mp lt)
    subst q
    simp
termination_by p

/-- Fold the actual search steps of replace, keeping each rejected
chunk and dropping exactly one underscore at each match. -/
private theorem cleanSteps {s : Slice} {p : s.Pos} {steps : List (SearchStep s)}
    (ok : IsValidSearchFrom "_" p steps) (acc : String) :
    (steps.foldl (fun
      | out, .matched .. => out ++ ToSlice.toSlice ""
      | out, .rejected a b => out ++ s.slice! a b) acc).toList =
        acc.toList ++ (s.sliceFrom p).copy.toList.filter (· != '_') := by
  have split {a b : s.Pos} (h : a ≤ b) :
      (s.sliceFrom a).copy = (s.slice a b h).copy ++ (s.sliceFrom b).copy := by
    simp only [← String.toByteArray_inj, String.toByteArray_append,
      a.splits.toByteArray_eq_right,b.splits.toByteArray_eq_right,Slice.toByteArray_copy_slice]
    rw [← ByteArray.extract_eq_extract_append_extract _ h] <;> simp
  induction ok generalizing acc with
  | endPos => simp
  | matched hit _ ih =>
    obtain ⟨le,chunk⟩ := ForwardStringSearcher.isLongestMatchAt_iff.mp hit
    rw [List.foldl_cons,ih,split le,chunk]
    simp [String.appendSlice_eq,show "_".toList = ['_'] by rfl]
    rfl
  | mismatched lt noHit _ ih =>
    have le := Std.le_of_lt lt
    rw [List.foldl_cons,ih,split le]
    simp [String.appendSlice_eq,← Slice.slice_eq_slice! (h := le),rejectedChars le noHit]

private theorem eraseSeparators (s : Slice) :
    (s.replace "_" "").toList = s.copy.toList.filter (· != '_') := by
  haveI := ForwardStringSearcher.lawfulToForwardSearcherModel (pat := "_") (by decide)
  have valid : IsValidSearchFrom "_" s.startPos (ToForwardSearcher.toSearcher "_" s).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList (pat := "_") s
  rw [Slice.replace,← Std.Iter.foldl_toList]
  have clean := cleanSteps valid ""
  simp only [Slice.sliceFrom_startPos,String.toList_empty,List.nil_append] at clean
  rw [← clean]
  congr 2

/-- For digit-only input the loop in isNat always continues with
lastWasDigit set, independently of the preceding character. -/
private theorem digitRun (s : Slice) (h : s.copy.toList ≠ [])
    (all : ∀ c ∈ s.copy.toList, Char.isDigit c) : s.isNat = true := by
  have loop (xs : List Char) (nonempty : xs ≠ []) (valid : ∀ c ∈ xs, Char.isDigit c)
      (st : Option Bool × Bool) (step : Char → Option Bool × Bool → Id (ForInStep (Option Bool × Bool)))
      (ok : ∀ c state, Char.isDigit c = true → step c state = pure (.yield (none,true))) :
      ForIn.forIn xs st step = pure (none,true) := by
    induction xs generalizing st with
    | nil => contradiction
    | cons x xs ih =>
      rw [List.forIn_cons,ok x st (valid x (by simp))]
      cases xs with
      | nil => rfl
      | cons y ys =>
        exact ih (by simp) (fun c hc => valid c (by simp [hc])) (none,true)
  simp only [Slice.isNat,Slice.forIn_eq_forIn_toList]
  rw [loop _ h all]
  · rfl
  · intro c state digit
    have sep : c ≠ '_' := by intro eq; subst c; contradiction
    simp [sep,digit]

/-- This is the predicate tested before the scanner accepts a suffixed
literal. Only the initial run contributes digits. -/
def hasMagnitude (raw : String) : Bool :=
  let digits := if raw.startsWith "-" then raw.drop 1 else raw.toSlice
  (digits.takeWhile (fun x => x.isDigit || x == '_')).toString.toList.any Char.isDigit

private theorem parsePrefix (s : Slice)
    (ok : (s.takeWhile (fun x => x.isDigit || x == '_')).toString.toList.any Char.isDigit = true) :
    ∃ n, ((s.takeWhile (fun x => x.isDigit || x == '_')).replace "_" "").toNat? = some n := by
  let p := fun x : Char => x.isDigit || x == '_'
  let raw := s.takeWhile p
  let out := raw.replace "_" ""
  have all : ∀ c ∈ raw.copy.toList, p c = true := by
    rw [← CharPred.isLongestMatchAtChain_startPos_endPos_iff_toList,
      ← String.Slice.Pattern.Model.all_eq_true_iff]
    exact Slice.all_takeWhile
  have valid : out.toSlice.isNat = true := by
    apply digitRun
    · change raw.copy.toList.any Char.isDigit = true at ok
      obtain ⟨x,mem,digit⟩ := List.any_eq_true.mp ok
      have sep : x ≠ '_' := by intro e; subst x; contradiction
      rw [String.copy_toSlice,eraseSeparators]
      exact List.ne_nil_of_mem (a := x) (by simp [mem,sep])
    · rw [String.copy_toSlice,eraseSeparators]
      intro c mem
      obtain ⟨inside,sep⟩ := List.mem_filter.mp mem
      simpa [p,bne_iff_ne.mp sep] using all c inside
  change ∃ n, out.toNat? = some n
  rw [String.toNat?,Slice.toNat?,ite_eq_left valid]
  exact ⟨_,rfl⟩

theorem parsedMagnitude {raw : String} (ok : hasMagnitude raw = true) :
    ∃ n, bvLitValue raw = some n := by
  unfold hasMagnitude at ok
  unfold bvLitValue
  cases sign : raw.startsWith "-" <;>
    simp only [sign,Bool.false_eq_true,↓reduceIte] at ok ⊢ <;>
    obtain ⟨_,parsed⟩ := parsePrefix _ ok <;>
    rw [parsed] <;> exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
