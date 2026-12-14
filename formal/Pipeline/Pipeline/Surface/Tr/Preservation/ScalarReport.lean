import Pipeline.Surface.Tr.Preservation.ScalarPair

/-! # Experimental #249/#273, compare a scalar verdict report

The restricted format has two ordered JSON layouts, each with a final
newline. Only demo with an empty ignored list is supported. The three
counts on a safe line are syntax only. Neither the counts nor the origin
of any bytes are certified.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Report

/-- A nonempty unsigned decimal with no leading zero except zero itself. -/
def decimal (ds : List Char) : Bool :=
  ds.all Char.isDigit && !ds.isEmpty && (ds == ['0'] || ds.head? != some '0')

def safeLine (depth distinct generated : List Char) : List Char :=
  "{\"depth\":".toList ++ depth ++ ",\"distinct\":".toList ++ distinct ++
  ",\"generated\":".toList ++ generated ++
  ",\"ignored\":[],\"model\":\"demo\",\"verdict\":\"safe\"}\n".toList

def unsafeLine : List Char :=
  "{\"ignored\":[],\"model\":\"demo\",\"verdict\":\"unsafe\"}\n".toList

/-- Specify the whole line independently of the reader. -/
def Layout (xs : List Char) (safe : Bool) : Prop :=
  if safe then
    ∃ d n g, decimal d ∧ decimal n ∧ decimal g ∧ xs = safeLine d n g
  else xs = unsafeLine

/-- Extract candidate digit runs. Their positions alone are insufficient,
so the reader checks the reconstructed line against the entire input. -/
private def counts (xs : List Char) : List Char × List Char × List Char :=
  let d := xs.drop "{\"depth\":".toList.length
  let n := (d.dropWhile Char.isDigit).drop ",\"distinct\":".toList.length
  let g := (n.dropWhile Char.isDigit).drop ",\"generated\":".toList.length
  (d.takeWhile Char.isDigit,n.takeWhile Char.isDigit,g.takeWhile Char.isDigit)

private def parse (xs : List Char) : Option Bool := do
  if xs = unsafeLine then return false
  let (d,n,g) := counts xs
  guard (decimal d && decimal n && decimal g && xs == safeLine d n g)
  return true

def read (report : ByteArray) : Option Bool := do
  let s ← String.fromUTF8? report
  parse s.toList

private theorem scan (key ds tail : List Char) (ok : decimal ds) :
    let rest := (key ++ (ds ++ (',' :: tail))).drop key.length
    rest.takeWhile Char.isDigit = ds ∧ rest.dropWhile Char.isDigit = ',' :: tail := by
  simp only [decimal,Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.1.1
  simp only [List.drop_left,List.takeWhile_append_of_pos h,List.dropWhile_append_of_pos h]
  exact ⟨List.append_nil _,rfl⟩

private theorem counts_safe {d n g : List Char} (hd : decimal d) (hn : decimal n) (hg : decimal g) :
    counts (safeLine d n g) = (d,n,g) := by
  let tail := "\"ignored\":[],\"model\":\"demo\",\"verdict\":\"safe\"}\n".toList
  let last := "\"generated\":".toList ++ (g ++ (',' :: tail))
  let mid := "\"distinct\":".toList ++ (n ++ (',' :: last))
  simp only [safeLine,List.append_assoc]
  change counts ("{\"depth\":".toList ++ (d ++ (',' :: mid))) = _
  unfold counts
  have a := scan "{\"depth\":".toList d mid hd
  have b := scan ",\"distinct\":".toList n last hn
  have c := scan ",\"generated\":".toList g tail hg
  simp only [a.1,a.2]
  erw [b.1,b.2,c.1]

private theorem separate (d n g : List Char) : safeLine d n g ≠ unsafeLine := by
  intro eq
  simp only [safeLine,List.append_assoc] at eq
  have bad := congrArg (fun xs => xs[2]?) eq
  simp only [List.getElem?_append_left (show 2 < "{\"depth\":".toList.length by decide)] at bad
  exact (by decide +kernel : "{\"depth\":".toList[2]? ≠ unsafeLine[2]?) bad

private theorem parse_iff (xs : List Char) (safe : Bool) :
    parse xs = some safe ↔ Layout xs safe := by
  constructor
  · intro hit
    unfold parse at hit
    split at hit
    · cases hit
      assumption
    · obtain ⟨d,n,g,h⟩ : ∃ d n g, counts xs = (d,n,g) := ⟨_,_,_,rfl⟩
      simp only [h,guard,Bool.and_eq_true,beq_iff_eq] at hit
      split at hit
      · rename_i ok
        cases hit
        exact ⟨d,n,g,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩
      · contradiction
  · cases safe
    · intro eq
      change xs = unsafeLine at eq
      simp [parse,eq]
    · rintro ⟨d,n,g,hd,hn,hg,rfl⟩
      simp [parse,separate,counts_safe hd hn hg,guard,hd,hn,hg]

theorem read_iff {report : ByteArray} {safe : Bool} :
    read report = some safe ↔
      ∃ s, String.fromUTF8? report = some s ∧ Layout s.toList safe := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,parse_iff]

/-- Refusal includes a rejected pair, unsupported report or disagreement.
The result comes from independent evaluation of the supplied pair. -/
def check (source ir report : ByteArray) : Option BytePair.Verdict := do
  let v ← BytePair.check source ir
  let safe ← read report
  guard (safe = v.safe)
  return v

theorem check_iff {source ir report : ByteArray} {v : BytePair.Verdict} :
    check source ir report = some v ↔
      BytePair.check source ir = some v ∧ read report = some v.safe := by
  have passed (a : Prop) [Decidable a] (u : Unit) : (guard a : Option Unit) = some u ↔ a := by
    cases u
    by_cases h : a <;> simp [guard,h]
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,passed,Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨_,pair,_,result,_,rfl,rfl⟩
    exact ⟨pair,result⟩
  · rintro ⟨pair,result⟩
    exact ⟨_,pair,_,result,(),rfl,rfl⟩

/-- The reported bit is supported by the actual accepted model and the
decoded constrained IR, including a named replay for the unsafe case. -/
theorem sound {source ir report : ByteArray} {v : BytePair.Verdict}
    (hit : check source ir report = some v) :
    ∃ s src t, String.fromUTF8? report = some s ∧ Layout s.toList v.safe ∧
      BytePair.Evidence source ir v src t ∧
      (Pipeline.SafeC t.model.M ↔ v.safe = true) ∧
      Pipeline.Witness.replayNamedInvC t.model.M [.int v.q,.int 0] 0 = !v.safe ∧
      ((∀ r, (Export.context (Export.fixture v.q)).Reach r →
        (Export.context (Export.fixture v.q)).predicate 1 r = .ok true) ↔ v.safe = true) := by
  obtain ⟨pair,result⟩ := check_iff.mp hit
  obtain ⟨s,utf,layout⟩ := read_iff.mp result
  obtain ⟨src,t,h⟩ := BytePair.sound pair
  exact ⟨s,src,t,utf,layout,h,h.safe,h.replay,h.irHolds⟩

/-- Embedded spellings for the two verdict files of run 49228528088.
Matching the files on disk is a separate observation. -/
def sample (primary : Bool) : ByteArray :=
  (if primary then
    "{\"ignored\":[],\"model\":\"demo\",\"verdict\":\"unsafe\"}\n"
  else
    "{\"depth\":2,\"distinct\":2,\"generated\":3,\"ignored\":[],\"model\":\"demo\",\"verdict\":\"safe\"}\n").toUTF8

theorem read_sample (primary : Bool) : read (sample primary) = some (!primary) := by
  have utf (s : String) : String.fromUTF8? s.toUTF8 = some s := by
    unfold String.fromUTF8?
    rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]
    rfl
  apply read_iff.mpr
  unfold sample
  refine ⟨_,utf _,?_⟩
  cases primary
  · exact ⟨['2'],['2'],['3'],by decide,by decide,by decide,by decide +kernel⟩
  · rfl

/-- All eight combinations, including swapping the report alone. -/
theorem samples (source ir report : Bool) :
    check (ScalarExport.bytes source) (IRCapture.bytes ir) (sample report) =
      if source = ir ∧ source = report then some ⟨ScalarExport.literal source,!source⟩
      else none := by
  unfold check
  rw [BytePair.captures,read_sample]
  cases source <;> cases ir <;> cases report <;> rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Report
