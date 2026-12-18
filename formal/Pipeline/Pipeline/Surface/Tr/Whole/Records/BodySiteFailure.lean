import Pipeline.Surface.Tr.Whole.Records.BodyLayoutRecorded

/-! F0019, #440. Source witnesses for failures at a recorded expression
site. A missing nominal row contradicts the recording checker, even if
the effective lookup fell back from an instance to an ordinary entry. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open Front (CTy)
open BodyHistory.Index (Good extent recorded)
open BodyLimits (Problem site typed conversion typeSite)

variable {g : Graph} {m : String} {c : Cx} {s : Span} {p : Problem}
  {t w : CTy} {n : Nat}

theorem recordedType (hc : Check.checkModel g m true = .ok c.st)
    (read : typed c s = some t) : Good (extent c.st) t := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have inv := recorded history
  unfold typed Cx.tyAtRec at read
  cases h : c.st.monoTy.get? (c.key,c.unit,s.lo,s.hi) with
  | some u =>
    rw [h] at read
    cases read
    exact inv.monoTy _ _ h
  | none =>
    rw [h] at read
    exact inv.tyAt _ _ read

/-- A path through unequal types with no remaining comparison at its leaf.
Tuple components must be paired at the same index. Each child inherits
the entire remaining depth. -/
inductive Compared : CTy → CTy → CTy → CTy → Prop where
  | set : Compared (.set a) (.set b) a b
  | option : Compared (.option a) (.option b) a b
  | map : Compared (.map k a) (.map l b) a b
  | tuple (member : (a,b) ∈ xs.zip ys) : Compared (.tuple xs) (.tuple ys) a b

inductive Comparison : Nat → CTy → CTy → Prop where
  | exhausted : Comparison 0 a b
  | descend {n : Nat} (different : (a == b) = false) (edge : Compared a b x y)
      (child : Comparison n x y) : Comparison (n+1) a b

theorem conversionFailure (bad : conversion c s n t w = .error p) :
    Located c s p ∧ p.kind = .limit .natDepth ∧ Comparison n t w := by
  induction n generalizing t w with
  | zero => rw [conversion] at bad; cases bad; exact ⟨⟨rfl,rfl,rfl⟩,rfl,.exhausted⟩
  | succ n ih =>
    rw [BodyLimits.conversion.eq_def] at bad
    dsimp only at bad
    split at bad
    · contradiction
    rename_i ne
    have diff : (t == w) = false := by simpa using ne
    have step : ∀ {a b}, Compared t w a b → conversion c s n a b = .error p →
        Located c s p ∧ p.kind = .limit .natDepth ∧ Comparison (n+1) t w := by
      intro a b edge h
      obtain ⟨loc,eq,path⟩ := ih h
      exact ⟨loc,eq,.descend diff edge path⟩
    split at bad
    · exact step .set bad
    · exact step .option bad
    · exact step .map bad
    · rcases failedBind bad with loop | ⟨_,_,impossible⟩
      · obtain ⟨⟨x,y⟩,mem,h⟩ := failedEach (f := fun pair : CTy × CTy =>
          conversion c s n pair.1 pair.2) loop
        exact step (.tuple mem) h
      contradiction
    · contradiction

theorem Comparison.rejects (path : Comparison n t w) :
    conversion c s n t w ≠ .ok () := by
  intro ok
  induction path with
  | exhausted => contradiction
  | descend diff edge _ ih =>
    rw [BodyLimits.conversion.eq_def] at ok
    simp only [diff,Bool.false_eq_true,↓reduceIte] at ok
    cases edge with
    | tuple mem =>
      dsimp only at ok
      obtain ⟨_,loop,_⟩ := BodyLimits.splitRun ok
      apply ih
      exact BodyLimits.eachScan (f := fun pair : CTy × CTy =>
        conversion c s _ pair.1 pair.2) loop _ mem
    | _ => exact ih ok

/-- The owner is selected separately for each observation. A monoTy hit
does not force a monoWant hit at the same span. -/
def TypeConflict (c : Cx) (s : Span) (table : Check.TypeSite) : Prop :=
  let key := (c.key,c.unit,s.lo,s.hi)
  let specific := match table with
    | .expression => c.st.monoTy.contains key
    | .pattern => c.st.monoPat.contains key
    | .coercion => c.st.monoWant.contains key
  c.st.typeClash.contains (table,if specific then some c.key else none,c.unit,s.lo,s.hi) = true

inductive SiteLimit (a : Cx) (sp : Span) (depth : Nat) : BodyLimits.Tag → Prop where
  | conflict (table : Check.TypeSite) (used : table = .expression ∨ table = .coercion)
      (clash : TypeConflict a sp table) : SiteLimit a sp depth .siteConflict
  | instanceClash (clash : a.st.monoClash.contains (a.key,a.unit,sp.lo,sp.hi) = true) :
      SiteLimit a sp depth .siteConflict
  | shape {t : CTy} (read : typed a sp = some t) (why : Diagnosis a.st t (.limit tag)) :
      SiteLimit a sp depth tag
  | conversion {t w : CTy} (read : typed a sp = some t) (want : a.wantAtRec a.unit sp = some w)
      (other : (w != .nat) = true) (path : Comparison depth t w) :
      SiteLimit a sp depth .natDepth

theorem typeFailure {table : Check.TypeSite}
    (bad : typeSite c s table = .error p) :
    Located c s p ∧ p.kind = .limit .siteConflict ∧ TypeConflict c s table := by
  letI : Decidable (TypeConflict c s table) := by unfold TypeConflict; dsimp only; infer_instance
  change (if TypeConflict c s table then _ else pure ()) = _ at bad
  split at bad
  · cases bad; exact ⟨⟨rfl,rfl,rfl⟩,rfl,by assumption⟩
  contradiction

/-- No missing-record or selection errors are possible at a checked site. -/
theorem siteFailure (hc : Check.checkModel g m true = .ok c.st)
    (bad : site c s = .error p) :
    Located c s p ∧ ∃ tag, p.kind = .limit tag ∧ SiteLimit c s 64 tag := by
  unfold site at bad
  rcases failedBind bad with first | ⟨_,_,bad⟩
  · obtain ⟨loc,eq,why⟩ := typeFailure first
    exact ⟨loc,_,eq,.conflict _ (.inl rfl) why⟩
  rcases failedBind bad with second | ⟨_,_,bad⟩
  · obtain ⟨loc,eq,why⟩ := typeFailure second
    exact ⟨loc,_,eq,.conflict _ (.inr rfl) why⟩
  cases clash : c.st.monoClash.contains (c.key,c.unit,s.lo,s.hi)
  case true =>
    simp only [clash,↓reduceIte] at bad
    cases bad
    exact ⟨⟨rfl,rfl,rfl⟩,_,rfl,.instanceClash clash⟩
  simp only [clash,Bool.false_eq_true,↓reduceIte] at bad
  split at bad <;> try contradiction
  rename_i t read
  rcases failedBind bad with shape | ⟨_,_,bad⟩
  · obtain ⟨loc,why⟩ := layoutFailure shape
    rcases why.kinds with missing | ⟨tag,eq,_⟩
    · rw [missing] at why
      rcases why with fault | ⟨impossible,_⟩
      · obtain ⟨history⟩ := BodyHistory.checkedHistory hc
        exact False.elim (fault.allocated (recorded history).types (recordedType hc read) rfl)
      contradiction
    rw [eq] at why
    exact ⟨loc,_,eq,.shape read why⟩
  split at bad <;> try contradiction
  rename_i w want
  split at bad <;> try contradiction
  obtain ⟨loc,eq,path⟩ := conversionFailure bad
  exact ⟨loc,_,eq,.conversion read want (by assumption) path⟩

open Front (lay layAll layCtors)
variable {st : Check.St} {d : Nat}

private theorem missingField {ts : List CTy} (mem : t ∈ ts)
    (miss : ∀ j ≤ d, lay st j t = none) : layAll st d ts = none := by
  induction mem generalizing d with
  | head =>
    cases d with
    | zero => rfl
    | succ k => simp [layAll,miss k (Nat.le_succ k)]
  | tail _ _ ih =>
    cases d with
    | zero => rfl
    | succ k =>
      rw [layAll,ih (d := k) (fun j le => miss j (by omega))]
      simp [Bind.bind,Option.bind]; split <;> rfl

private theorem missingRow {cs : List Check.Ctor} {a : Check.Ctor} (mem : a ∈ cs)
    (miss : ∀ j ≤ d, layAll st j (a.fields.map (·.ty)) = none) : layCtors st d cs = none := by
  induction mem generalizing d with
  | head =>
    cases d with
    | zero => rfl
    | succ k => simp [layCtors,miss k (Nat.le_succ k)]
  | tail _ _ ih =>
    cases d with
    | zero => rfl
    | succ k =>
      rw [layCtors,ih (d := k) (fun j le => miss j (by omega))]
      simp [Bind.bind,Option.bind]; split <;> rfl

private def Ancestors (st : Check.St) (seen : List Nat) (d : Nat) : Prop :=
  ∀ i ∈ seen, ∀ j ≤ d, lay st j (.def_ i) = none

private theorem Ancestors.less {seen} (prev : Ancestors st seen d) (le : n ≤ d) :
    Ancestors st seen n := fun i mem j h => prev i mem j (Nat.le_trans h le)

/-- On entry into a nominal, prove failure at every smaller budget
first. A repeat on this branch then uses the smaller-budget result. -/
private theorem nominalFailure {seen : List Nat} {i : Nat}
    (prev : Ancestors st seen d)
    (next : ∀ j < d, Ancestors st (i :: seen) j → lay st (j+1) (.def_ i) = none) :
    lay st d (.def_ i) = none := by
  suffices ∀ k ≤ d, lay st k (.def_ i) = none from this d (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro le
    cases k with
    | zero => rfl
    | succ j =>
      apply next j le
      intro a mem z hz
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ih z (by omega) (by omega)
      · exact prev a tail z (by omega)

private theorem faultMissing {seen kind}
    (fault : Fault st [8,16,32,64] n seen t kind)
    (le : d ≤ n) (prev : Ancestors st seen d) : lay st d t = none := by
  induction fault generalizing d with
  | depth => obtain rfl := Nat.eq_zero_of_le_zero le; rfl
  | cycle _ mem => exact prev _ mem d (Nat.le_refl _)
  | field visible _ decl mem _ ih =>
    refine nominalFailure prev fun j lt anc => ?_
    have miss := missingField (d := j) (st := st)
      (List.mem_map_of_mem (f := fun f : Check.Field => f.ty) mem)
      (fun z hz => ih (by omega) (anc.less hz))
    rw [lay,visible,decl]; simp [miss]
  | payload visible _ decl ctor mem _ ih =>
    refine nominalFailure prev fun j lt anc => ?_
    have miss := missingRow ctor (d := j) (st := st) fun z hz =>
      missingField (List.mem_map_of_mem (f := fun f : Check.Field => f.ty) mem)
        (fun y hy => ih (by omega) (anc.less (by omega)))
    rw [lay,visible,decl]; simp [miss]
  | tuple mem _ ih =>
    cases d with
    | zero => rfl
    | succ k =>
      have miss := missingField mem (d := k) (st := st) fun j hj =>
        ih (by omega) (prev.less (by omega))
      simp [lay,miss]
  | width bad =>
    cases d with
    | zero => rfl
    | succ k =>
      simp at bad
      rw [lay] <;> first | rfl | omega
  | absent visible _ decl | abstract visible _ decl =>
    cases d with
    | zero => rfl
    | succ => rw [lay,visible,decl]; rfl
  | option _ ih | seq _ ih | set _ ih | key _ ih | value _ ih =>
    cases d with
    | zero => rfl
    | succ k =>
      have miss := ih (d := k) (by omega) (prev.less (by omega))
      simp [lay,miss,Bind.bind,Option.bind] <;> split <;> rfl
  | _ => cases d <;> rfl

theorem Diagnosis.missing {kind} (why : Diagnosis st t kind {depth := d, checks := n}) :
    lay st d t = none := by
  rcases why with fault | ⟨_,depth⟩
  · exact faultMissing fault (Nat.le_refl _) (by intro _ mem; contradiction)
  · exact depth.missing

theorem TypeConflict.excluded {table} (ok : typeSite c s table = .ok ()) : ¬ TypeConflict c s table := by
  letI : Decidable (TypeConflict c s table) := by unfold TypeConflict; dsimp only; infer_instance
  change (if TypeConflict c s table then _ else pure ()) = _ at ok
  split at ok <;> first | contradiction | assumption

theorem SiteLimit.rejects {tag} (why : SiteLimit c s 64 tag) : site c s ≠ .ok () := by
  intro ok
  unfold site at ok
  obtain ⟨⟨⟩,expr,rest⟩ := BodyLimits.splitRun ok
  obtain ⟨⟨⟩,want,rest⟩ := BodyLimits.splitRun rest
  cases clash : c.st.monoClash.contains (c.key,c.unit,s.lo,s.hi)
  case true =>
    simp only [clash,↓reduceIte] at rest
    contradiction
  simp only [clash,Bool.false_eq_true,↓reduceIte] at rest
  cases why with
  | conflict table used bad =>
    rcases used with rfl | rfl
    · exact TypeConflict.excluded expr bad
    · exact TypeConflict.excluded want bad
  | instanceClash bad => rw [clash] at bad; contradiction
  | shape read why =>
    rw [read] at rest
    obtain ⟨_,ok,_⟩ := BodyLimits.splitRun rest
    simp only [BodyLimits.layout,why.missing,Option.isNone_none,↓reduceIte] at ok
    obtain ⟨_,_,bad⟩ := BodyLimits.splitRun ok
    contradiction
  | conversion read found different path =>
    simp only [read,found,different,↓reduceIte] at rest
    obtain ⟨_,_,ok⟩ := BodyLimits.splitRun rest
    exact path.rejects ok

theorem siteRefused (hc : Check.checkModel g m true = .ok c.st) :
    (∃ p, site c s = .error p) ↔ ∃ tag, SiteLimit c s 64 tag := by
  constructor
  · rintro ⟨p,bad⟩
    obtain ⟨_,tag,_,why⟩ := siteFailure hc bad
    exact ⟨tag,why⟩
  · rintro ⟨tag,why⟩
    cases h : site c s with
    | ok u => exact False.elim (why.rejects h)
    | error p => exact ⟨p,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
