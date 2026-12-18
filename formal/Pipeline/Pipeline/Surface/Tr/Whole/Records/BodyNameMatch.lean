import Pipeline.Surface.Tr.Whole.Records.BodyNameIf

/-! F0019, #440. Match scrutinees and bodies keep their own resolution
sites through scoped patterns and inference-ordered arm visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open StatementSlot
open Operand (Single Pair)
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z h t : St} {e x y l r : Expr} {sp s : Span} {kind : ExprKind}
  {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

variable {xs : List Arm} {q : Pattern} {loc : Span} {i j n : Nat}
  {leaf : Child} {err : BodyLimits.Problem} {g : Graph} {m : String}
  {rs : BodyLimits.RequestRoots c.st}

theorem Vacant.scrutineeBody {sv : V} (site : Vacant x sp b a)
    (body : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) w).run b = .ok (v,u))
    (first : (Check.exprAt d x none).run b = .ok (sv,a)) :
    Vacant (.mk (.match_ x xs) s) sp b u := by
  refine ⟨fun _ => MatchSlot.costOfAt (names := true) site.cost,?_⟩
  intro k n eq room start
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    obtain ⟨paid,others,_⟩ := MatchSlot.separateAt eq site.cost room
    exact MatchSlot.valueAt body first (site.keep eq paid start) others

theorem Vacant.scrutinee {sv : V} (site : Vacant x sp b a)
    (run : ValueRun (d+1) b (.mk (.match_ x xs) s) w z)
    (body : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) w).run b = .ok (v,u))
    (first : (Check.exprAt d x none).run b = .ok (sv,a)) :
    Vacant (.mk (.match_ x xs) s) sp b z := by
  have part := site.scrutineeBody body first
  exact ⟨part.cost,fun eq room start => finishName run body (part.keep eq room start)⟩

theorem Framed.scrutinee (seen : Framed c (.mk (.match_ x xs) s)) : Framed c x := by
  obtain ⟨_,_,_,_,run,valid,good,home,tables,keep,frame⟩ := seen.visit
  obtain ⟨_,_,_,full,body,later⟩ := checkedBody run
  obtain ⟨_,_,_,_,first,_,_⟩ := ValueArms.checked (c := c) body valid good home
    (later.trans tables).toTables
  obtain ⟨_,hit⟩ := ValueRun.full first
  exact ⟨_,_,_,_,hit,valid,Index.Good.none,home,
    (MatchSlot.valueAfter body first).trans (later.trans tables),
    fun site => keep (site.scrutinee full first),
    fun site => frame (site.scrutinee full body first)⟩

theorem Framed.arm (seen : Framed c (.mk (.match_ x xs) s))
    (hit : Arm.mk q e loc ∈ xs) : Framed c e := by
  obtain ⟨_,_,_,_,_,body,valid,good,home,later,lift⟩ := seen.bodyInterval
  obtain ⟨_,_,_,_,_,window,run,dest,protect⟩ :=
    ValueArms.enteredFramed (c := c) body valid good home later.toTables hit
  exact lift ((PartSlice.ofFrame window protect).expr run dest)

theorem Framed.recording (seen : Framed c e) (registry : BodyStmt.Guard.Registry c.st)
    (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = []) : ValueRecording c e := by
  obtain ⟨_,_,_,_,run,valid,good,home,tables,keep,_⟩ := seen.visit
  exact ⟨registry,ready,_,_,_,_,run,valid,good,home,tables,keep⟩

theorem Framed.matchPath (seen : Framed c (.mk (.match_ x xs) s))
    (registry : BodyStmt.Guard.Registry c.st) (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = [])
    (path : ChildPath i (.job c n (.value (.mk (.match_ x xs) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ Framed c y ∧ ChildPath k (.job c f (.value y)) j leaf :=
  matchDescent (P := Framed c) seen.scrutinee (fun hit => seen.arm hit)
    (seen.recording registry ready).scrutinee.2 path gap

/-- The first value outside the operand, collection, conditional and
match cases. The depth and the final failing job are still those of
the scanner path, including when a nested call needs a child visit. -/
structure AfterMatches (c : ScanCx) (j : Nat) (leaf : Child) (err : BodyLimits.Problem)
    (k f : Nat) (y : Expr) : Prop where
  framed : Framed c y
  otherMatch : ¬ ∃ x xs, y.k = .match_ x xs
  otherBranch : ¬ Conditions.Form y.k
  otherOperand : ¬ ValueOperands.Form y.k
  otherMember : ¬ ∃ l r, y.k = .binary .in_ l r
  otherCollection : ¬ ∃ lit : CollectionLiteral, y.k = lit.kind
  path : ChildPath k (.job c f (.value y)) j leaf
  deeper : ∀ {fn args loc}, y = .mk (.call fn args) loc →
    CompoundLookup c f (.call fn args) loc err → j < k

theorem Framed.matches (seen : Framed c e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (registry : BodyStmt.Guard.Registry c.st) (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = [])
    (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ∃ k f y, k ≤ i ∧ AfterMatches c j leaf err k f y := by
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    obtain ⟨_,_,⟨kind,pos⟩,le,hit,branch,operand,member,literal,rest,calls⟩ :=
      seen.branches hc selected path gap bad
    by_cases matching : ∃ x xs, kind = .match_ x xs
    · obtain ⟨_,_,rfl⟩ := matching
      obtain ⟨_,_,_,lt,child,tail⟩ := hit.matchPath registry ready rest gap
      have smaller := Nat.lt_of_lt_of_le lt le
      obtain ⟨_,_,_,bound,out⟩ := ih _ smaller child tail
      exact ⟨_,_,_,Nat.le_trans bound (Nat.le_of_lt smaller),out⟩
    exact ⟨_,_,_,le,hit,matching,branch,operand,member,literal,rest,calls⟩

/-- Obtain both the pattern registry and the protected name from the
committed function. No assumption about the callee lookup is needed. -/
theorem tailMatches {fn : FnItem} {act : Bool} {ss : List Stmt}
    (evidence : RecordedSuffix g m c fn act ss e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (body : fn.body = .mk ss e s) (plain : act = true → BodyLimits.directValue e.k = true)
    (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ∃ k f y, k ≤ i ∧ AfterMatches c j leaf err k f y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,reg,ready,_⟩ := evidence.returned selected body
  exact (Framed.tailValue evidence selected body plain).matches hc selected reg ready path gap bad

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
