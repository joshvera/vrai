import Pipeline.Surface.Tr.Whole.Records.BodyCollectionSlots

/-! F0019, #440. Split the checker’s value conditional at the cursor,
branch checks and final type writes. The decomposition is definitionally
equal to the running checker, including its inference probes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M V)
open BodyHistory
namespace Conditions
variable {b z : St} {d : Nat} {x : Expr} {w : Option Check.Ty} {v : V}

abbrev Row := Expr × _root_.Surface.Block
abbrev Cursor := Array Row × Array Span × Expr × Bool

def finish (cur : Expr) : Expr :=
  match cur.k with
  | .block (.mk [] t _) => t
  | _ => cur

/-- The checker records nested conditional spans, excluding the root.
An empty block around the last alternative is peeled exactly once. -/
inductive Chain : Expr → List Row → List Span → Expr → Prop where
  | last {e : Expr} (final : ∀ c t o, e.k ≠ .if_ c t o) :
      Chain e [] [] (finish e)
  | more {c t e sp rows sites y} (tail : Chain e rows sites y) :
      Chain (.mk (.if_ c t (some e)) sp) ((c,t) :: rows) (sp :: sites) y

private def step (_ : Nat) (acc : Cursor) : M (ForInStep Cursor) := do
  let (branches,nested,cur,done) := acc
  match cur.k with
  | .if_ c t o =>
    let some next := o | do
      Check.err cur.sp "an `if` that has a value needs an `else`"
      return .yield acc
    let mut after := nested
    if !branches.isEmpty then after := after.push cur.sp
    return .yield (branches.push (c,t),after,next,done)
  | _ => return .done (branches,nested,cur,true)

private theorem flatten {is : List Nat} {rows : Array Row} {sites : Array Span}
    {out : Cursor} (nonempty : rows.isEmpty = false)
    (run : (forIn is (rows,sites,x,false) step).run b = .ok (out,z))
    (done : out.2.2.2 = true) :
    b = z ∧ ∃ more nested, out.1.toList = rows.toList ++ more ∧
      out.2.1.toList = sites.toList ++ nested ∧ Chain x more nested (finish out.2.2.1) := by
  induction is generalizing rows sites x with
  | nil => cases run; contradiction
  | cons i is ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,_,first,last⟩ := bindRun run
    obtain ⟨kind,sp⟩ := x
    unfold step at first
    simp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp,nonempty,Bool.not_false,↓reduceIte] at first
    split at first
    · rename_i c t o
      cases o with
      | none => contradiction
      | some y =>
        cases first
        obtain ⟨same,more,nested,a,h,tail⟩ := ih (by simp) last
        exact ⟨same,_,_,by simpa using a,by simpa using h,.more tail⟩
    · cases first
      cases last
      exact ⟨rfl,[],[],by simp,by simp,.last (by assumption)⟩

private theorem rowsOf {c t e sp a} {out : Cursor}
    (run : (forIn [0:checkDepth] (#[],#[],.mk (.if_ c t (some e)) sp,false) step).run b =
      .ok (out,a)) (done : out.2.2.2 = true) :
    b = a ∧ Chain (.mk (.if_ c t (some e)) sp) out.1.toList (sp :: out.2.1.toList)
      (finish out.2.2.1) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
  rw [show [0:checkDepth].size = (checkDepth-1)+1 from rfl] at run
  rw [List.range'_succ,List.forIn_cons] at run
  obtain ⟨_,_,first,tail⟩ := bindRun run
  change Except.ok (ForInStep.yield (#[(c,t)],#[],e,false), b) = _ at first
  cases first
  obtain ⟨same,_,_,rows,sites,chain⟩ := flatten (rows := #[(c,t)]) (sites := #[])
    (x := e) (by rfl) tail done
  rw [rows,sites]
  exact ⟨same,.more chain⟩

abbrev Acc := Option Check.Ty × Option Check.Ty × Array (Option V)

def close (nested : Array Span) (first : Option Check.Ty) (thens : Array (Option V)) (last : V) :
    M V := do
  let mut acc := last
  let mut vs := thens.toList.filterMap id
  if let some f := first then
    let joined := Check.joinSiblings f ((vs ++ [acc]).map (·.ty))
    vs := vs.map (Check.coerce · joined)
    acc := Check.coerce acc joined
  let mut outTy := vs.head!.ty
  for b in vs ++ [acc] do
    if b.ty != outTy && Check.isInt outTy && Check.isInt b.ty then outTy := .int
  if (← get).record then
    for sp in nested do
      let s ← get
      if s.inMono || s.synthetic then
        if let some k := s.within then
          set { s with monoTy := s.monoTy.insertIfNew (k, s.cur, sp.lo, sp.hi) outTy,
                       typeClash := s.afterType .expression (some k) sp outTy }
      else
        set { s with tyAt := s.tyAt.insert (s.cur, sp.lo, sp.hi) outTy,
                     typeClash := s.afterType .expression none sp outTy }
  return { ty := outTy, plain := vs.head!.plain }

def loop (d : Nat) (rows : Array Row) (is : List Nat) (acc : Acc) : M Acc :=
  forIn is acc fun i a => do
    let _ ← Check.exprAt d rows[i]!.1 (some .bool)
    if a.2.2[i]!.isNone then
      let v ← Check.blockAt d rows[i]!.2 a.1
      let next := a.2.2.set! i (some v)
      if a.1.isNone then
        return .yield (some (Check.siblingTy v.ty),some v.ty,next)
      else return .yield (a.1,a.2.1,next)
    else return .yield a

def complete (d : Nat) (rows : Array Row) (sites : Array Span) (last : Expr)
    (a : Acc) (prior : Option V) : M V := do
  let out ← loop d rows (List.range rows.size) a
  let v ← match prior with
    | some v => pure v
    | none => Check.exprAt d last out.1
  close sites out.2.1 out.2.2 v

def tail (b : _root_.Surface.Block) : Expr := match b with | .mk _ t _ => t
def infer (rows : Array Row) (i : Nat) : M Bool := do
  return !(← Check.needsContext (tail rows[i]!.2))

def check (d : Nat) (rows : Array Row) (sites : Array Span) (last : Expr) (want : Option Check.Ty) :
    M V := do
  let init := rows.map fun _ => (none : Option V)
  let plain := complete d rows sites last (want,none,init) none
  if want.isNone && (← Check.needsContext (tail rows[0]!.2)) then
    let idx ← (List.range rows.size).findM? (infer rows)
    match idx with
    | some i =>
      let v ← Check.blockAt d rows[i]!.2 none
      complete d rows sites last (some (Check.siblingTy v.ty),some v.ty,init.set! i (some v)) none
    | none =>
      if !(← Check.needsContext last) then
        let v ← Check.exprAt d last none
        complete d rows sites last (some (Check.siblingTy v.ty),some v.ty,init) (some v)
      else plain
  else plain

/-- Recover the actual checker continuation after the array-building loop. -/
theorem checked {c t e sp}
    (run : (Check.ifExprAt (d+1) (.mk (.if_ c t (some e)) sp) w).run b = .ok (v,z)) :
    ∃ rows sites last, Chain (.mk (.if_ c t (some e)) sp) rows.toList (sp :: sites.toList) last ∧
      (check d rows sites last w).run b = .ok (v,z) := by
  rw [Check.ifExprAt.eq_def] at run
  dsimp -zeta only at run
  obtain ⟨acc,a,scan,rest⟩ := bindRun run
  have done : acc.2.2.2 = true := by
    cases h : acc.2.2.2
    · simp only [h,Bool.false_eq_true,↓reduceIte] at rest
      contradiction
    · rfl
  obtain ⟨rfl,chain⟩ := rowsOf (c := c) (t := t) (e := e) (sp := sp) scan done
  refine ⟨_,_,_,chain,?_⟩
  simp only [done,↓reduceIte] at rest
  exact rest
open BodyHistory.Slots
variable {sites : Array Span} {first : Option Check.Ty} {vs : Array (Option V)} {last : V}

set_option maxHeartbeats 900000 in
theorem closeSafeAt {names : Bool} {k : FocusAt names} (good : Good k sites) : Slots.Safe k (close sites first vs last) := by
  unfold close
  checker_slots

theorem closeSafe {k : Focus} (good : Good k sites) : Slots.Safe k (close sites first vs last) :=
  closeSafeAt good

set_option maxHeartbeats 900000 in
theorem closePass : Pass.Safe (close sites first vs last) := by
  unfold close
  checker_effect

end Conditions

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
