import Pipeline.Surface.Tr.Whole.Records.BodyExprPairs
import Pipeline.Surface.Tr.Whole.Records.BodyExprRestores
import Pipeline.Surface.Tr.Whole.Records.BodyStmt

/-! F0019, #440. A value conditional collects the entire else-if chain
before checking a branch. Recover the state before the first guard,
including a block or final expression checked early for its type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
variable {d i : Nat} {b z : St} {w : Option Check.Ty} {v : V}
  {test other : Expr} {yes : Block} {sp : Span}

abbrev IfRows := Array (Expr × Block)
private abbrev IfState := IfRows × Array Span × Expr × Bool

private def collectIf (rounds : List Nat) (rows : IfRows) (nested : Array Span)
    (cur : Expr) : Check.M IfState :=
  forIn rounds (rows,nested,cur,false) fun _ s =>
    match s.2.2.1.k with
    | .if_ c t o =>
      match o with
      | some no =>
        if !s.1.isEmpty then pure (.yield (s.1.push (c,t),s.2.1.push s.2.2.1.sp,no,s.2.2.2))
        else pure (.yield (s.1.push (c,t),s.2.1,no,s.2.2.2))
      | _ => do
        Check.err s.2.2.1.sp "an `if` that has a value needs an `else`"
        pure (.yield (s.1,s.2.1,s.2.2.1,s.2.2.2))
    | _ => pure (.done (s.1,s.2.1,s.2.2.1,true))

/-- Include a nested span for each else-if, excluding the outer span.
The final expression is kept intact until the context probe. -/
inductive IfChain : Expr → IfRows → Array Span → Expr → Prop where
  | last {x} (stop : ∀ c t o, x.k ≠ .if_ c t o) : IfChain x #[] #[] x
  | more {c t no s rows nested x} (rest : IfChain no rows nested x) :
      IfChain (.mk (.if_ c t (some no)) s) (#[(c,t)] ++ rows) (#[s] ++ nested) x

private theorem collectIfRun {rounds rows nested cur out spans last}
    (run : (collectIf rounds rows nested cur).run b = .ok ((out,spans,last,true),z))
    (nonempty : rows.isEmpty = false) :
    ∃ ys ps, IfChain cur ys ps last ∧ out = rows ++ ys ∧ spans = nested ++ ps ∧ z = b := by
  induction rounds generalizing rows nested cur with
  | nil => rw [collectIf,List.forIn_nil] at run; cases run
  | cons i is ih =>
    rw [collectIf,List.forIn_cons] at run
    obtain ⟨a,m,head,tail⟩ := bindRun run
    split at head
    · rename_i c t opt eq
      cases opt with
      | none => contradiction
      | some no =>
        simp only [nonempty,Bool.not_false,↓reduceIte] at head
        cases head
        obtain ⟨ys,ps,chain,rfl,rfl,rfl⟩ := ih (cur := no) (rows := rows.push (c,t))
          (nested := nested.push cur.sp) tail (by simp)
        cases cur
        cases eq
        exact ⟨_,_,.more chain,by simp,by simp [Expr.sp],rfl⟩
    · rename_i stop
      cases head
      cases tail
      exact ⟨_,_,.last stop,by simp,by simp,rfl⟩

def ifTail (block : Block) : Expr := match block with | .mk _ t _ => t

def ifElse (x : Expr) : Expr := match x.k with
  | .block (.mk [] t _) => t
  | _ => x

def ifIndex (rows : IfRows) : Check.M (Option Nat) :=
  (List.range rows.size).findM? fun i => do return !(← Check.needsContext (ifTail rows[i]!.2))

/-- The index is in the complete array, including the first branch.
Only when the search fails does the checker probe the final else. -/
inductive IfSeed (d : Nat) (b : St) (w : Option Check.Ty) (rows : IfRows) (last : Expr) :
    St → Option Check.Ty → Prop where
  | direct {flag} (probe : (Check.needsContext (ifTail rows[0]!.2)).run b = .ok (flag,b))
      (skip : (w.isNone && flag) ≠ true) : IfSeed d b w rows last b w
  | search {pick a hint}
      (probe : (Check.needsContext (ifTail rows[0]!.2)).run b = .ok (true,b))
      (infer : w = none)
      (choice : (ifIndex rows).run b = .ok (pick,b))
      (start : match pick with
        | some i => i < rows.size ∧ ∃ v, (Check.blockAt d rows[i]!.2 none).run b = .ok (v,a) ∧
            hint = some (Check.siblingTy v.ty)
        | none => ∃ flag, (Check.needsContext (ifElse last)).run b = .ok (flag,b) ∧
            if flag then a = b ∧ hint = none else
              ∃ v, (Check.exprAt d (ifElse last) none).run b = .ok (v,a) ∧
                hint = some (Check.siblingTy v.ty)) :
      IfSeed d b w rows last a hint

def IfPrefix (d : Nat) (b : St) (w : Option Check.Ty) (test : Expr)
    (yes : Block) (other : Expr) (a : St) (hint : Option Check.Ty) : Prop :=
  ∃ rows nested last, IfChain other rows nested last ∧
    IfSeed d b w (#[(test,yes)] ++ rows) last a hint

theorem IfPrefix.preserves {a hint} (start : IfPrefix d b w test yes other a hint) :
    Preserves b a := by
  obtain ⟨_,_,_,_,seed⟩ := start
  cases seed with
  | direct => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | @search pick _ _ _ _ _ first =>
    cases pick with
    | some i =>
      obtain ⟨_,_,block,_⟩ := first
      exact blockPreserves block
    | none =>
      obtain ⟨flag,_,fallback⟩ := first
      cases flag with
      | true =>
        obtain ⟨eq,_⟩ := fallback
        subst a
        exact ⟨rfl,rfl,rfl,rfl,rfl⟩
      | false =>
        obtain ⟨_,run,_⟩ := fallback
        exact exprPreserves run

/-- Inputs and result of the first then block. The seed determines the
actual expectation, even if the whole expression had none. -/
def IfFirst (d : Nat) (b : St) (w : Option Check.Ty) (test : Expr) (yes : Block)
    (other : Expr) (u : St) (hint : Option Check.Ty) (y : V) : Prop :=
  ∃ a x m, IfPrefix d b w test yes other a hint ∧
    (Check.exprAt d test (some .bool)).run a = .ok (x,u) ∧
    (Check.blockAt d yes hint).run u = .ok (y,m)

theorem IfFirst.preserves {u hint y} (first : IfFirst d b w test yes other u hint y) :
    Preserves b u := by
  obtain ⟨_,_,_,start,guard,_⟩ := first
  obtain ⟨body,unit,owner,record,mode⟩ := start.preserves
  obtain ⟨body',unit',owner',record',mode'⟩ := exprPreserves guard
  exact ⟨body'.trans body,unit'.trans unit,owner'.trans owner,record'.trans record,mode'.trans mode⟩

/-- The probe that starts a search and its first iteration inspect
the same tail in the same state. Index zero therefore cannot win. -/
theorem IfSeed.laterIndex {rows : IfRows} {j}
    (probe : (Check.needsContext (ifTail rows[0]!.2)).run b = .ok (true,b))
    (choice : (ifIndex rows).run b = .ok (some j,b)) : 0 < j := by
  unfold ifIndex at choice
  cases h : rows.size with
  | zero =>
    rw [h,List.range_zero,List.findM?] at choice
    cases choice
  | succ n =>
    rw [h,List.range_succ_eq_map,List.findM?] at choice
    obtain ⟨flag,m,head,rest⟩ := bindRun choice
    obtain ⟨want,a,run,ret⟩ := bindRun head
    rw [probe] at run
    cases run
    cases ret
    have mem := (contextIndexRun (fun i => ifTail rows[i]!.2)
      (indices := (List.range n).map Nat.succ) (choice := some j) rest).2 j rfl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.succ_pos _

private theorem freshHead {rows : IfRows}
    (size : 0 < rows.size) :
    (rows.map fun _ => (none : Option V))[0]! = none := by
  rw [getElem!_pos _ _ (by simpa using size),Array.getElem_map]

private theorem freshAfterSeed {rows : IfRows} {j} {y : V}
    (size : 0 < rows.size) (later : 0 < j) :
    ((rows.map fun _ => (none : Option V)).set! j (some y))[0]! = none := by
  rw [Array.set!_eq_setIfInBounds,getElem!_pos _ _ (by simpa using size),
    Array.getElem_setIfInBounds_ne (by simpa using size) (Nat.ne_of_gt later),Array.getElem_map]

open Front (lay)

/-- On disagreement the final loop can only widen an integer to Int. -/
private def widen (xs : List V) (t : Check.Ty) : Check.M Check.Ty :=
  forIn xs t fun v a =>
    if v.ty != a && Check.isInt a && Check.isInt v.ty then pure (.yield .int)
    else pure (.yield a)

private theorem widenLayout {xs t out}
    (run : (widen xs t).run b = .ok (out,z)) : LayoutEq t out := by
  induction xs generalizing t with
  | nil =>
    rw [widen,List.forIn_nil] at run
    cases run
    exact fun _ _ => rfl
  | cons x xs ih =>
    rw [widen,List.forIn_cons] at run
    obtain ⟨_,_,step,tail⟩ := bindRun run
    split at step
    · rename_i ints
      cases step
      intro st n
      refine Eq.trans ?_ (ih (t := .int) tail st n)
      have int := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ints).1).2
      cases t <;> first | contradiction | cases n <;> rfl
    · cases step
      exact ih tail

private abbrev IfLoop := Option Check.Ty × Option Check.Ty × Array (Option V)

private def ifLoop (d : Nat) (rows : IfRows) (is : List Nat) (state : IfLoop) : Check.M IfLoop :=
  forIn is state fun i s => do
    let _ ← Check.exprAt d rows[i]!.1 (some .bool)
    if s.2.2[i]!.isNone then
      let v ← Check.blockAt d rows[i]!.2 s.1
      if s.1.isNone then
        pure (.yield (some (Check.siblingTy v.ty),some v.ty,s.2.2.set! i (some v)))
      else pure (.yield (s.1,s.2.1,s.2.2.set! i (some v)))
    else pure (.yield (s.1,s.2.1,s.2.2))

/-- Later entries may be reused or checked. Neither case changes the
first written result or the seed used by joinSiblings. -/
private theorem ifLoopHead {rows is t f ts u g us}
    (run : (ifLoop d rows is (some t,f,ts)).run b = .ok ((u,g,us),z))
    (later : ∀ i ∈ is, 0 < i) (h : ts[0]? = some (some v)) :
    u = some t ∧ g = f ∧ us[0]? = some (some v) := by
  induction is generalizing b ts with
  | nil =>
    rw [ifLoop,List.forIn_nil] at run
    cases run
    exact ⟨rfl,rfl,h⟩
  | cons j js ih =>
    rw [ifLoop,List.forIn_cons] at run
    obtain ⟨_,_,step,tail⟩ := bindRun run
    obtain ⟨_,_,_,rest⟩ := bindRun step
    have more := fun i m => later i (List.mem_cons_of_mem j m)
    split at rest
    · obtain ⟨y,a,_,ret⟩ := bindRun rest
      simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte] at ret
      cases ret
      apply ih tail more
      rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Nat.ne_of_gt (later j List.mem_cons_self))]
      exact h
    · cases rest
      exact ih tail more h

private theorem afterFirst {rows : IfRows} {tail : IfRows} {t f u g us} {ts : Array (Option V)}
    {y : V}
    (run : (ifLoop d rows ((List.range tail.size).map Nat.succ)
      (some t,f,ts.set! 0 (some y))).run b = .ok ((u,g,us),z)) (size : 0 < ts.size) :
    g = f ∧ us[0]? = some (some y) := by
  refine (ifLoopHead run ?_ ?_).2
  · intro i mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.succ_pos _
  · simp [Array.set!_eq_setIfInBounds,size]

private theorem afterGuard {rows tail : IfRows} {w : Option Check.Ty} {f u g us} {m : St} {ts : Array (Option V)}
    {y : V} {o : ForInStep IfLoop}
    (step : ((if w.isNone then pure (.yield (some (Check.siblingTy y.ty),some y.ty,ts.set! 0 (some y)))
         else pure (.yield (w,f,ts.set! 0 (some y)))) : Check.M (ForInStep IfLoop)).run b = .ok (o,m))
    (run : (match o with
      | .done a => (pure a : Check.M IfLoop)
      | .yield a => ifLoop d rows ((List.range tail.size).map Nat.succ) a).run m = .ok ((u,g,us),z))
    (size : 0 < ts.size) (layout : ∀ t, f = some t → LayoutEq y.ty t) :
    us[0]? = some (some y) ∧ (∀ t, g = some t → LayoutEq y.ty t) := by
  cases w with
  | none =>
    cases step
    obtain ⟨rfl,head⟩ := afterFirst (d := d) (rows := rows) (tail := tail)
      (t := Check.siblingTy y.ty) (f := some y.ty) (y := y) run size
    exact ⟨head,by intro t hit; cases hit; exact fun _ _ => rfl⟩
  | some t =>
    cases step
    obtain ⟨rfl,head⟩ := afterFirst (d := d) (rows := rows) (tail := tail)
      (t := t) (f := f) (y := y) run size
    exact ⟨head,layout⟩

private theorem firstOutput {ts : Array (Option V)}
    (h : ts[0]? = some (some v)) : ∃ rest, ts.toList.filterMap id = v::rest := by
  rw [← Array.getElem?_toList] at h
  generalize ts.toList = xs at *
  cases xs with
  | nil => cases h
  | cons a as =>
    simp at h
    subst a
    exact ⟨as.filterMap id,rfl⟩

private theorem joinedFirst {ts : Array (Option V)} {f : Check.Ty}
    (h : ts[0]? = some (some v)) (same : LayoutEq v.ty f) (types : List Check.Ty) :
    LayoutEq v.ty (((ts.toList.filterMap id).map
      (Check.coerce · (Check.joinSiblings f types))).head!.ty) := by
  obtain ⟨_,eq⟩ := firstOutput h
  rw [eq,List.map_cons]
  intro st n
  have shape := (same st n).trans (joinLayout (ts := types)).symm
  exact shape.trans (coerceLayout shape).symm

/-- Nonempty blocks forget literal metadata but preserve the inferred type. -/
theorem blockInferred
    (block : (Check.blockAt d yes w).run b = .ok (v,z)) :
    LayoutEq v.ty (inferred w v) := by
  obtain ⟨ss,tail,p⟩ := yes
  cases d with
  | zero => rw [Check.blockAt.eq_def] at block; contradiction
  | succ d =>
    rw [BodyStmt.blockRun] at block
    obtain ⟨_,_,_,scope,_⟩ := BodyHistory.scopeRun block
    obtain ⟨y,_,values,ret⟩ := bindRun scope
    cases ret
    unfold BodyStmt.values at values
    obtain ⟨_,_,_,run⟩ := bindRun values
    have shape := inferredLayout run
    cases ss <;> exact shape

private theorem seedBlockLayout {t}
    (block : (Check.blockAt d yes (some (Check.siblingTy t))).run b = .ok (v,z)) :
    LayoutEq v.ty t :=
  fun st n => (blockInferred block st n).trans (siblingLayout (t := t))

def FinalElse (other : Expr) : Prop := ∀ c t o, other.k ≠ .if_ c t o

/-- No additional rows, and no empty block stripped by the checker. -/
def DirectElse (other : Expr) : Prop := FinalElse other ∧ ifElse other = other

/-- The only terminal else rewritten by the checker has no statements.
Its tail is checked in the parent scope, without entering the block. -/
theorem strippedElse (diff : ifElse other ≠ other) :
    ∃ tail p s, other = .mk (.block (.mk [] tail p)) s := by
  obtain ⟨k,s⟩ := other
  unfold ifElse at diff
  simp only [Expr.k] at diff
  split at diff
  · exact ⟨_,_,_,rfl⟩
  · exact False.elim (diff rfl)

theorem IfChain.final {rows spans last} (chain : IfChain other rows spans last)
    (stop : FinalElse other) : rows = #[] ∧ last = other := by
  cases chain with
  | last => exact ⟨rfl,rfl⟩
  | more => exact False.elim (stop _ _ _ rfl)

/-- A terminal else either provides the sibling type before the test
or consumes it after checking the then block. -/
inductive ElsePosition (d : Nat) (b : St) (w : Option Check.Ty) (yes : Block)
    (other : Expr) (u : St) (hint : Option Check.Ty) (y : V) :
    St → Option Check.Ty → V → Prop where
  | early {result out} (infer : w = none) (seed : hint = some (Check.siblingTy result.ty))
      (run : (Check.exprAt d (ifElse other) none).run b = .ok (result,out)) :
      ElsePosition d b w yes other u hint y b none result
  | later {a result out} (order : hint = w)
      (block : (Check.blockAt d yes hint).run u = .ok (y,a))
      (run : (Check.exprAt d (ifElse other) (some (inferred hint y))).run a = .ok (result,out)) :
      ElsePosition d b w yes other u hint y a (some (inferred hint y)) result

theorem ElsePosition.preserves {u hint y a t result}
    (pos : ElsePosition d b w yes other u hint y a t result)
    (first : IfFirst d b w test yes other u hint y) : Preserves b a := by
  cases pos with
  | early => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | later _ block _ =>
    obtain ⟨body,unit,owner,record,mode⟩ := first.preserves
    obtain ⟨body',unit',owner',record',mode'⟩ := blockPreserves block
    exact ⟨body'.trans body,unit'.trans unit,owner'.trans owner,record'.trans record,mode'.trans mode⟩

theorem ElsePosition.checked {u hint y a t result}
    (pos : ElsePosition d b w yes other u hint y a t result)
    (first : IfFirst d b w test yes other u hint y) :
    ∃ z, (Check.exprAt d (ifElse other) t).run a = .ok (result,z) ∧ LayoutEq result.ty y.ty := by
  cases pos with
  | early _ seed term =>
    subst hint
    obtain ⟨_,_,_,_,_,run⟩ := first
    exact ⟨_,term,fun st n => (seedBlockLayout run st n).symm⟩
  | later _ block term =>
    exact ⟨_,term,fun st n => (inferredLayout term st n).trans (blockInferred block st n).symm⟩

def ElseRun (d : Nat) (b : St) (w : Option Check.Ty) (yes : Block)
    (other : Expr) (u : St) (hint : Option Check.Ty) (y : V) : Prop :=
  FinalElse other → ∃ a t v, ElsePosition d b w yes other u hint y a t v

private theorem noMoreRows {rows tail : IfRows} {w : Option Check.Ty} {f u g us} {m : St} {ts : Array (Option V)}
    {y : V} {o : ForInStep IfLoop}
    (step : ((if w.isNone then pure (.yield (some (Check.siblingTy y.ty),some y.ty,ts.set! 0 (some y)))
         else pure (.yield (w,f,ts.set! 0 (some y)))) : Check.M (ForInStep IfLoop)).run b = .ok (o,m))
    (run : (match o with
      | .done a => (pure a : Check.M IfLoop)
      | .yield a => ifLoop d rows ((List.range tail.size).map Nat.succ) a).run m = .ok ((u,g,us),z))
    (done : tail = #[]) : z = b ∧ u = some (inferred w y) := by
  subst tail
  cases w <;> cases step <;> change (pure _ : Check.M IfLoop).run _ = _ at run <;>
    cases run <;> exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1200000 in
/-- The first then block runs immediately after its guard. Its layout
survives sibling coercion, integer widening and nested-span writes.
When there is one row, recover the precise check of the final else. -/
theorem valueChainRun
    (run : (Check.exprBodyAt (i+1) (.mk (.if_ test yes (some other)) sp) w).run b = .ok (v,z)) :
    ∃ d u hint y, i = d+1 ∧ IfFirst d b w test yes other u hint y ∧ (LayoutEq y.ty v.ty ∧ ElseRun d b w yes other u hint y) := by
  rw [Check.exprBodyAt.eq_def] at run
  change (Check.ifExprAt i _ w).run b = .ok (v,z) at run
  cases i with
  | zero => contradiction
  | succ d =>
    rw [Check.ifExprAt.eq_def] at run
    dsimp only at run
    erw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
    obtain ⟨vars,u,loop,rest⟩ := bindRun run
    obtain ⟨out,ps,last,complete⟩ := vars
    cases complete with
    | false => contradiction
    | true =>
      have parsed : (collectIf (List.range' 0 checkDepth) #[] #[]
          (.mk (.if_ test yes (some other)) sp)).run b = .ok ((out,ps,last,true),u) := loop
      rw [collectIf,show checkDepth = (checkDepth-1)+1 from rfl,List.range'_succ,List.forIn_cons] at parsed
      obtain ⟨a,m,head,tail⟩ := bindRun parsed
      cases head
      obtain ⟨rows,nested,chain,rfl,rfl,same⟩ := collectIfRun (cur := other)
        (rows := #[(test,yes)]) (nested := #[]) (rounds := List.range' 1 (checkDepth-1)) tail rfl
      subst u
      rw [ite_eq_left rfl] at rest
      obtain ⟨flag,m,probe,select⟩ := bindRun rest
      cases contextProbe probe
      have zero : (#[(test,yes)] ++ rows)[0]! = (test,yes) := by
        rw [getElem!_pos _ _ (by simp [Nat.add_comm]),Array.getElem_append_left (by simp)]
        rfl
      have size : 0 < (#[(test,yes)] ++ rows).size := by simp [Nat.add_comm]
      clear run loop rest
      split at select
      case' isFalse skip =>
        have seed : IfPrefix d b w test yes other b w := ⟨_,_,_,chain,.direct probe skip⟩
        obtain ⟨⟨want,first,ts⟩,post,checks,finish⟩ := bindRun select
      case' isTrue choose =>
        simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at choose
        obtain ⟨rfl,rfl⟩ := choose
        obtain ⟨pick,t,choice,body⟩ := bindRun select
        obtain ⟨same,index⟩ := contextIndexRun (fun i => ifTail (#[(test,yes)] ++ rows)[i]!.2) choice
        subst t
        cases pick
        case' some j =>
          have later := IfSeed.laterIndex (rows := #[(test,yes)] ++ rows) probe choice
          obtain ⟨y,a,block,rest⟩ := bindRun body
          have seed : IfPrefix d b none test yes other a (some (Check.siblingTy y.ty)) :=
            ⟨_,_,_,chain,.search probe rfl choice ⟨List.mem_range.mp (index j rfl),y,block,rfl⟩⟩
          obtain ⟨⟨want,first,ts⟩,post,checks,finish⟩ := bindRun rest
        case' none =>
          obtain ⟨flag,m,probeElse,rest⟩ := bindRun body
          cases contextProbe probeElse
          cases flag
          case' false =>
            obtain ⟨y,a,fallback,rest⟩ := bindRun rest
            have seed : IfPrefix d b none test yes other a (some (Check.siblingTy y.ty)) :=
              ⟨_,_,_,chain,.search probe rfl choice ⟨false,probeElse,y,fallback,rfl⟩⟩
            obtain ⟨⟨want,first,ts⟩,post,checks,finish⟩ := bindRun rest
          case' true =>
            have seed : IfPrefix d b none test yes other b none :=
              ⟨_,_,_,chain,.search probe rfl choice ⟨true,probeElse,rfl,rfl⟩⟩
            obtain ⟨⟨want,first,ts⟩,post,checks,finish⟩ := bindRun rest
      all_goals
        rw [Array.size_append,show #[(test,yes)].size = 1 from rfl,Nat.add_comm,
          List.range_succ_eq_map,List.forIn_cons] at checks
        obtain ⟨o,r,one,loop⟩ := bindRun checks
        obtain ⟨x,m,checked,thenStep⟩ := bindRun one
        first | rw [freshHead size] at thenStep
              | rw [freshAfterSeed size later] at thenStep
        rw [Option.isNone_none,ite_eq_left rfl] at thenStep
        obtain ⟨y,n,block,ret⟩ := bindRun thenStep
        rw [zero] at checked block
        refine ⟨d,m,_,y,rfl,⟨_,x,n,seed,checked,block⟩,?_⟩
        constructor
        case right =>
          intro stop
          obtain ⟨lastRow,rfl⟩ := chain.final stop
          obtain ⟨same,target⟩ := noMoreRows (d := d) (rows := #[(test,yes)] ++ rows)
            (y := y) (u := want) (g := first) (us := ts) (z := post) ret
            (by cases o <;> exact loop) lastRow
          subst post want
          obtain ⟨v',out,checkedElse,_⟩ := bindRun finish
          first
          | exact ⟨_,_,_,.later rfl block checkedElse⟩
          | exact ⟨_,_,_,.early rfl rfl fallback⟩
          | subst rows
            have lt := List.mem_range.mp (index j rfl)
            simp at lt
            omega
        have head := afterGuard (d := d) (rows := #[(test,yes)] ++ rows) (tail := rows)
          (y := y) (u := want) (g := first) (us := ts) (z := post) ret
          (by cases o <;> exact loop) (by simpa using size)
        have keep : ts[0]? = some (some y) ∧ (∀ f, first = some f → LayoutEq y.ty f) := by
          apply head
          intro t eq
          cases eq <;> exact seedBlockLayout block
        obtain ⟨acc,_,_,rest⟩ := bindRun finish
        cases first
        all_goals
          obtain ⟨ty,_,wide,write⟩ := bindRun rest
          have widened := widenLayout wide
          obtain ⟨_,_,_,record⟩ := bindRun write
          have final : v.ty = ty := by
            split at record
            · obtain ⟨_,_,_,ret⟩ := bindRun record
              cases ret; rfl
            · cases record; rfl
          rw [final]
          intro st n
          refine Eq.trans ?_ (widened st n)
          first
          | exact joinedFirst keep.1 (keep.2 _ rfl) _ st n
          | obtain ⟨_,eq⟩ := firstOutput keep.1
            rw [eq]
            rfl

/-- A nonterminal fallback starts with a complete row. The seed’s
index is relative to the whole chain, including the outer row. -/
theorem IfFirst.nextRow {test yes other u hint y}
    (first : IfFirst d b w test yes other u hint y) (more : ¬ FinalElse other) :
    ∃ next arm rest sp rows sites last a,
      other = .mk (.if_ next arm (some rest)) sp ∧ IfChain rest rows sites last ∧
      IfSeed d b w (#[(test,yes)] ++ (#[(next,arm)] ++ rows)) last a hint ∧
      ∃ x m, (Check.exprAt d test (some .bool)).run a = .ok (x,u) ∧
        (Check.blockAt d yes hint).run u = .ok (y,m) := by
  obtain ⟨a,x,m,⟨_,_,_,chain,seed⟩,guard,block⟩ := first
  cases chain with
  | last stop => exact False.elim (more stop)
  | more tail => exact ⟨_,_,_,_,_,_,_,a,rfl,tail,seed,x,m,guard,block⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
