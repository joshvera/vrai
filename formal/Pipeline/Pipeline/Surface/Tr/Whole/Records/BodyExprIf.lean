import Pipeline.Surface.Tr.Whole.Records.BodyExprPairs
import Pipeline.Surface.Tr.Whole.Records.BodyExprRestores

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
    St → Prop where
  | direct {flag} (probe : (Check.needsContext (ifTail rows[0]!.2)).run b = .ok (flag,b))
      (skip : (w.isNone && flag) ≠ true) : IfSeed d b w rows last b
  | search {pick a}
      (probe : (Check.needsContext (ifTail rows[0]!.2)).run b = .ok (true,b))
      (infer : w = none)
      (choice : (ifIndex rows).run b = .ok (pick,b))
      (start : match pick with
        | some i => i < rows.size ∧ ∃ v, (Check.blockAt d rows[i]!.2 none).run b = .ok (v,a)
        | none => ∃ flag, (Check.needsContext (ifElse last)).run b = .ok (flag,b) ∧
            if flag then a = b else ∃ v, (Check.exprAt d (ifElse last) none).run b = .ok (v,a)) :
      IfSeed d b w rows last a

def IfPrefix (d : Nat) (b : St) (w : Option Check.Ty) (test : Expr)
    (yes : Block) (other : Expr) (a : St) : Prop :=
  ∃ rows nested last, IfChain other rows nested last ∧
    IfSeed d b w (#[(test,yes)] ++ rows) last a

theorem IfPrefix.preserves {a} (start : IfPrefix d b w test yes other a) :
    Preserves b a := by
  obtain ⟨_,_,_,_,seed⟩ := start
  cases seed with
  | direct => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | @search pick _ _ _ _ first =>
    cases pick with
    | some i =>
      obtain ⟨_,_,block⟩ := first
      exact blockPreserves block
    | none =>
      obtain ⟨flag,_,fallback⟩ := first
      cases flag with
      | true =>
        change a = b at fallback
        subst a
        exact ⟨rfl,rfl,rfl,rfl,rfl⟩
      | false =>
        obtain ⟨_,run⟩ := fallback
        exact exprPreserves run

set_option maxHeartbeats 800000 in
/-- Every successful value conditional checks its first guard in the
state left by the actual sibling probe. The first iteration of the
loop still checks the guard when the block itself is reused. -/
theorem valueChainRun
    (run : (Check.exprBodyAt (i+1) (.mk (.if_ test yes (some other)) sp) w).run b = .ok (v,z)) :
    ∃ d a x u, i = d+1 ∧ IfPrefix d b w test yes other a ∧
      (Check.exprAt d test (some .bool)).run a = .ok (x,u) := by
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
      clear run loop rest
      split at select
      case' isFalse skip =>
        have seed : IfPrefix d b w test yes other b := ⟨_,_,_,chain,.direct probe skip⟩
        obtain ⟨_,_,checks,_⟩ := bindRun select
      case' isTrue choose =>
        simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at choose
        obtain ⟨rfl,rfl⟩ := choose
        obtain ⟨pick,t,choice,body⟩ := bindRun select
        obtain ⟨same,index⟩ := contextIndexRun (fun i => ifTail (#[(test,yes)] ++ rows)[i]!.2) choice
        subst t
        cases pick
        case' some j =>
          obtain ⟨y,a,block,rest⟩ := bindRun body
          have seed : IfPrefix d b none test yes other a :=
            ⟨_,_,_,chain,.search probe rfl choice ⟨List.mem_range.mp (index j rfl),y,block⟩⟩
          obtain ⟨_,_,checks,_⟩ := bindRun rest
        case' none =>
          obtain ⟨flag,m,probeElse,rest⟩ := bindRun body
          cases contextProbe probeElse
          cases flag
          case' false =>
            obtain ⟨y,a,fallback,rest⟩ := bindRun rest
            have seed : IfPrefix d b none test yes other a :=
              ⟨_,_,_,chain,.search probe rfl choice ⟨false,probeElse,y,fallback⟩⟩
            obtain ⟨_,_,checks,_⟩ := bindRun rest
          case' true =>
            have seed : IfPrefix d b none test yes other b :=
              ⟨_,_,_,chain,.search probe rfl choice ⟨true,probeElse,rfl⟩⟩
            obtain ⟨_,_,checks,_⟩ := bindRun rest
      all_goals
        rw [Array.size_append,show #[(test,yes)].size = 1 from rfl,Nat.add_comm,
          List.range_succ_eq_map,List.forIn_cons] at checks
        obtain ⟨_,_,one,_⟩ := bindRun checks
        obtain ⟨x,m,checked,_⟩ := bindRun one
        rw [zero] at checked
        exact ⟨d,_,x,m,rfl,seed,checked⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
