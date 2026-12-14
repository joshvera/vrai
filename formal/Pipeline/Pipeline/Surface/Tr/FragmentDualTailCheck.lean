import Pipeline.Surface.Tr.FragmentDualTail

/-! # Experimental F0019 / #248, one checker scope for both local sorts -/

namespace Pipeline.Surface.Tr.Fragment.DualTail
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential
open IntLet (inScope write_under)
open CompareGuards (view)

variable {s : Schema} {h : Header} {ρ : Context} {ss : List SStmt} {e : SExpr}
  {w : Writes} {n id d : Nat} {p : Span} {st : St}
  {sc : List (String × Check.Ty × Check.Opaque)}

def checkTy : Kind → Check.Ty
  | .num => .int
  | .flag => .bool

def Live (ρ : Context) (sc : List (String × Check.Ty × Check.Opaque)) (st : St) :=
  ∀ k, ∀ y ∈ ρ k, ((inScope sc st).body.scopes.findSome? fun scope => scope.lookup y) =
    some (checkTy k,.none)

theorem Live.push (live : Live ρ sc st) (x : String) (k : Kind) (key ps names) :
    Live (push ρ x k) ((x,checkTy k,.none) :: sc) (write id key st ps names) := by
  intro j y hit
  unfold inScope write
  rw [(frame _ _ _ _).2.2.2.2,(local_frame _ _ _).2.2.1]
  rcases push_hit hit with ⟨rfl,rfl⟩ | ⟨ne,mem⟩
  · simp
  · simp only [List.findSome?_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    exact live j y mem

theorem Live.numbers (live : Live ρ sc st) : Scope.Live (view h) id (ρ .num) sc st :=
  fun x => ⟨live .num x,fun _ bad => by contradiction⟩

theorem Value.boolean (tree : Value ρ .flag e w n) (small : n ≤ 16) (loc : Syntax.Located p e)
    (live : Live ρ sc st) (ready : Ready s (view h) id st w.types) (fuel : 6 * 16 ≤ d)
    {want} (ctx : want = none ∨ want = some Check.Ty.bool) :
    (exprAt (d+3) e want).run (inScope sc st) =
      .ok ({ty := .bool},inScope sc (write id (headerKey (view h)) st w.types w.names)) := by
  cases tree with
  | flag a => exact a.run small (live .flag) ready fuel ctx
  | test a =>
    have run := (((DualTail.test a).runs small loc).1 (live.numbers.slots ready) (d := d) (by omega) ctx).1
    rw [write_under] at run
    exact run

theorem Chain.visit {level : Nat} (ok : Chain (· ≤ 16) ρ ss e w)
    (loc : Syntax.SuffixAt level p ss e) (live : Live ρ sc st)
    (ready : Ready s (view h) id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey (view h)) st w.types w.names)) := by
  induction ok generalizing st sc p with
  | done tail small =>
    have run := tail.boolean small loc.nil live ready fuel (.inr rfl)
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ρ k ss e u v n init small _ ih =>
    obtain ⟨l,_,_,_,r⟩ := binding_at (b := b) loc
    have fresh : Ready s (view h) id st (v.types ++ u.types) := ready
    obtain ⟨out,rest⟩ := ih r (live.push _ _ _ _ _) ((fresh.locals u.names).append.2)
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    cases k with
    | flag => exact FlagTail.visitFlag b (init.boolean small l live fresh.append.1 fuel (.inl rfl)) rest
    | num =>
      cases init with | num tree =>
      obtain ⟨_,_,run,_⟩ := ((number tree).runs l).1 (live.numbers.slots fresh.append.1)
        (d := d) (by omega) (.inl rfl)
      rw [write_under] at run
      exact visitAt_cons b run rest

theorem Checked.visitDepth {level : Nat} (ok : Checked s (view h) ss e w)
    (loc : Syntax.SuffixAt level p ss e) (live : Scope.Live (view h) id [] sc st)
    (ready : Ready s (view h) id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey (view h)) st w.types w.names)) := by
  cases ok with
  | previous old => exact old.visitDepth loc live ready fuel
  | mixed chain => exact chain.visit loc (by simp [Live,empty]) ready fuel

end Pipeline.Surface.Tr.Fragment.DualTail
