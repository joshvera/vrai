import Pipeline.Surface.Tr.FragmentFusionCheck

/-! # Experimental F0019 / #248, one checker scope for both local sorts -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential
open IntLet (inScope write_under)
open CompareGuards (view)

variable {s : Schema} {h : Header} {ρ : DualTail.Context} {ss : List SStmt} {e : SExpr}
  {w f : Writes} {n id d : Nat} {p : Span} {st : St}
  {sc : List (String × Check.Ty × Check.Opaque)}

namespace DualTail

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

end DualTail

namespace Fusion
open DualTail (Live empty)

theorem Value.boolean (tree : Value ρ .flag e w n) (small : n ≤ 16) (loc : Syntax.Located p e)
    (live : Live ρ sc st) (ready : Ready s (view h) id st w.types) (fuel : 6 * 16 ≤ d)
    {want} (ctx : want = none ∨ want = some Check.Ty.bool) :
    (exprAt (d+3) e want).run (inScope sc st) =
      .ok ({ty := .bool},inScope sc (write id (headerKey (view h)) st w.types w.names)) := by
  cases tree with | flag a =>
  have slots : Lookup.Slots (access h ρ) s (view h) id (inScope sc st) w :=
    ⟨IntLet.under ready _,fun z _ => ⟨live .flag z.2,live.numbers z.2⟩⟩
  rw [← write_under]
  exact ((a.runs small loc).1 slots (by omega) ctx).1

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
      obtain ⟨_,tree⟩ := Value.numeric.mp init
      obtain ⟨_,_,run,_⟩ := (tree.trace.runs (by decide) l).1 (live.numbers.slots fresh.append.1)
        (d := d) (by omega) (.inl rfl)
      rw [write_under] at run
      exact visitAt_cons b run rest

end Fusion

namespace DualTail

theorem Value.boolean (tree : Value ρ .flag e w n) (small : n ≤ 16) (loc : Syntax.Located p e)
    (live : Live ρ sc st) (ready : Ready s (view h) id st w.types) (fuel : 6 * 16 ≤ d)
    {want} (ctx : want = none ∨ want = some Check.Ty.bool) :
    (exprAt (d+3) e want).run (inScope sc st) =
      .ok ({ty := .bool},inScope sc (write id (headerKey (view h)) st w.types w.names)) :=
  (Fusion.Value.lift tree).boolean small loc live ready fuel ctx

theorem Chain.visit {level : Nat} (ok : Chain (· ≤ 16) ρ ss e w)
    (loc : Syntax.SuffixAt level p ss e) (live : Live ρ sc st)
    (ready : Ready s (view h) id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey (view h)) st w.types w.names)) :=
  (Fusion.Chain.lift ok).visit loc live ready fuel

theorem Checked.visitDepth {level : Nat} (ok : Checked s (view h) ss e w)
    (loc : Syntax.SuffixAt level p ss e) (live : Scope.Live (view h) id [] sc st)
    (ready : Ready s (view h) id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey (view h)) st w.types w.names)) := by
  cases ok with
  | previous old => exact old.visitDepth loc live ready fuel
  | mixed chain => exact chain.visit loc (by simp [Live,empty]) ready fuel

end DualTail

namespace Fusion
open DualTail (empty Live)

theorem Checked.visitDepth {level : Nat} (ok : Checked s (view h) ss e w)
    (loc : Syntax.SuffixAt level p ss e) (live : Scope.Live (view h) id [] sc st)
    (ready : Ready s (view h) id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey (view h)) st w.types w.names)) := by
  cases ok with
  | previous old => exact old.visitDepth loc live ready fuel
  | mixed chain => exact chain.visit loc (by simp [Live,empty]) ready fuel

end Fusion

end Pipeline.Surface.Tr.Fragment
