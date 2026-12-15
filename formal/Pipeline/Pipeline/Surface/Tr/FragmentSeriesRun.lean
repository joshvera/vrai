import Pipeline.Surface.Tr.FragmentSeriesGuard

/-! # Experimental F0019 / #248, one mixed scope around arbitrary integer scans -/

namespace Pipeline.Surface.Tr.Fragment.Series
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential TypedTLA CoveredBody
open CompareGuards (view)
open DualTail (Context Live push empty)
open IntLet (inScope write_under)
open Scope (Seen)

variable {s : Schema} {h : Header} {ρ : Context} {ss : List SStmt} {e : SExpr} {a : Info}
  {p outer : Span} {st : St} {id d : Nat} {sc : List (String × Check.Ty × Check.Opaque)}
  {Γ : TyEnv} {cx : Cx}

theorem Result.run (ok : Result ρ e a) (loc : Syntax.Located p e)
    (live : Live ρ sc st) (ready : Ready s (view h) id st a.marks.types) (fuel : 6 * a.height ≤ d) :
    (exprAt (d+3) e (some .bool)).run (inScope sc st) =
      .ok ({ty := .bool},inScope sc (write id (headerKey (view h)) st a.marks.types a.marks.names)) := by
  have slots : Lookup.Slots (Fusion.access h ρ) s (view h) id (inScope sc st) a.marks :=
    ⟨IntLet.under ready _,fun z _ => ⟨live .flag z.2,live.numbers z.2⟩⟩
  rw [← write_under]
  cases ok with | @conj x _ l r u v root sp hit left right =>
  obtain ⟨path,cmp⟩ := operands loc
  have lhs : BoolTail.ByLookup.Flat s (view h) (Fusion.access h ρ) x.name (flag x) 1 := ((Fusion.Formula.path x hit).runs (s := s) (h := h) (by decide) path).2
  have rhs : BoolTail.ByLookup.Direct s (view h) (Fusion.access h ρ) (.mk (.binary .lt l r) sp)
      (test sp l r u v).marks (test sp l r u v).height := by
    exact (Fusion.groupedPair (ρ := ρ) sp (.inl rfl) left.trace right.trace cmp).1
  exact ((BoolTail.ByLookup.conjunction root lhs rhs).1 slots fuel (.inr rfl)).1

theorem Spine.visit (ok : Spine 16 Result ρ ss e a)
    {level} (loc : Syntax.SuffixAt level p ss e) (live : Live ρ sc st)
    (ready : Ready s (view h) id st a.marks.types) (fuel : 6 * a.height ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey (view h)) st a.marks.types a.marks.names)) := by
  induction ok generalizing st sc p with
  | done tail =>
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,tail.run loc.nil live ready fuel]
    rfl
  | @step b ρ ss e u v init _ ih =>
    obtain ⟨l,_,_,_,r⟩ := binding_at (b := b) loc
    have fresh : Ready s (view h) id st (v.marks.types ++ u.marks.types) := ready
    simp only [cons] at fuel
    obtain ⟨out,rest⟩ := ih r (live.push _ .num _ _ _) ((fresh.locals u.marks.names).append.2) (by omega)
    obtain ⟨_,_,run,_⟩ := ((init.trace (s := s) (h := view h)).runs (by decide) l).1
      (live.numbers.slots fresh.append.1) (d := d) (by omega) (.inl rfl)
    rw [write_under] at run
    refine ⟨out,?_⟩
    simp only [cons,Writes.thenWrite,write_append]
    exact visitAt_cons b run rest

theorem Result.translate (ok : Result ρ e a) (env : DualTail.Env h ρ Γ cx)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (loc : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx a.marks) (fuel : Nat) (depth : 3 * a.height ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, tr fuel .empty Γ cx e = .ok ⟨.bool,t⟩ := by
  cases ok with | @conj x _ l r u v root sp hit left right =>
  simp only [both,test] at depth
  obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
  obtain ⟨path,cmp⟩ := operands loc
  obtain ⟨sl,sr⟩ := saved.tail.seq
  obtain ⟨i,lhs⟩ := (FlagTail.Use.path x hit).translate (env.locals .flag) plain sl d (by omega)
  obtain ⟨j,rhs⟩ := (Grouped.Test.compare sp (.inl rfl) left.trace right.trace).translate
    env.numbers plain scalar cmp safe sr d (by omega)
  refine ⟨Tm.and i j,?_⟩
  rw [tr,plain.want]
  change trBinary (d+2) .empty Γ cx .and x.name (.mk (.binary .lt l r) sp) = _
  rw [trBinary]
  simp only [safe _ (within path),safe _ (within cmp),BoolTail.atBool lhs,BoolTail.atBool rhs]
  rfl

theorem Spine.translate (ok : Spine 16 Result ρ ss e a)
    (env : DualTail.Env h ρ Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    {level} (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx a.marks)
    (fuel : Nat) (depth : 3 * a.height + 1 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | done tail =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,run⟩ := tail.translate env plain scalar (raiseLoc sub loc.nil) safe saved d (by omega)
    refine ⟨t,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b init _ ih =>
    simp only [cons] at depth
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,inside,_,r⟩ := binding_at (b := b) loc
    obtain ⟨i,run⟩ := init.trace.translate env.numbers plain scalar (raiseLoc sub l) safe
      (.inl saved.seq.1) d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text .num) plain scalar (sub.trans inside) r safe
      saved.seq.2 (d+1) (by omega)
    simp only [DualTail.target] at tail
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl

end Pipeline.Surface.Tr.Fragment.Series
