import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleAlias

/-! F0019, #440. Dispatch a supported type path or trait in an alias.
Follow both local and qualified names back into the alias loop at the
decreased checker depth. Built-in arguments use their own source sites. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory (bindRun)
open BodyHistory.RecordingFrame BodyHistory.Slots

variable {c : Cx} {sp : Span} {k : Focus} {i d home : Nat} {b : St}

/-- A local name uses one more checker step than an already qualified key. -/
theorem byName {name : Ident}
    (key : ∀ j, j < i → ∀ x nm, SiteWalk c sp k (Check.typeNamedAt j x nm)) :
    SiteWalk c sp k (Check.namedTypeAt i name) := by
  intro b t z run
  cases i with
  | zero => rw [Check.namedTypeAt.eq_def] at run; contradiction
  | succ j =>
    rw [Check.namedTypeAt.eq_def] at run
    obtain ⟨_,_,read,check⟩ := bindRun run
    cases read
    exact key j (Nat.lt_succ_self _) _ _ check

/-- Result may allocate a variant row after printing both argument
types. Neither the cache hit nor the allocation touches pattern roles. -/
theorem result (x y : Check.Ty) : SiteWalk c sp k (Check.resultTy x y) := by
  intro b t z run
  simp only [Check.resultTy,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact .refl _
  obtain ⟨_,_,l,rest⟩ := bindRun run
  obtain ⟨_,_,r,last⟩ := bindRun rest
  have display (t : Check.Ty) : SiteWalk c sp k (Check.showTy t) :=
    atSite (Walks.fromEmpty fun _ => Prefix.showTy t)
  refine (display x l).trans ((display y r).trans ?_)
  intro start
  refine ⟨?_,unchanged last (by cases last; rfl)⟩
  cases last
  refine ⟨⟨start.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,start.1.mode⟩,?_⟩
  intro pos h
  have q := start.2 pos h
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩

private theorem extend {α : Type} {f : M α} (walk : SiteWalk c sp k f) :
    BodyExpr.Lexical.Keeps (Carries (policy c sp) (Ready c k) b) f := by
  intro a pre x z run
  exact pre.trans (walk run)

theorem trait {p args loc}
    (named : ∀ nm, SiteWalk c sp k (Check.namedTypeAt i nm)) :
    SiteWalk c sp k (Check.tyAt (i+1) (.mk (.anyTrait p args) loc)) := by
  intro b x z run
  rw [Check.tyAt.eq_def] at run
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · exact named _ run
    · contradiction
  · contradiction

set_option maxHeartbeats 650000 in
theorem path {p args loc}
    (next : ∀ t : _root_.Surface.TypeExpr, Good k t → Good ((site c sp).home home) t →
      SiteWalk c sp k (Check.tyAt i t))
    (named : ∀ nm, SiteWalk c sp k (Check.namedTypeAt i nm))
    (resolved : ∀ key nm, SiteWalk c sp k (Check.typeNamedAt i key nm))
    (inst : ∀ key, SiteWalk c sp k (Check.instGenericAt i key args loc))
    (items : Good k args) (sites : Good ((site c sp).home home) args) :
    SiteWalk c sp k (Check.tyAt (i+1) (.mk (.path p args) loc)) := by
  intro start x z run
  suffices keep : BodyExpr.Lexical.Keeps (Carries (policy c sp) (Ready c k) start)
      (Check.tyAt (i+1) (.mk (.path p args) loc)) by
    exact keep (.refl _) run
  rw [Check.tyAt.eq_def]
  dsimp -zeta only
  let pre := Carries (policy c sp) (Ready c k) start
  have head : BodyExpr.Lexical.Keeps pre (Check.tyAt i args.head!) :=
    extend (next _ (Good.headBang items Good.emptyTy) (Good.headBang sites Good.emptyTy))
  have index : ∀ j : Nat, BodyExpr.Lexical.Keeps pre (Check.tyAt i args[j]!) :=
    fun _ => extend (next _ (Good.bang items Good.emptyTy) (Good.bang sites Good.emptyTy))
  have pair := fun x y => extend (b := start) (result (c := c) (sp := sp) (k := k) x y)
  have qual : BodyExpr.Lexical.Keeps pre (Check.qualify p) := by
    unfold Check.qualify Check.scopedPath
    walk_type_path
  have scope : BodyExpr.Lexical.Keeps pre (Check.scopedPath p) := by
    intro a input y t h; cases h; exact input
  have localName := fun nm => extend (b := start) (named nm)
  have globalName := fun key nm => extend (b := start) (resolved key nm)
  have generic := fun key => extend (b := start) (inst key)
  walk_type_path

/-- Local and atom hits only note resolution. A constant may first
check its declared type, and constructor resolution can follow an alias. -/
theorem reference {p w}
    (name : ∀ pos r, SiteWalk c sp k (Check.noteRes pos r))
    (constant : ∀ key pos, SiteWalk c sp k (Check.constTyAt i key pos))
    (resolve : SiteWalk c sp k (Check.resolveCtorAt i p w)) :
    SiteWalk c sp k (Check.pathExprAt (i+1) p w) := by
  intro start x z run
  suffices keep : BodyExpr.Lexical.Keeps (Carries (policy c sp) (Ready c k) start)
      (Check.pathExprAt (i+1) p w) by
    exact keep (.refl _) run
  let pre := Carries (policy c sp) (Ready c k) start
  have qual : BodyExpr.Lexical.Keeps pre (Check.qualify p) :=
    extend (atSite (Walks.fromEmpty fun _ => Prefix.qualify p))
  have variants : ∀ t, BodyExpr.Lexical.Keeps pre (Check.variantCtors t) :=
    fun t => extend (atSite (Walks.fromEmpty fun _ => Prefix.variantCtors t))
  have note := fun pos r => extend (b := start) (name pos r)
  have con := fun key pos => extend (b := start) (constant key pos)
  have ctor := extend (b := start) resolve
  rw [Check.pathExprAt.eq_def]
  dsimp only
  unfold Check.scopedPath Check.usedCtor Check.lookup
  walk_type_path

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
