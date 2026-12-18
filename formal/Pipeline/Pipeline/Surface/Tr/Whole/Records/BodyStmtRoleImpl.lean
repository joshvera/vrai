import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleStruct

/-! F0019, #440. An impl lookup can check type patterns, register
method signatures and queue bodies before a call checks its arguments. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory (bindResult)
open BodyHistory.Pass (inUnitEffect uncatch)
open BodyHistory.RecordingFrame BodyHistory.Slots

variable {c : Cx} {sp : Span} {k : Focus} {u d n : Nat}

private theorem localKey {name} : SiteWalk c sp k (Check.inUnit u (Check.q name)) := by
  intro _ _ _ run
  obtain ⟨_,read,rfl⟩ := inUnitEffect run
  cases read
  exact .refl _

/-- Every subpattern is a paired type argument of the same impl.
A non-parametric pattern checks its type under the bindings collected
so far, in the impl's unit. -/
theorem Bounds.matchHead {p names t sub} (work : Bounds c sp k n)
    (support : Tables (site c sp) c.st) (limit : n ≤ checkDepth+3) (lt : d+1 < n)
    (src : Good (quiet k.key u) p) (away : Good ((site c sp).home u) p) :
    SiteWalk c sp k (Check.matchPatAt d u names p t sub) := by
  induction d generalizing p t sub with
  | zero => rw [Check.matchPatAt.eq_def]; exact atSite (Walks.failure _)
  | succ d ih =>
    have fallback : SiteWalk c sp k (Check.inDeclaration u sub (Check.tyAt d p)) :=
      SiteWalk.declaration (work.type support (by omega) (by omega) src away)
    rw [Check.matchPatAt.eq_def]
    dsimp only
    split
    · split
      · split
        · split <;> exact SiteWalk.ret _
        split
        · split
          case' h_5 =>
            apply SiteWalk.read
            intro _ _
            split
            case' h_1 =>
              apply SiteWalk.bind localKey
              intro _
          all_goals
            apply SiteWalk.bind (SiteWalk.ret _)
            intro parts
            split
            · split
              · exact SiteWalk.ret _
              apply SiteWalk.bind
              · apply SiteWalk.loop
                rintro ⟨pat,part⟩ mem acc
                have pos := (List.of_mem_zip mem).1
                apply SiteWalk.bind (ih (by omega) (src.tpath _ pos) (away.tpath _ pos))
                intro _
                split <;> exact SiteWalk.ret _
              intro _
              split <;> exact SiteWalk.ret _
            · exact SiteWalk.ret _
        · exact fallback.bind fun _ => SiteWalk.ret _
      · exact fallback.bind fun _ => SiteWalk.ret _
    · exact fallback.bind fun _ => SiteWalk.ret _

private theorem selfScope {α : Type} {f : M α} {t} (body : SiteWalk c sp k f) :
    SiteWalk c sp k (Check.withSelfTy t f) := by
  intro b x z run
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,inside,last⟩ := bindResult run
  cases last
  have step := body (uncatch inside (fun _ => ⟨_,rfl⟩))
  have edit (s : St) (val) : Carries (policy c sp) (Ready c k) s {s with selfTy? := val} :=
    fun src => ⟨src.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      unchanged (f := modify (fun a => { a with selfTy? := val })) (y := ()) rfl rfl⟩
  exact (edit b t).trans (step.trans (edit _ b.selfTy?))

/-- A generated header installs a function or action. Registered
formula bodies and all source tables backing the observer survive. -/
theorem Bounds.header {f : _root_.Surface.FnItem} {key owner} (work : Bounds c sp k n)
    (support : Tables (site c sp) c.st) (limit : n ≤ checkDepth+3) (lt : d+1 < n)
    (params : Good (quiet k.key u) f.params) (ret : Good (quiet k.key u) f.ret)
    (sites : Good ((site c sp).home u) f.params) (last : Good ((site c sp).home u) f.ret) :
    SiteWalk c sp (quiet k.key u) (Check.declareMonoAt d key owner f) := by
  cases d with
  | zero => rw [Check.declareMonoAt.eq_def]; exact atSite (Walks.failure _)
  | succ i =>
    rw [Check.declareMonoAt.eq_def]
    dsimp only
    split
    all_goals
      apply SiteWalk.bind
      · apply SiteWalk.loop
        rintro ⟨_,t,_⟩ mem _
        apply SiteWalk.bind (work.type (i := i) (t := t) support (by omega) (by omega)
          (params _ mem) (sites _ mem))
        intro _; exact SiteWalk.ret _
      intro ps
      apply SiteWalk.bind (work.type support (by omega) (by omega) ret last)
      intro result
      apply SiteWalk.read
      intro _ _
      intro s x z run active
      refine ⟨?_,unchanged run (by cases run; rfl)⟩
      cases run
      have hs := active.1.sources
      have known : Good (quiet k.key) s.callables := by
        intro name value hit
        cases value with
        | formula => exact hs.calls _ _ _ _ hit
        | _ => trivial
      refine ⟨⟨⟨hs.names,hs.consts,hs.structs,hs.types,hs.impls,hs.builtin,hs.model,hs.specs,
        registeredBodies (Good.insert known ?_),hs.files,hs.used⟩,active.1.mode⟩,?_⟩
      · cases f.kind <;> trivial
      · intro pos ok
        have q := active.2 pos ok
        refine ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,
          Good.insert q.calls ?_,q.files⟩
        cases f.kind <;> trivial

theorem Bounds.stamp {imp : _root_.Surface.ImplItem} {owner sub} (work : Bounds c sp k n)
    (support : Tables (site c sp) c.st) (limit : n ≤ checkDepth+3) (lt : d < n)
    (src : SignatureSupport (quiet k.key u) imp) (away : Good ((site c sp).home u) imp) :
    SiteWalk c sp k (Check.stampImplAt d u imp owner sub) := by
  cases d with
  | zero => rw [Check.stampImplAt.eq_def]; exact atSite (Walks.failure _)
  | succ d =>
    rw [Check.stampImplAt.eq_def]
    apply SiteWalk.bind (atSite (Walks.fromEmpty fun _ => Prefix.showTy _))
    intro _
    apply SiteWalk.declaration
    apply selfScope
    apply SiteWalk.bind
    · apply SiteWalk.loop
      intro f mem _
      apply SiteWalk.read
      intro _ _
      split
      · intro _ _ _ run; contradiction
      obtain ⟨params,ret⟩ := src.2 f mem
      obtain ⟨sites,last,_⟩ := away.2 f mem
      apply SiteWalk.bind (work.header (d := d) support limit lt params ret sites last)
      intro _
      apply SiteWalk.bind
      · intro _ _ _ run active
        refine ⟨?_,unchanged run (by cases run; rfl)⟩
        cases run
        exact active.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      intro _; exact SiteWalk.ret _
    intro _; exact SiteWalk.ret _

/-- An instance hit stops before the impl loop. On a miss obtain both
supports from the very same row before checking its head and methods. -/
theorem Bounds.ensure {id} (work : Bounds c sp k n) (support : Tables (site c sp) c.st)
    (limit : n ≤ checkDepth+3) (lt : d < n) : SiteWalk c sp k (Check.ensureMonoAt d id) := by
  cases d with
  | zero => rw [Check.ensureMonoAt.eq_def]; exact atSite (Walks.failure _)
  | succ i =>
    rw [Check.ensureMonoAt.eq_def]
    apply SiteWalk.read
    intro _ _
    split
    · exact SiteWalk.ret _
    apply SiteWalk.bind
    · intro _ _ _ run active
      refine ⟨?_,unchanged run (by cases run; rfl)⟩
      cases run
      exact active.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    intro _
    apply SiteWalk.read
    intro _ _
    split
    case h_2 => exact SiteWalk.ret _
    apply SiteWalk.read
    intro b live
    split
    case h_2 => exact SiteWalk.ret _
    rename_i impls found
    apply SiteWalk.bind
    · apply SiteWalk.loop
      rintro ⟨u,imp⟩ mem _
      have src := live.1.sources.impls _ _ found _ mem
      have away : Good ((site c sp).home u) imp := (live.2 sp support).impls _ _ found _ mem
      dsimp only
      split
      · exact SiteWalk.ret _
      apply SiteWalk.bind
      · apply SiteWalk.loop
        rintro ⟨p,t⟩ pos acc
        split
        · have hit := (List.of_mem_zip pos).1
          apply SiteWalk.bind (work.matchHead (d := i) support limit lt (src.1 _ hit) (away.1 _ hit))
          intro _; exact SiteWalk.ret _
        · exact SiteWalk.ret _
      intro _
      split
      · split
        · exact SiteWalk.ret _
        apply SiteWalk.bind (work.stamp support limit (by omega) src away)
        intro _; exact SiteWalk.ret _
      · exact SiteWalk.ret _
    intro _; exact SiteWalk.ret _

/-- Builtin lookup synthesizes a type path around the impl arguments.
Its first matching candidate can also register a method signature. -/
theorem Bounds.pureMethod {t name} (work : Bounds c sp k n) (support : Tables (site c sp) c.st)
    (limit : n ≤ checkDepth+3) (lt : d < n) : SiteWalk c sp k (Check.pureMethodAt d t name) := by
  cases d with
  | zero => rw [Check.pureMethodAt.eq_def]; exact atSite (Walks.failure _)
  | succ i =>
    rw [Check.pureMethodAt.eq_def]
    dsimp only
    apply SiteWalk.bind (atSite (Walks.fromEmpty fun _ => Prefix.showTy _))
    intro _
    apply SiteWalk.read
    intro _ _
    split
    · exact SiteWalk.ret _
    apply SiteWalk.read
    intro b live
    apply SiteWalk.bind
    · apply SiteWalk.loop
      rintro ⟨u,imp⟩ mem _
      have src := live.1.sources.builtin _ mem
      have away : Good ((site c sp).home u) imp := (live.2 sp support).builtin _ mem
      dsimp only
      split
      case isFalse => exact SiteWalk.ret _
      apply SiteWalk.bind (work.matchHead (d := i) support limit lt
        (AllowedAt.head src.1) (AllowedAt.head away.1))
      intro _
      split
      · split
        · exact SiteWalk.ret _
        apply SiteWalk.bind (work.stamp support limit (by omega) src away)
        intro _; exact SiteWalk.ret _
      · exact SiteWalk.ret _
    intro _
    split <;> exact SiteWalk.ret _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
