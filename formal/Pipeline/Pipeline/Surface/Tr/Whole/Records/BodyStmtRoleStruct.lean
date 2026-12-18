import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleArms

/-! F0019, #440. Pattern observations in explicit fields, shorthand
reads, type arguments and the optional base of a struct update. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
open _root_.Surface
open BodyHistory.RecordingFrame BodyHistory.Slots
open BodyExpr.Lexical (Keeps)

variable {c : Cx} {sp loc : Span} {k : Focus} {d n u : Nat} {w : Option Check.Ty}

/-- A shorthand field enters the same path check as a standalone
reference, without the surrounding expression wrappers. -/
theorem Bounds.readPath {p} (work : Bounds c sp k n) (support : Tables (site c sp) c.st)
    (limit : n ≤ checkDepth) (lt : d < n) : SiteWalk c sp k (Check.pathExprAt d p w) := by
  cases d with
  | zero => rw [Check.pathExprAt.eq_def]; exact atSite (Walks.failure _)
  | succ m =>
    apply reference SiteWalk.note
    · intro key pos
      cases m with
      | zero => rw [Check.constTyAt.eq_def]; exact atSite (Walks.failure _)
      | succ i =>
        apply constantType support
        exact fun _ _ good sites => work.type support (by omega) (by omega) good sites
    · have targets := work.targets support (by omega)
      exact atSite ((targets.intervals support limit).resolve support limit m (by omega) p w)

/-- Arguments use the caller's unit. A new instance checks its fields
or payloads in the declaration unit. -/
theorem Bounds.instantiate {args key} (work : Bounds c sp k n)
    (support : Tables (site c sp) c.st) (limit : n ≤ checkDepth) (lt : d+1 < n)
    (src : Good k args) (away : Good ((site c sp).home k.mode.cur) args) :
    SiteWalk c sp k (Check.instGenericAt d key args loc) := by
  cases d with
  | zero => rw [Check.instGenericAt.eq_def]; exact atSite (Walks.failure _)
  | succ m =>
    have below (i) (small : i ≤ m) (home) : AtHome c sp k i home :=
      fun _ good apart => work.type support (by omega) (by omega) good apart
    apply genericAt (fun _ good apart => work.type (mode := k.mode) support (by omega) (by omega) good apart) _ src away
    intro tys
    cases m with
    | zero => rw [Check.instTysAt.eq_def]; exact atSite (Walks.failure _)
    | succ i => exact instanceAt support (below i (Nat.le_succ _))

/-- Both field loops follow the supplied list. Only the struct branch
checks a spread and it checks it after the fields. A constructor
rejects a spread before entering the field loop. -/
theorem structSteps {p : _root_.Surface.Path} {ts fields base}
    (work : Bounds c sp k (d+2)) (support : Tables (site c sp) c.st) (limit : d+2 ≤ checkDepth)
    (args : ts ≠ [] → ∀ key, SiteWalk c sp k (Check.instGenericAt d key ts p.span))
    (values : ∀ f e, (f,some e) ∈ fields → ∀ t, SiteWalk c sp k (Check.exprAt d e (some t)))
    (spread : ∀ e, base = some e → ∀ id,
      SiteWalk c sp k (Check.exprAt d e (some (.def_ id)))) :
    SiteWalk c sp k (Check.structExprAt (d+1) p ts fields base w loc) := by
  rw [Check.structExprAt.eq_def]
  dsimp -zeta only
  extract_lets expr path resolve field selfName given ctor literal lookup
  have row : ∀ x ∈ fields, ∀ ty, SiteWalk c sp k (field x.1 x.2 ty) := by
    rintro ⟨name,value⟩ mem ty
    cases value with
    | some e => exact values name e mem ty
    | none =>
      apply SiteWalk.bind (work.readPath support limit (by omega))
      intro _
      apply SiteWalk.bind (atSite (Walks.expectTy _ _ _))
      intro _; exact SiteWalk.ret _
  have fallback : SiteWalk c sp k (ctor ()) := by
    unfold ctor
    have targets := work.targets support (by omega)
    apply SiteWalk.bind (atSite ((targets.intervals support limit).resolve support limit d (by omega) _ _))
    intro _
    split
    case h_2 => exact atSite (Walks.failure _)
    dsimp only
    split
    · intro _ _ _ run; contradiction
    apply SiteWalk.bind (atSite (Walks.fromEmpty fun _ => Prefix.variantCtors _))
    intro _
    apply SiteWalk.bind
    · apply SiteWalk.loop
      intro x mem acc
      split
      · split
        · intro _ _ _ run; contradiction
        apply SiteWalk.bind (row _ mem _)
        intro _; exact SiteWalk.ret _
      · intro _ _ _ run; contradiction
    intro _
    split
    · intro _ _ _ run; contradiction
    apply SiteWalk.bind (SiteWalk.note _ _)
    intro _; exact SiteWalk.ret _
  have resolved : ∀ x, SiteWalk c sp k (literal x) := by
    intro x
    unfold literal
    split
    case h_2 => exact fallback
    apply SiteWalk.bind (atSite (Walks.fromEmpty fun _ => Prefix.defOf _))
    intro _
    split
    case h_2 => exact fallback
    apply SiteWalk.bind
    · apply SiteWalk.loop
      intro x mem acc
      dsimp only
      split
      · split
        · intro _ _ _ run; contradiction
        apply SiteWalk.bind (row _ mem _)
        intro _; exact SiteWalk.ret _
      · unfold Check.derivedField
        apply atSite
        apply Walks.fromEmpty
        intro start
        recording_pattern
    intro _
    split
    · apply SiteWalk.bind (spread _ rfl _)
      intro _; exact SiteWalk.ret _
    · dsimp only
      split
      · intro _ _ _ run; contradiction
      · exact SiteWalk.ret _
  have named : ∀ x, SiteWalk c sp k (lookup x) := by
    intro x start v z run
    suffices keep : Keeps (Carries (policy c sp) (Ready c k) start) (lookup x) by
      exact keep (.refl _) run
    have dst := fun i => extend (b := start) (resolved i)
    unfold lookup Check.scopedPath
    by_cases empty : ts = []
    · simp only [empty,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      walk_type_path
    · have inst := fun key => extend (b := start) (args empty key)
      walk_type_path
  clear_value selfName
  intro start v z run
  have enter := fun i => extend (b := start) (named i)
  refine (show Keeps (Carries (policy c sp) (Ready c k) start) _ from ?_) (.refl _) run
  walk_type_path

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
