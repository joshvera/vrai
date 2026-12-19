import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleMethod

/-! F0019, #440. Action probes in value calls check receivers before
dispatch and only visit positional arguments on a hit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
open _root_.Surface
open BodyHistory.RecordingFrame BodyHistory.Slots
open BodyExpr.Lexical (Keeps)

variable {c : Cx} {sp loc : Span} {k : Focus} {d u : Nat}
  {e callee : SExpr} {args : List _root_.Surface.Arg} {w : Option Check.Ty}

def ProbeInputs (c : Cx) (sp : Span) (k : Focus) (d : Nat)
    (recv arg : SExpr → Option Check.Ty → Prop) (e : SExpr) : Prop :=
  match e.k with
  | .method x _ xs => recv x none ∧ Arguments arg xs
  | .call (.mk (.path _) _) xs => Arguments arg xs
  | .call (.mk (.genericPath _ ts (some _)) pos) xs =>
      (∀ key, SiteWalk c sp k (Check.instGenericAt (d-1) key ts pos)) ∧ Arguments arg xs
  | _ => True

theorem probeSteps (work : Bounds c sp k (d+2)) (support : Tables (site c sp) c.st)
    (limit : d+2 ≤ checkDepth)
    (inputs : ProbeInputs c sp k d (fun x hint => SiteWalk c sp k (Check.exprAt (d-1) x hint))
      (fun x hint => SiteWalk c sp k (Check.exprAt (d-2) x hint)) e) :
    SiteWalk c sp k (Check.actionCallAt d e) := by
  cases d with
  | zero => rw [Check.actionCallAt.eq_def]; exact atSite (Walks.failure _)
  | succ i =>
    intro start out z run
    let pre := Carries (policy c sp) (Ready c k) start
    suffices keep : Keeps pre (Check.actionCallAt (i+1) e) by
      exact keep (.refl _) run
    have mono := fun id => extend (b := start)
      (work.ensure (d := i) (id := id) support (by omega) (by omega))
    have note := fun pos res => extend (c := c) (sp := sp) (k := k) (b := start) (SiteWalk.note pos res)
    have owner : ∀ t, Keeps pre (Check.defKey?At i t) :=
      fun _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.defKey?At _ _))
    have key : ∀ dn name v, Keeps pre (Check.methodKey dn name v) :=
      fun _ _ _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.methodKey _ _ _))
    have qual : ∀ p, Keeps pre (Check.qualify p) :=
      fun _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.qualify _))
    have decl : ∀ id, Keeps pre (Check.defOf id) :=
      fun _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.defOf _))
    rw [Check.actionCallAt.eq_def]
    dsimp only
    unfold ProbeInputs at inputs
    split
    · rename_i a m as shape
      rw [shape] at inputs
      have receiver := extend (b := start) inputs.1
      have check := fun ps name pos => extend (b := start) (arguments (d := i) inputs.2 ps name pos)
      walk_type_path
    · rename_i p pos as shape
      rw [shape] at inputs
      have check := fun ps name pos => extend (b := start) (arguments (d := i) inputs ps name pos)
      walk_type_path
    · rename_i p ts member pos as shape
      rw [shape] at inputs
      have inst := fun key => extend (b := start) (inputs.1 key)
      have check := fun ps name pos => extend (b := start) (arguments (d := i) inputs.2 ps name pos)
      walk_type_path
    · exact BodyExpr.Lexical.ret

def CallInputs (c : Cx) (sp : Span) (k : Focus) (d : Nat)
    (direct arg recv actual : SExpr → Option Check.Ty → Prop)
    (callee : SExpr) (args : List _root_.Surface.Arg) : Prop :=
  (∀ p ts mem, callee.k = .genericPath p ts (some mem) →
    ∀ key, SiteWalk c sp k (Check.instGenericAt d key ts callee.sp)) ∧
  Arguments arg args ∧
  ∀ label x, .mk label x ∈ args →
    (∀ hint, direct x hint) ∧ ProbeInputs c sp k d recv actual x

/-- The callee itself has no expression stamp. A generic path can
instantiate the owner before checking its arguments. Action probes
take a distinct route through the receiver and argument checks. -/
theorem callSteps (work : Bounds c sp k (d+2)) (support : Tables (site c sp) c.st)
    (limit : d+2 ≤ checkDepth)
    (inputs : CallInputs c sp k d (fun e w => SiteWalk c sp k (Check.exprAt d e w))
      (fun e w => SiteWalk c sp k (Check.exprAt (d-1) e w))
      (fun e w => SiteWalk c sp k (Check.exprAt (d-1) e w))
      (fun e w => SiteWalk c sp k (Check.exprAt (d-2) e w)) callee args) :
    SiteWalk c sp k (Check.callExprAt (d+1) callee args w loc) := by
  rw [Check.callExprAt.eq_def]
  dsimp -zeta only
  extract_lets expr ctor checkArgs action wantOption named
  obtain ⟨inst,values,items⟩ := inputs
  have params := arguments (d := d) values
  have probes := fun label x mem => probeSteps work support limit (items label x mem).2
  have labels : SiteWalk c sp k (Check.positional args) := positional
  have namedPath : SiteWalk c sp k (named ()) := by
    unfold named
    split
    case h_2 => exact atSite (Walks.failure _)
    extract_lets text ts ordinary option
    have regular : SiteWalk c sp k (ordinary ()) := by
      intro start out z run
      let pre := Carries (policy c sp) (Ready c k) start
      have note := fun pos res => extend (c := c) (sp := sp) (k := k) (b := start) (SiteWalk.note pos res)
      have ref := fun key => extend (c := c) (sp := sp) (k := k) (b := start) (addRef key)
      have targets := work.targets support (by omega)
      have resolve := fun p => extend (b := start) (atSite
        ((targets.intervals support limit).resolve support limit d (by omega) p w))
      have applyArgs := fun ps label => extend (b := start) (params ps label loc)
      have qual : ∀ p, Keeps pre (Check.qualify p) :=
        fun _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.qualify _))
      have variants : ∀ t, Keeps pre (Check.variantCtors t) :=
        fun _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.variantCtors _))
      suffices keep : Keeps pre (ordinary ()) by exact keep (.refl _) run
      unfold ordinary checkArgs ctor
      walk_type_path
    have opt : SiteWalk c sp k (option ()) := by
      unfold option
      split
      · apply SiteWalk.bind labels
        intro _
        split
        · apply SiteWalk.bind ((items _ _ (.head _)).1 _)
          intro _; exact SiteWalk.ret _
        · intro _ _ _ run; contradiction
      · exact regular
    apply SiteWalk.bind
    · apply atSite
      apply Walks.fromEmpty
      intro start
      unfold Check.unit
      recording_pattern
    intro _
    apply SiteWalk.bind
    · apply atSite
      apply Walks.fromEmpty
      intro start
      unfold Check.scalarType? Check.q Check.unit
      recording_pattern
    intro _
    split
    · apply SiteWalk.bind (params _ _ _)
      intro _; exact SiteWalk.ret _
    clear_value text
    split
    · apply SiteWalk.bind labels
      intro _
      split
      · apply SiteWalk.bind ((items _ _ (.head _)).1 _)
        intro _
        apply SiteWalk.bind ((items _ _ (.tail _ (.head _))).1 _)
        intro _
        split
        · exact SiteWalk.ret _
        · intro _ _ _ run; contradiction
      · intro _ _ _ run; contradiction
    · apply SiteWalk.bind labels
      intro _
      split
      · apply SiteWalk.bind (probes _ _ (.head _))
        intro _
        split
        · apply SiteWalk.bind (addRef _)
          intro _; exact SiteWalk.ret _
        · intro _ _ _ run; contradiction
      · intro _ _ _ run; contradiction
    · apply SiteWalk.bind labels
      intro _
      split
      · apply SiteWalk.bind (probes _ _ (.head _))
        intro _
        split
        · apply SiteWalk.bind ((items _ _ (.tail _ (.head _))).1 _)
          intro _
          apply SiteWalk.bind (atSite (Walks.expectTy _ _ _))
          intro _
          apply SiteWalk.bind (addRef _)
          intro _; exact SiteWalk.ret _
        · intro _ _ _ run; contradiction
      · intro _ _ _ run; contradiction
    all_goals first | exact opt | (intro _ _ _ run; contradiction)
  split
  · rename_i p ts mem shape
    intro start out z run
    let pre := Carries (policy c sp) (Ready c k) start
    have note := fun pos res => extend (c := c) (sp := sp) (k := k) (b := start) (SiteWalk.note pos res)
    have ref := fun key => extend (c := c) (sp := sp) (k := k) (b := start) (addRef key)
    have generic := fun key => extend (b := start) (inst p ts mem shape key)
    have mono := fun id => extend (b := start)
      (work.ensure (d := d) (id := id) support (by omega) (by omega))
    have applyArgs := fun ps label => extend (b := start) (params ps label loc)
    have fallback := fun (_ : Unit) => extend (b := start) namedPath
    have qual : ∀ q, Keeps pre (Check.qualify q) :=
      fun _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.qualify _))
    have variants : ∀ t, Keeps pre (Check.variantCtors t) :=
      fun _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.variantCtors _))
    have decl : ∀ id, Keeps pre (Check.defOf id) :=
      fun _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.defOf _))
    refine (show Keeps pre _ from ?_) (.refl _) run
    unfold checkArgs
    walk_type_path
  · exact namedPath

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
