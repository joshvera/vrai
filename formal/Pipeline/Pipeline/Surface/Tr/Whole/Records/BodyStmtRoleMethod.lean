import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleImpl

/-! F0019, #440. Direct, parameter-directed and implicit-self
argument checks can all carry pattern observations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
open _root_.Surface
open BodyHistory.RecordingFrame BodyHistory.Slots
open BodyExpr.Lexical (Keeps)

variable {c : Cx} {sp loc : Span} {k : Focus} {d : Nat} {args : List _root_.Surface.Arg}

theorem addRef (key) : SiteWalk c sp k (Check.addRef key) := by
  unfold Check.addRef
  apply SiteWalk.read
  intro _ _
  split
  · intro _ _ _ run active
    refine ⟨?_,unchanged run (by cases run; rfl)⟩
    cases run
    exact active.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact SiteWalk.ret _

theorem positional : SiteWalk c sp k (Check.positional args) := by
  apply atSite
  apply Walks.fromEmpty
  intro _
  unfold Check.positional
  recording_pattern

def Arguments (child : SExpr → Option Check.Ty → Prop) (args : List _root_.Surface.Arg) :=
  ∀ label e, .mk label e ∈ args → ∀ t, child e (some t)

theorem arguments (values : Arguments (fun e w => SiteWalk c sp k (Check.exprAt (d-1) e w)) args)
    (ps name pos) : SiteWalk c sp k (Check.callArgsAt d args ps name pos) := by
  cases d with
  | zero => rw [Check.callArgsAt.eq_def]; exact atSite (Walks.failure _)
  | succ i =>
    rw [Check.callArgsAt.eq_def]
    apply SiteWalk.bind positional
    intro _
    split
    · exact atSite (Walks.failure _)
    apply SiteWalk.list
    rintro ⟨⟨label,e⟩,t⟩ mem
    exact values label e (List.of_mem_zip mem).1 t

theorem selfCall (values : Arguments (fun e w => SiteWalk c sp k (Check.exprAt (d-2) e w)) args)
    (r m key pos) : SiteWalk c sp k (Check.selfCallAt d r m key args pos) := by
  cases d with
  | zero => rw [Check.selfCallAt.eq_def]; exact atSite (Walks.failure _)
  | succ i =>
    rw [Check.selfCallAt.eq_def]
    apply SiteWalk.read
    intro _ _
    split
    case h_2 => exact SiteWalk.ret _
    split
    · exact SiteWalk.ret _
    apply SiteWalk.bind (arguments values _ _ _)
    intro _
    apply SiteWalk.bind (addRef _)
    intro _
    apply SiteWalk.bind (SiteWalk.note _ _)
    intro _; exact SiteWalk.ret _

def Singleton (child : SExpr → Option Check.Ty → Prop) (args : List _root_.Surface.Arg) :=
  ∀ label x, args = [.mk label x] → ∀ hint, child x hint

/-- Only reachable takes a value argument directly. Builtins and
ordinary methods use the parameter list, while an impl fallback takes
one further step through selfCallAt. -/
theorem methodSteps {recv m} (work : Bounds c sp k (d+2))
    (support : Tables (site c sp) c.st) (limit : d+2 ≤ checkDepth)
    (receiver : SiteWalk c sp k (Check.exprAt d recv none))
    (direct : Singleton (fun e w => SiteWalk c sp k (Check.exprAt d e w)) args)
    (params : Arguments (fun e w => SiteWalk c sp k (Check.exprAt (d-1) e w)) args)
    (fallback : Arguments (fun e w => SiteWalk c sp k (Check.exprAt (d-2) e w)) args) :
    SiteWalk c sp k (Check.methodExprAt (d+1) recv m args loc) := by
  rw [Check.methodExprAt.eq_def]
  dsimp -zeta only
  apply SiteWalk.bind receiver
  intro r start v z run
  let pre := Carries (policy c sp) (Ready c k) start
  have ref := fun key => extend (c := c) (sp := sp) (k := k) (b := start) (addRef key)
  have note := fun pos res => extend (c := c) (sp := sp) (k := k) (b := start) (SiteWalk.note pos res)
  have mono := fun id => extend (b := start)
    (work.ensure (d := d) (id := id) support (by omega) (by omega))
  have lookup := fun t name => extend (b := start)
    (work.pureMethod (d := d) (t := t) (name := name) support (by omega) (by omega))
  have call := fun key => extend (b := start) (selfCall (d := d) fallback r m key loc)
  have check := fun ps name => extend (b := start) (arguments (d := d) params ps name loc)
  have labels : Keeps pre (Check.positional args) := extend positional
  have owner : ∀ t, Keeps pre (Check.defKey?At d t) :=
    fun _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.defKey?At _ _))
  have key : ∀ dn name v, Keeps pre (Check.methodKey dn name v) :=
    fun _ _ _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.methodKey _ _ _))
  have showTy : ∀ t, Keeps pre (Check.showQ t) :=
    fun _ => extend (atSite (Walks.fromEmpty fun _ => Prefix.showQ _))
  have expected : ∀ t w pos, Keeps pre (Check.expectTy t w pos) :=
    fun _ _ _ => extend (atSite (Walks.expectTy _ _ _))
  let label := args.head?.bind (fun | .mk a _ => a)
  have reachable : ∀ e hint, Singleton (fun x w => SiteWalk c sp k (Check.exprAt d x w))
      [_root_.Surface.Arg.mk label e] → Keeps pre (Check.exprAt d e hint) :=
    fun _ _ one => extend (one _ _ rfl _)
  refine (show Keeps pre _ from ?_) (.refl _) run
  walk_type_path

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
