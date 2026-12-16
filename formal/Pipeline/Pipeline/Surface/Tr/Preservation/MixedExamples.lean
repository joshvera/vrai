import Pipeline.Surface.Tr.Preservation.MixedCorrespondence

/-! Experimental #249. Keep the writes fixed while moving a three-way
variant from first to last. The crossed integers have the same target
type, so rejecting the swap requires observing the actual values. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.MixedLayout.Example
open _root_.Surface TypedTLA
open IntLayout (Keys Entries names)

def n : Ident := ⟨"n",20,21⟩
def live : Ident := ⟨"live",25,29⟩
def limit : Ident := ⟨"limit",3,8⟩
def phase : Ident := ⟨"phase",9,14⟩
def owner : _root_.Surface.Path := ⟨[⟨"S",0,1⟩],0,1⟩
def site : Span := ⟨0,40⟩
def selfSite : Span := ⟨31,35⟩
def out : Span := ⟨0,46⟩
def tags := ["Idle","Run","Done"]
def tag : SExpr := .mk (.path ⟨[⟨"Run",15,18⟩],15,18⟩) ⟨15,18⟩

-- Both the omitted flag and the omitted tag differ in the new assignment.
-- An implementation that takes them from the patch will fail the controls.
def samples : String → (t : Kind) × t.Data × t.Data
  | "live" => ⟨.bool,true,false⟩
  | "phase" => ⟨.tag "Phase" 1 tags,(⟨1,by decide⟩ : Fin tags.length),(⟨2,by decide⟩ : Fin tags.length)⟩
  | "limit" => ⟨.int,(12 : Int),(14 : Int)⟩
  | _ => ⟨.int,(7 : Int),(9 : Int)⟩

def kinds : Kinds := fun x => (samples x).1
def old : Assignment kinds := fun x => (samples x).2.1
def new : Assignment kinds := fun x => (samples x).2.2
def initial : Entries := [(limit,none),(phase,some tag),(n,some (.mk (.int 7) ⟨22,23⟩)),(live,none)]
def writes : Entries := [(n,some (.mk (.int 9) ⟨22,23⟩))]
def make : SExpr := .mk (.struct owner [] initial none) site
def edit : SExpr := .mk (.struct owner [] writes (some (.mk .selfValue selfSite))) site

def context (ks : Keys) : Cx :=
  { unit := 0, fn := "step", self := some "self", locals := [("live","step.live"),("limit","step.limit")]
    st := { units := #[], model := default
            names := (∅ : Std.HashMap String Check.TypeName).insert "Phase" (.def_ 1) |>.insert "S" (.def_ 0)
            types := #[⟨"S",.struct (fields kinds ks)⟩,⟨"Phase",.variant (ctors tags)⟩]
            tyAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty)
              |>.insert (0,0,40) (.def_ 0) |>.insert (0,31,35) (.def_ 0)
              |>.insert (0,15,18) (.def_ 1) |>.insert (0,22,23) .int
            resAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Res).insert (0,15,18) (.ctor (.def_ 1) 1) } }

def env (ks : Keys) : TyEnv :=
  ((Pipeline.Model.selfTy (shape kinds ks)).extend "step.live" .bool).extend "step.limit" .int
def locals (ks : Keys) : Locals :=
  [("live",.scalar (.bool true)),("limit",.scalar (.int 12)),("self",.state (rowOf ks old))]
def store (ks : Keys) : ValEnv :=
  ((Pipeline.Model.env (tuple ks old)).extend "step.live" (.bool true)).extend "step.limit" (.int 12)
def spec (ks : Keys) : Schema := ⟨"S",[("Phase",tags)],schema kinds ks⟩

abbrev Result (ks : Keys) :=
  Corresponds (σ := kinds) ks (spec ks) 1 6 (locals ks) (context ks) (env ks) (store ks)
abbrev Read (ks : Keys) (e : SExpr) (f : Ident) :=
  Projects kinds (spec ks) 1 8 (locals ks) (context ks) (env ks) (store ks) e f out
abbrev Input (ks : Keys) := Supplied (σ := kinds) (spec ks) 1 4 (locals ks) (context ks) (env ks) (store ks)

variable {ks : Keys}

private theorem plain {sp : Span} : (context ks).wantAtRec (context ks).unit sp = none := by
  simp [Cx.wantAtRec,context]

private theorem declared : (context ks).tyAtRec (context ks).unit site = some (.def_ 0) := by
  simp only [Cx.tyAtRec,context,site,Std.HashMap.get?_insert]
  simp

private theorem number (a : Assignment kinds) (m : Int) (same : a "n" = m) (fits : i64 m = true) :
    Input ks a (n,some (.mk (.int m) ⟨22,23⟩)) := by
  have int : bvAt (context ks) ⟨22,23⟩ = none := by
    simp [bvAt,Cx.tyAtRec,context]
    rfl
  refine .expression n _ (Tm.intLit m) ?_ ?_ ?_
  · change value _ true 1 _ (some .int) _ = some (.scalar (.int (a "n")))
    simp [value,checked,same,fits]
  · intro Q
    rw [trDest]
    erw [plain]
    change Std.Do.Triple (trAt 3 .empty (env ks) (context ks) .int (.mk (.int m) ⟨22,23⟩)) _ _
    rw [trAt.eq_def]
    simp only [tr,plain,int]
    exact fun hp => hp
  · change (if i64 m then EvalRes.ok (.int m) else .err) = .ok (.int (a "n"))
    simp [same,fits]

theorem constructor_input (ks : Keys) : Input ks old (phase,some tag) := by
  have res : (context ks).res ⟨15,18⟩ = .ok (.ctor (.def_ 1) 1) := by
    simp only [Cx.res,Cx.resAtRec,context,Std.HashMap.get?_insert]
    simp
    rfl
  have pts : (context ks).payloadTys (.def_ 1) = .ok [.bool,.bool,.bool] := rfl
  refine .expression phase _ (Tm.inr .bool (Tm.inl .bool (Tm.boolLit false))) rfl ?_ rfl
  intro Q
  rw [trDest]
  erw [plain]
  change Std.Do.Triple (trAt 3 .empty (env ks) (context ks) (.sum .bool (.sum .bool .bool)) tag) _ _
  rw [trAt.eq_def]
  simp only [tag,tr,plain,trPath,Bind.bind,Except.bind,res,pts]
  exact fun hp => hp

def front := ["phase","n","live","limit"]
def back := ["limit","live","n","phase"]

/-- The construction writes limit, phase, n, live. The same patch changes
n in either layout, leaving the variant, flag and limit from self. -/
def Control (ks : Keys) : Prop :=
  Result ks make old ∧ Read ks make n (7 : Int) ∧
  value (spec ks) true 3 (locals ks) (some (.tag "Phase")) (.mk (.field make phase) out) =
    some (.scalar (.tag "Phase" "Run")) ∧
  Result ks edit (override writes new old) ∧ Read ks edit n (9 : Int) ∧
  Read ks edit live true ∧ Read ks edit limit (12 : Int) ∧
  Read ks edit phase (⟨1,by decide⟩ : Fin tags.length)

theorem permuted (order : ks.Perm front) : Control ks := by
  have same : ∀ x, x ∈ ks ↔ x ∈ front := fun _ => order.mem_iff
  have len : ks.length = 4 := order.length_eq
  have l : Layout kinds ks (spec ks) (context ks) 0 := by
    refine ⟨order.nodup_iff.mpr (by decide),rfl,rfl,rfl,by rw [len]; decide,?_⟩
    intro x hx
    have mem := (same x).mp hx
    simp only [front,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · refine ⟨by decide,rfl,?_,rfl,rfl,by rw [len]; decide⟩
      simp only [context,Std.HashMap.get?_insert]
      simp
    all_goals trivial
  have init : Written ks (spec ks) 1 4 (locals ks) (context ks) (env ks) (store ks) old initial := by
    refine ⟨by decide,?_,?_⟩
    · simp [same,names,initial,front,limit,live,phase,n]
    intro pair hp
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact .shorthand limit "step.limit" rfl rfl rfl rfl
    · exact constructor_input ks
    · exact number old 7 rfl rfl
    · exact .shorthand live "step.live" rfl rfl rfl rfl
  have start : Result ks make old :=
    construct l init (by simp [same,names,initial,front,limit,live,phase,n]) declared plain owner
  have patch : Written ks (spec ks) 1 4 (locals ks) (context ks) (env ks) (store ks) new writes := by
    refine ⟨by decide,by simp [names,writes,same,front,n],?_⟩
    intro pair hp
    obtain rfl := List.mem_singleton.mp hp
    exact number new 9 rfl rfl
  have r : Receiver ks (context ks) (env ks) (locals ks) (store ks) old selfSite "self" :=
    ⟨rfl,rfl,rfl,rfl,plain⟩
  have upd : Result ks edit (override writes new old) := update l patch r declared plain owner
  have seen := project l start (x := phase) ((same _).mpr (by decide)) (sp := out) declared plain
  exact ⟨start,project l start ((same _).mpr (by decide)) declared plain,
    ordinary_projection seen rfl,upd,project l upd ((same _).mpr (by decide)) declared plain,
    unchanged l patch r declared plain owner ((same _).mpr (by decide)) (by decide) plain,
    unchanged l patch r declared plain owner ((same _).mpr (by decide)) (by decide) plain,
    unchanged l patch r declared plain owner ((same _).mpr (by decide)) (by decide) plain⟩

theorem reordered : Control front ∧ Control back :=
  ⟨permuted (.refl _),permuted (List.reverse_perm front)⟩

def EvaluatesTo (v : Val) : Prop :=
  ∃ t : Tm .empty (env back) (shape kinds back),
    tr 6 .empty (env back) (context back) edit = .ok ⟨_,t⟩ ∧
    evalM elabCfg .empty (store back) t.e = .ok v

/-- Anchor the negative controls to a concrete successful evaluation.
Run is constructor 1 of 3, hence a right injection followed by a left. -/
theorem expected :
    EvaluatesTo (.pair (.int 12) (.pair (.bool true) (.pair (.int 9) (.inr (.inl (.bool false)))))) :=
  reordered.2.2.2.2.1.2

theorem swapped :
    ¬ EvaluatesTo (.pair (.int 9) (.pair (.bool true) (.pair (.int 12) (.inr (.inl (.bool false)))))) := by
  apply rejects reordered.2.2.2.2.1
  intro h
  cases h

theorem wrong_tag :
    ¬ EvaluatesTo (.pair (.int 12) (.pair (.bool true) (.pair (.int 9) (.inr (.inr (.bool false)))))) := by
  apply rejects reordered.2.2.2.2.1
  intro h
  cases h

end Pipeline.Surface.Tr.Fragment.Preservation.MixedLayout.Example
