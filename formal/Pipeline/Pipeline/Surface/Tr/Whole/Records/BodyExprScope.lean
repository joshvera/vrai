import Pipeline.Surface.Tr.Whole.Records.BodyExprReach
import Pipeline.Surface.Tr.Whole.Records.CheckerTables

/-! #440. A reached expression may use the map-entry, subset, scrutinee and
flat-match temporaries without overwriting a source name or tuple alias. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)

variable {c : Cx} {st : St} {rs : BodyLimits.RequestRoots st} {n : Nat} {Φ : FnTyEnv}

private def Scratch (v : Var) : Prop :=
  ∃ role suffix, role ∈ ["entry","subsetS","ms","q","base","m","ignore","p"] ∧ v = generated role suffix

private theorem Scratch.name {v} (h : Scratch v) (x : String) : v ≠ c.name x := by
  obtain ⟨role,suffix,_,rfl⟩ := h
  exact generated_ne_source role suffix c.fn x

private theorem Scratch.state {v} (h : Scratch v) : v ≠ "self" := by
  obtain ⟨role,suffix,_,rfl⟩ := h
  exact (generated_ne_state role suffix).1

private theorem Scratch.slot {v role} (h : Scratch v) (kind : role = "tuple" ∨ role = "l") :
    v ≠ c.temp role := by
  obtain ⟨r,s,mem,rfl⟩ := h
  intro eq
  have first := congrArg (fun v : String => v.toList[1]?) eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases kind with rfl|rfl <;>
    simp only [Cx.temp,generated,String.toList_append] at first <;> cases first

private structure Room (c : Cx) : Prop where
  unmet : c.met = none
  active : c.active = [c.key]
  separate : BodyStmt.Separate c
  spare : BodyStmt.Spare c
  slots : BodyStmt.TupleTargets c
  free : ∀ v, Scratch v → v ∉ c.live

private theorem Room.deeper (h : Room c) : Room c.deeper :=
  ⟨h.unmet,h.active,h.separate,h.spare.deeper,h.slots,h.free⟩

private theorem Room.bind (h : Room c) (x : String) : Room (c.bind x) := by
  refine ⟨h.unmet,h.active,h.separate.bind x,h.spare.bind x,h.slots.bind x,?_⟩
  intro v scratch
  change v ∉ c.name x :: c.live
  exact fun mem => (List.mem_cons.mp mem).elim (scratch.name x) (h.free v scratch)

private theorem mapMember {α β : Type} {f : α → E β} {xs : List α} {ys : List β} {y : β}
    (ok : xs.mapM f = .ok ys) (hit : y ∈ ys) : ∃ x, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ok; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    simp only [Bind.bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i a head
    split at ok <;> try contradiction
    rename_i us tail
    cases ok
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ⟨x,head⟩
    · exact ih tail rest

/-- Every target introduced by destructuring is a lexical name,
a tuple temporary or the statement's original scrutinee. -/
private theorem bindingFree {root : Option Var} {p t σ f ws} {v : Var}
    (scratch : Scratch v) (safe : root ≠ some v)
    (ok : bindingWrites (Φ := Φ) n c root p t σ f = .ok ws) :
    ∀ w ∈ ws, v ≠ w.localEntry.2 := by
  induction n generalizing root p t σ ws with
  | zero => rw [bindingWrites] at ok; contradiction
  | succ n ih =>
    obtain ⟨kind,sp⟩ := p
    cases kind <;> rw [bindingWrites.eq_def] at ok <;> dsimp only at ok <;> try contradiction
    case named =>
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i fs _
      cases lay : fs.mapM (c.lay ·.ty) with
      | error _ => rw [lay] at ok; contradiction
      | ok ts =>
        rw [lay] at ok
        simp only [Bind.bind,Except.bind] at ok
        split at ok <;> try contradiction
        rename_i ys parts
        cases ok
        intro w mem
        obtain ⟨us,hit,first⟩ := List.mem_flatten.mp mem
        obtain ⟨⟨x,q⟩,run⟩ := mapMember parts hit
        dsimp only at run
        split at run <;> try contradiction
        exact ih (by simp) run _ first
    case tuple ps =>
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      simp only [Bind.bind,Except.bind] at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i ys parts
      cases ok
      rw [List.forall_mem_cons]
      constructor
      · cases root with
        | none => exact scratch.slot (.inl rfl)
        | some y => exact fun eq => safe (congrArg some eq.symm)
      · intro w mem
        obtain ⟨us,hit,first⟩ := List.mem_flatten.mp mem
        obtain ⟨_,run⟩ := mapMember parts hit
        exact ih (by simp) run _ first
    all_goals
      cases ok
      intro w mem
      obtain rfl := List.mem_singleton.mp mem
      exact scratch.name _

private theorem Room.binding {p t σ bound} {r : PRes Φ} (h : Room c)
    (hit : matchBinding n c.deeper bound (c.temp "l") p t σ = .ok r) : Room r.cx := by
  obtain ⟨_,_,eq,_⟩ := BodyBindings.planRun hit
  refine ⟨?_,?_,h.separate.binding hit,h.spare.binding hit,h.slots.binding hit,?_⟩
  · rw [eq]; exact h.unmet
  · rw [eq]; exact h.active
  intro v scratch
  have install {ls : List (BindingWrite Φ)} (safe : ∀ w ∈ ls, v ≠ w.localEntry.2) :
      v ∉ ({ c.deeper with locals := ls.foldl (fun a (w : BindingWrite Φ) => w.localEntry :: a) c.locals }).live := by
    have fold (locals : List (String × Var)) (ws : List (BindingWrite Φ))
        (old : v ∉ locals.map Prod.snd) (no : ∀ w ∈ ws, v ≠ w.localEntry.2) :
        v ∉ (ws.foldl (fun a (w : BindingWrite Φ) => w.localEntry :: a) locals).map Prod.snd := by
      induction ws generalizing locals with
      | nil => exact old
      | cons w ws ih =>
        obtain ⟨first,rest⟩ := List.forall_mem_cons.mp no
        exact ih _ (fun mem => (List.mem_cons.mp mem).elim first old) rest
    have before := h.free v scratch
    simp only [Cx.live,List.mem_append,not_or] at before ⊢
    exact ⟨⟨fold _ ls before.1.1 safe,before.1.2⟩,before.2⟩
  simp only [matchBinding,Bind.bind,Except.bind,pure,Except.pure] at hit
  split at hit <;> try contradiction
  rename_i ws ok
  cases hit
  have alias : v ≠ c.temp "l" := scratch.slot (.inr rfl)
  have good := bindingFree scratch (fun eq => alias (Option.some.inj eq.symm)) ok
  apply install
  split
  · exact good
  · rw [List.forall_mem_cons]; exact ⟨alias,good⟩
  · exact good

private theorem patternPreserves (P : Cx → Prop)
    (deeper : ∀ {c}, P c → P c.deeper) (bind : ∀ {c}, P c → ∀ x, P (c.bind x))
    (Φ : FnTyEnv) (n : Nat) :
    (∀ c p t σ v (r : PRes Φ), matchPat .testing n c p t σ v = .ok r → P c → P r.cx) ∧
    (∀ c ts v ps (a r : PRes Φ), subPats .testing n c ts v ps a = .ok r → P a.cx → P r.cx) ∧
    (∀ c x ts i fs ps σ v (r : PRes Φ), payload n c x ts i fs ps σ v = .ok r → P c → P r.cx) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩ <;> intros <;> rename_i h _ <;>
      simp [matchPat,subPats,payload,fuelErr,throw] at h
  | succ n ih =>
    obtain ⟨pat,fields,ctor⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rintro c ⟨k,sp⟩ t σ v r h room
      cases k <;> rw [matchPat.eq_def] at h <;>
        simp only [Bind.bind,Except.bind,pure,Except.pure] at h
      all_goals
        repeat' first
          | exact ctor _ _ _ _ _ _ _ _ _ h room
          | exact fields _ _ _ _ _ _ h room
          | solve | cases h <;> first | exact room | exact bind room _
          | split at h
    · intro c ts v ps a r h room
      cases ps with
      | nil => rw [subPats.eq_def] at h; cases h; exact room
      | cons head rest =>
        obtain ⟨j,q,t⟩ := head
        rw [subPats.eq_def] at h
        simp only [Bind.bind,Except.bind] at h
        split at h <;> try contradiction
        rename_i u eq
        exact fields _ _ _ _ _ _ h (pat _ _ _ _ _ u eq room)
    · intro c x ts i fs ps σ v r h room
      rw [payload.eq_def] at h
      simp only [Bind.bind,Except.bind,pure,Except.pure] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i u eq
      cases h
      apply fields _ _ _ _ _ _ eq
      exact deeper room

private theorem Room.state {u k fn f} : Room ((Cx.forCall st u k fn).bindState f) := by
  have state : ∀ (scope name : String), "self" ≠ scope ++ "." ++ name := by
    intro scope name eq
    have dot : '.' ∈ "self".toList := by
      rw [eq,String.toList_append,String.toList_append]
      exact List.mem_append_left _ (List.mem_append_right _ (by decide))
    exact (by decide : '.' ∉ "self".toList) dot
  unfold Cx.bindState
  split
  · refine ⟨rfl,rfl,⟨by simp [Cx.bindVar],?_⟩,?_,?_,?_⟩
    · intro y x mem
      exact False.elim (state _ _ (congrArg Prod.snd (List.mem_singleton.mp mem)).symm)
    · intro role _ j _
      refine ⟨by simp [Cx.bindVar],?_⟩
      intro y mem
      exact (generated_ne_state _ _).1 (congrArg Prod.snd (List.mem_singleton.mp mem))
    · intro j
      refine ⟨by simp [Cx.bindVar],?_⟩
      intro x hit
      exact False.elim ((generated_ne_state _ _).1 (congrArg Prod.snd (List.mem_singleton.mp hit)))
    · intro v h; exact fun mem => h.state (List.mem_singleton.mp mem)
  · refine ⟨rfl,rfl,⟨fun x eq => state _ x (Option.some.inj eq),by simp⟩,?_,?_,?_⟩
    · intro role _ j _
      exact ⟨fun eq => (generated_ne_state _ _).1 (Option.some.inj eq.symm),by simp⟩
    · intro j
      exact ⟨fun eq => (generated_ne_state _ _).1 (Option.some.inj eq.symm),by simp⟩
    · intro v h; exact fun mem => h.state (List.mem_singleton.mp mem)

private theorem Room.root {step r} (req : BodyEntry.Requested rs step r c) : Room c := by
  unfold BodyEntry.Requested at req
  split at req
  · rcases req with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact ⟨rfl,rfl,⟨by simp,by simp⟩,fun _ _ _ _ => ⟨by simp,by simp⟩,
        fun _ => ⟨by simp,by simp⟩,fun _ _ => by simp [Cx.live]⟩
    · exact .state
  · rw [req.2]; exact .state

private theorem Room.statement {tail step d b xs Γ}
    (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) : Room c := by
  induction path with
  | root entry _ => exact .root entry.requested
  | suffix _ _ move room =>
    cases move with
    | guard => exact room
    | name | choice => exact room.bind _
    | pattern _ _ _ _ run _ | bound _ _ _ _ run _ _ => exact room.binding run
    | matching _ _ run => exact (patternPreserves Room Room.deeper Room.bind _ _).1 _ _ _ _ _ _ run room.deeper

private theorem ArmContext.preserves (P : Cx → Prop)
    (deeper : ∀ {c}, P c → P c.deeper) (bind : ∀ {c}, P c → ∀ x, P (c.bind x))
    {t σ arms p e k cx}
    (h : P c) (scope : ArmContext c t σ arms p e k cx) : P cx := by
  cases scope with
  | ordered _ run => exact (patternPreserves P deeper bind _ _).1 _ _ _ _ _ _ run (deeper h)
  | @flat _ _ binds _ _ _ =>
    suffices ∀ (bs : List (Nat × String)) (a : Cx), P a →
        P (bs.foldl (fun next w => next.bind w.2) a) from this binds c h
    intro bs
    induction bs with
    | nil => exact fun _ room => room
    | cons b bs ih => exact fun _ room => ih _ (bind room b.2)

/-- Both ordered pattern tests and flat payload bindings retain the
caller's unit and key, even under a temporary for a nested payload. -/
theorem ArmContext.caller {t σ arms p e k cx} (scope : ArmContext c t σ arms p e k cx) :
    cx.unit = c.unit ∧ cx.key = c.key :=
  scope.preserves (fun a => a.unit = c.unit ∧ a.key = c.key)
    (fun h => h) (fun h _ => h) ⟨rfl,rfl⟩

theorem ArmContext.sameCaller {t σ arms p e k cx} (scope : ArmContext c t σ arms p e k cx) :
    BodyStmt.caller cx = BodyStmt.caller c :=
  scope.preserves (fun a => BodyStmt.caller a = BodyStmt.caller c)
    (fun h => h) (fun h _ => h) rfl

/-- A checked value move preserves the caller and the namespace
reserved for tuple slots, including aliases installed by matchBinding. -/
theorem valueMoveScope {Γ j m stmt cost Δ next}
    (move : BodyStmt.Move Γ c j m false stmt cost Δ next)
    (h : c.active = [c.key] ∧ c.recs = [] ∧ BodyStmt.Separate c ∧
      BodyStmt.TupleTargets c ∧ BodyStmt.Spare c) :
    next.active = [next.key] ∧ next.recs = [] ∧ BodyStmt.Separate next ∧
      BodyStmt.TupleTargets next ∧ BodyStmt.Spare next := by
  obtain ⟨active,recs,sep,slots,spare⟩ := h
  have same := BodyStmt.moveCaller move
  have owner : next.active = [next.key] ∧ next.recs = [] := by
    change (BodyStmt.caller next).active = [(BodyStmt.caller next).key] ∧
      (BodyStmt.caller next).recs = []
    rw [same]
    exact ⟨active,recs⟩
  refine ⟨owner.1,owner.2,?_⟩
  cases move with
  | name => exact ⟨sep.bind _,slots.bind _,spare.bind _⟩
  | pattern _ _ _ _ run _ => exact ⟨sep.binding run,slots.binding run,spare.binding run⟩

theorem NameVisit.scope {i tail w a ss cx u y t k}
    (pos : NameVisit i tail w c a ss n cx u y t k) :
    (c.active = [c.key] ∧ c.recs = [] ∧ BodyStmt.Separate c ∧
      BodyStmt.TupleTargets c ∧ BodyStmt.Spare c) →
    (cx.active = [cx.key] ∧ cx.recs = [] ∧ BodyStmt.Separate cx ∧
      BodyStmt.TupleTargets cx ∧ BodyStmt.Spare cx) := by
  induction pos with
  | tailValue | rhs => exact id
  | later _ move _ ih => exact fun h => ih (valueMoveScope move h)

theorem NameVisit.caller {i tail w a ss cx u y t k}
    (pos : NameVisit i tail w c a ss n cx u y t k) : cx.unit = c.unit ∧ cx.key = c.key := by
  induction pos with
  | tailValue | rhs => exact ⟨rfl,rfl⟩
  | later _ move _ ih =>
    have same := BodyStmt.moveCaller move
    have unit := congrArg Cx.unit same
    have key := congrArg Cx.key same
    exact ⟨ih.1.trans unit,ih.2.trans key⟩

private theorem Room.nameVisit {i tail w a ss cx u y t k}
    (pos : NameVisit i tail w c a ss n cx u y t k) (room : Room c) : Room cx := by
  induction pos with
  | rhs | tailValue => exact room
  | later _ move _ ih =>
    apply ih
    cases move with
    | name => exact room.bind _
    | pattern _ _ _ _ run _ => exact room.binding run

private theorem roomAt {actual i b e w} (path : VisitPath rs c actual i b e w n) : Room c := by
  induction path with
  | root _ entry _ => exact .root entry.requested
  | predicate site | returned site _ _ | guard site | guardLet site => exact .statement site.path
  | seqFilter _ _ _ room | seqValue _ _ _ _ _ _ _ room => exact room.deeper
  | ifThen _ _ _ _ _ pos room | blockChild _ _ _ pos room => exact room.nameVisit pos
  | heldField _ _ _ _ _ room | guarded _ _ _ _ _ _ room => exact room.deeper
  | subset _ _ _ _ _ _ room => exact room.deeper
  | arm _ _ _ _ _ _ _ scope _ _ _ _ room => exact scope.preserves Room Room.deeper Room.bind room
  | _ => assumption

/-- Both kinds of roots come from a completed model check. In particular,
the visibility of nominal types follows from the pass schedule. -/
theorem VisitPath.checkedModel {actual i b e w} (path : VisitPath rs c actual i b e w n) :
    ∃ g m, Check.checkModel g m true = .ok st := by
  induction path with
  | root checked _ _ => exact ⟨_,_,checked⟩
  | predicate site | returned site _ _ | guard site | guardLet site => exact site.checked
  | _ => assumption

theorem VisitPath.noOpaque {actual i b e w} (path : VisitPath rs c actual i b e w n) :
    st.opaqueTys = [] := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  exact BodyHistory.Pass.noOpaque history

/-- These paths follow source children. The translator marks a span
only during its recursive call on that same expression. -/
theorem VisitPath.unmet {actual i b e w} (path : VisitPath rs c actual i b e w n) :
    c.met = none := (roomAt path).unmet

theorem VisitPath.baseSpace {actual i b e w} (path : VisitPath rs c actual i b e w n) :
    c.temp "base" ∉ c.live :=
  (roomAt path).free _ ⟨"base",_,by simp,rfl⟩

theorem VisitPath.entrySpace {actual i b e w} (path : VisitPath rs c actual i b e w n) :
    EntrySpace c :=
  (roomAt path).free _ ⟨"entry",_,by simp,rfl⟩

theorem VisitPath.seqSpace {actual i b e w} (path : VisitPath rs c actual i b e w n) :
    c.temp "q" ∉ c.live :=
  (roomAt path).free _ ⟨"q",_,by simp,rfl⟩

theorem VisitPath.subsetSpace {actual i b e w} (path : VisitPath rs c actual i b e w n) :
    c.temp "subsetS" ∉ c.live :=
  (roomAt path).free _ ⟨"subsetS",_,by simp,rfl⟩

/-- A tuple temporary reached inside a value expression can only be
targeted by the checker-internal tuple alias, even after a pattern move. -/
theorem VisitPath.tupleTargets {actual i b e w} (path : VisitPath rs c actual i b e w n) :
    BodyStmt.TupleTargets c := (roomAt path).slots

theorem VisitPath.matchScope {actual i b e w} (path : VisitPath rs c actual i b e w n) :
    MatchScope c := by
  have h := roomAt path
  have ms := h.free (c.temp "ms") ⟨"ms",_,by simp,rfl⟩
  refine ⟨h.active,h.separate,h.spare,?_,?_,?_⟩
  · intro eq; exact ms (by simp [Cx.live,eq])
  · intro x mem; exact ms (by simp [Cx.live]; exact .inl ⟨x,mem⟩)
  · intro role mem
    exact h.free _ ⟨role,"",by simp [mem],rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
