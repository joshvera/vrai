import Pipeline.Surface.Tr.Whole.Records.BodyProvenance
import Pipeline.Surface.Tr.Whole.Records.BodyStmtSlots

/-! F0019, #440. Every variable in a request scope is either a local
target for its source name, or outside the image of Cx.name. This is
preserved by match patterns and by aliases for checker-created slots. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyBindings (push)

variable {c : Cx} {Φ : FnTyEnv} {Γ Δ : TyEnv} {b m : St} {n : Nat}

def Separate (c : Cx) : Prop :=
  (∀ x, c.self ≠ some (c.name x)) ∧
  ∀ y x, (y,c.name x) ∈ c.locals → y = x

theorem Separate.bind (h : Separate c) (name : String) : Separate (c.bind name) := by
  refine ⟨h.1,?_⟩
  intro y x hit
  rcases List.mem_cons.mp hit with eq | old
  · obtain ⟨rfl,same⟩ := Prod.mk.inj eq
    exact (String.append_right_inj (c.fn ++ ".")).mp same.symm
  · exact h.2 y x old

private theorem matchInvariant (P : Cx → Prop)
    (deeper : ∀ c, P c → P c.deeper) (bind : ∀ c x, P c → P (c.bind x))
    (Φ : FnTyEnv) (n : Nat) :
    (∀ c p t σ v (r : PRes Φ), matchPat .testing n c p t σ v = .ok r → P c → P r.cx) ∧
    (∀ c ts v ps (a r : PRes Φ), subPats .testing n c ts v ps a = .ok r →
      P a.cx → P r.cx) ∧
    (∀ c x ts i fs ps σ v (r : PRes Φ), payload n c x ts i fs ps σ v = .ok r →
      P c → P r.cx) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩ <;> intros <;> rename_i h _ <;>
      simp [matchPat,subPats,payload,fuelErr,throw] at h
  | succ n ih =>
    obtain ⟨pat,fields,ctor⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rintro c ⟨k,sp⟩ t σ v r h sep
      cases k <;> rw [matchPat.eq_def] at h <;>
        simp only [Bind.bind,Except.bind,pure,Except.pure] at h
      all_goals
        repeat' first
          | exact ctor _ _ _ _ _ _ _ _ _ h sep
          | exact fields _ _ _ _ _ _ h sep
          | solve | cases h <;> first | exact sep | exact bind _ _ sep
          | split at h
    · intro c ts v ps a r h sep
      cases ps with
      | nil => rw [subPats.eq_def] at h; cases h; exact sep
      | cons head rest =>
        obtain ⟨j,q,t⟩ := head
        rw [subPats.eq_def] at h
        simp only [Bind.bind,Except.bind] at h
        split at h
        · contradiction
        · rename_i u eq
          exact fields _ _ _ _ _ _ h (pat _ _ _ _ _ u eq sep)
    · intro c x ts i fs ps σ v r h sep
      rw [payload.eq_def] at h
      simp only [Bind.bind,Except.bind,pure,Except.pure] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i u eq
      cases h
      apply fields _ _ _ _ _ _ eq
      exact deeper _ sep

private theorem partsGood {P : String → Var → Prop} {α : Type} {f : α → Except String (List (BindingWrite Φ))}
    {xs : List α} {ys : List (List (BindingWrite Φ))}
    (children : ∀ a ws, f a = .ok ws → ∀ w ∈ ws, P w.localEntry.1 w.localEntry.2) (ok : xs.mapM f = .ok ys) :
    ∀ w ∈ ys.flatten, P w.localEntry.1 w.localEntry.2 := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases h : f x with
    | error _ => rw [h] at ok; contradiction
    | ok y =>
      cases tail : xs.mapM f with
      | error _ => rw [h] at ok; simp only [tail,Bind.bind,Except.bind] at ok; contradiction
      | ok rest =>
        simp only [h,tail,Bind.bind,Except.bind] at ok
        cases ok
        rw [List.flatten_cons,List.forall_mem_append]
        exact ⟨children x y h,ih tail⟩

private theorem writesGood {P : String → Var → Prop} {root : Option Var} {p t σ v} {ws : List (BindingWrite Φ)}
    (name : ∀ x, P x (c.name x)) (tuple : P "(tuple)" (c.temp "tuple"))
    (fresh : ∀ y v, root = some v → P y v)
    (ok : bindingWrites n c root p t σ v = .ok ws) : ∀ w ∈ ws, P w.localEntry.1 w.localEntry.2 := by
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
        split at ok
        · contradiction
        · rename_i ys sub
          cases ok
          refine partsGood ?_ sub
          rintro ⟨x,q⟩ ys h
          dsimp only at h
          split at h <;> try contradiction
          exact ih (by simp) h
    case tuple ps =>
      split at ok
      · rename_i cs
        split at ok
        · contradiction
        · cases lay : cs.mapM c.lay with
          | error _ => rw [lay] at ok; contradiction
          | ok ts =>
            rw [lay] at ok
            simp only [Bind.bind,Except.bind] at ok
            split at ok
            · contradiction
            · rename_i ys sub
              cases ok
              rw [List.forall_mem_cons]
              refine ⟨?_,partsGood (fun _ _ h => ih (by simp) h) sub⟩
              cases root with
              | none => exact tuple
              | some y => exact fresh _ y rfl
      · contradiction
    all_goals
      cases ok
      intro w mem
      obtain rfl := List.mem_singleton.mp mem
      exact name _

private theorem planGood {P : String → Var → Prop} {p t σ bound} {r : PRes Φ}
    (name : ∀ x, P x (c.name x)) (tuple : P "(tuple)" (c.deeper.temp "tuple"))
    (alias : ∀ y, P y (c.temp "l"))
    (start : ∀ x y, (x,y) ∈ c.locals → P x y)
    (run : matchBinding n c.deeper bound (c.temp "l") p t σ = .ok r) :
    r.cx.self = c.self ∧ r.cx.fn = c.fn ∧ r.cx.tempDepth = c.tempDepth + 1 ∧
    ∀ x y, (x,y) ∈ r.cx.locals → P x y := by
  simp only [matchBinding,Bind.bind,Except.bind,pure,Except.pure] at run
  split at run
  · contradiction
  rename_i ws ok
  cases run
  refine ⟨rfl,rfl,rfl,?_⟩
  have add (ls : List (String × Var)) (xs : List (BindingWrite Φ))
      (initial : ∀ x y, (x,y) ∈ ls → P x y)
      (good : ∀ w ∈ xs, P w.localEntry.1 w.localEntry.2) :
      ∀ x y, (x,y) ∈ xs.foldl (fun a w => w.localEntry :: a) ls → P x y := by
    induction xs generalizing ls with
    | nil => exact initial
    | cons w xs ih =>
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp good
      apply ih _ _ rest
      intro x y hit
      rcases List.mem_cons.mp hit with eq | old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact first
      · exact initial x y old
  have good := writesGood (c := c.deeper) (P := P) name tuple
    (fun y _ eq => (Option.some.inj eq) ▸ alias y) ok
  apply add _ _ start
  split
  · exact good
  · rw [List.forall_mem_cons]; exact ⟨alias _,good⟩
  · exact good

theorem Separate.binding {p t σ bound} {r : PRes Φ}
    (h : Separate c)
    (run : matchBinding n c.deeper bound (c.temp "l") p t σ = .ok r) : Separate r.cx := by
  obtain ⟨self,fn,_,all⟩ := planGood (P := fun y v => ∀ x, v = c.name x → y = x)
    (fun y x eq => (String.append_right_inj (c.fn ++ ".")).mp eq)
    (fun x eq => False.elim (Cx.temp_ne_name _ _ _ x eq))
    (fun _ x eq => False.elim (Cx.temp_ne_name _ _ _ x eq))
    (fun y _ mem x eq => h.2 y x (eq ▸ mem)) run
  unfold Separate Cx.name
  rw [self,fn]
  exact ⟨h.1,fun y x hit => all _ _ hit x rfl⟩

theorem Spare.binding {p t σ bound} {r : PRes Φ}
    (h : Spare c)
    (run : matchBinding n c.deeper bound (c.temp "l") p t σ = .ok r) : Spare r.cx := by
  have depth : r.cx.tempDepth = c.tempDepth + 1 :=
    (planGood (P := fun _ _ => True) (by simp) (by simp) (by simp) (by simp) run).2.2.1
  intro role hr j le
  rw [depth] at le
  obtain ⟨receiver,locals⟩ := h role hr j (by omega)
  obtain ⟨self,fn,_,all⟩ := planGood (P := fun _ v => slot c role j ≠ v)
    (fun x => generated_ne_source _ _ _ x)
    (fun eq => by have := slotRoles hr (.inr (.inr rfl)) (j := c.deeper.tempDepth) eq
                  rcases hr with rfl | rfl <;> contradiction)
    (fun _ eq => by have same := slotRoles hr (.inl rfl) (j := c.tempDepth) eq
                    subst role; have := slotDepth (other := c) (j := c.tempDepth) eq; omega)
    (fun x v mem eq => locals x (eq.symm ▸ mem)) run
  have id : slot r.cx role j = slot c role j := by simp [slot,fn]
  rw [self,id]
  exact ⟨receiver,fun x hit => all x _ hit rfl⟩

theorem Separate.move {j step stmt cost c'} (h : Separate c)
    (edge : Move Γ c j m step stmt cost Δ c') : Separate c' := by
  cases edge with
  | guard => exact h
  | name | choice => exact h.bind _
  | pattern _ _ _ _ run _ | bound _ _ _ _ run _ _ => exact h.binding run
  | matching _ _ run => exact (matchInvariant Separate (fun _ a => a)
      (fun _ x a => a.bind x) _ _).1 _ _ _ _ _ _ run h

theorem Spare.move {j step stmt cost c'} (h : Spare c)
    (edge : Move Γ c j m step stmt cost Δ c') : Spare c' := by
  cases edge with
  | guard => exact h
  | name | choice => exact h.bind _
  | pattern _ _ _ _ run _ | bound _ _ _ _ run _ _ => exact h.binding run
  | matching _ _ run => exact (matchInvariant Spare (fun _ a => a.deeper)
      (fun _ x a => a.bind x) _ _).1 _ _ _ _ _ _ run h.deeper

/-- Only a tuple write may target a nested tuple temporary. A source
binding with the same spelling uses its own source variable. -/
def TupleTargets (c : Cx) : Prop :=
  ∀ j, c.self ≠ some (slot c "tuple" j) ∧
    ∀ x, (x,slot c "tuple" j) ∈ c.locals → x = "(tuple)"

theorem TupleTargets.bind (h : TupleTargets c) (x : String) : TupleTargets (c.bind x) := by
  intro j
  refine ⟨(h j).1,?_⟩
  intro y mem
  rcases List.mem_cons.mp mem with same | old
  · exact False.elim (generated_ne_source _ _ _ _ (congrArg Prod.snd same))
  · exact (h j).2 y old

theorem TupleTargets.binding {p t σ bound} {r : PRes Φ}
    (h : TupleTargets c)
    (run : matchBinding n c.deeper bound (c.temp "l") p t σ = .ok r) : TupleTargets r.cx := by
  intro j
  obtain ⟨self,fn,_,all⟩ := planGood (P := fun y v => slot c "tuple" j = v → y = "(tuple)")
    (fun x eq => False.elim (generated_ne_source _ _ _ x eq)) (fun _ => rfl)
    (fun _ eq => by
      have := slotRoles (c := c) (i := c.tempDepth) (.inl rfl) (.inr (.inr rfl)) eq.symm
      contradiction)
    (fun x v mem eq => (h j).2 x (eq.symm ▸ mem)) run
  have id : slot r.cx "tuple" j = slot c "tuple" j := by simp [slot,fn]
  rw [self,id]
  exact ⟨(h j).1,fun x hit => all x _ hit rfl⟩

private theorem stateTupleTargets {st u k fn f} :
    TupleTargets ((Cx.forCall st u k fn).bindState f) := by
  unfold Cx.bindState
  split
  · intro j
    refine ⟨by simp [Cx.bindVar],?_⟩
    intro x hit
    exact False.elim ((generated_ne_state _ _).1 (congrArg Prod.snd (List.mem_singleton.mp hit)))
  · intro j
    exact ⟨fun eq => (generated_ne_state _ _).1 (Option.some.inj eq.symm),by simp⟩

theorem StmtPath.tupleTargets {st : St} {rs : BodyLimits.RequestRoots st} {e step d xs}
    (path : StmtPath rs e step d b xs n Γ c) : TupleTargets c := by
  induction path with
  | root entry _ =>
    have req := entry.requested
    unfold BodyEntry.Requested at req
    split at req
    · rcases req with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · intro _; exact ⟨by simp,by simp⟩
      · exact stateTupleTargets
    · rw [req.2]
      exact stateTupleTargets
  | suffix _ _ move h =>
    cases move with
    | guard => exact h
    | name | choice => exact h.bind _
    | pattern _ _ _ _ run _ | bound _ _ _ _ run _ _ => exact h.binding run
    | matching _ _ run => exact (matchInvariant TupleTargets (fun _ a => a)
        (fun _ x a => a.bind x) _ _).1 _ _ _ _ _ _ run h

private theorem selfFresh (c : Cx) (x : String) : "self" ≠ c.name x := by
  intro eq
  have dot : '.' ∈ "self".toList := by
    rw [eq,Cx.name,String.toList_append,String.toList_append]
    exact List.mem_append_left _ (List.mem_append_right _ (by decide))
  exact (by decide : '.' ∉ "self".toList) dot

private theorem stateFresh {st u k fn f} :
    Separate ((Cx.forCall st u k fn).bindState f) := by
  unfold Cx.bindState
  split
  · refine ⟨by simp [Cx.bindVar],?_⟩
    intro y x hit
    have eq := Prod.mk.inj (List.mem_singleton.mp hit)
    exact False.elim (selfFresh _ _ eq.2.symm)
  · exact ⟨fun x h => selfFresh _ x (Option.some.inj h),by simp⟩

theorem StmtPath.separate {st : St} {rs : BodyLimits.RequestRoots st} {e step d xs}
    (path : StmtPath rs e step d b xs n Γ c) : Separate c := by
  induction path with
  | root entry _ =>
    have req := entry.requested
    unfold BodyEntry.Requested at req
    split at req
    · rcases req with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · exact ⟨by simp,by simp⟩
      · exact stateFresh
    · rw [req.2]
      exact stateFresh
  | suffix _ _ move ih => exact ih.move move

private theorem stateSpare {st u k fn f} :
    Spare ((Cx.forCall st u k fn).bindState f) := by
  unfold Cx.bindState
  split
  · intro role _ j _
    refine ⟨by simp [Cx.bindVar],?_⟩
    intro x hit
    exact (generated_ne_state _ _).1 (congrArg Prod.snd (List.mem_singleton.mp hit))
  · intro role _ j _
    exact ⟨fun eq => (generated_ne_state _ _).1 (Option.some.inj eq.symm),by simp⟩

theorem StmtPath.spare {st : St} {rs : BodyLimits.RequestRoots st} {e step d xs}
    (path : StmtPath rs e step d b xs n Γ c) : Spare c := by
  induction path with
  | root entry _ =>
    have req := entry.requested
    unfold BodyEntry.Requested at req
    split at req
    · rcases req with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · intro _ _ _ _; exact ⟨by simp,by simp⟩
      · exact stateSpare
    · rw [req.2]
      exact stateSpare
  | suffix _ _ move ih => exact ih.move move

theorem Frame.retarget (frame : Frame b Γ c)
    (keep : ∀ {y : Var}, c.self = some y ∨ (∃ x, (x,y) ∈ c.locals) → Δ y = Γ y) :
    Frame b Δ c := by
  refine ⟨frame.unit,frame.owner,frame.active,frame.recording,?_,?_⟩
  · intro has
    obtain ⟨y,ty,get,layout,bound⟩ := frame.scope.receiver has
    exact ⟨y,ty,get,layout,(keep (.inl get)).trans bound⟩
  · intro x t o hit
    obtain ⟨y,ty,get,layout,bound⟩ := frame.scope.visible x t o hit
    refine ⟨y,ty,get,layout,(keep ?_).trans bound⟩
    rcases get with read | ⟨_,_,recv⟩
    · obtain ⟨a,b,h,_⟩ := List.lookup_eq_some_iff.mp read
      exact .inr ⟨x,by simp [h]⟩
    · exact .inl recv

theorem Frame.preserve (frame : Frame b Γ c) (ext : Preserves c Γ Δ) : Frame b Δ c := by
  apply frame.retarget
  intro y live
  apply ext
  rcases live with self | ⟨x,hit⟩
  · simp [Cx.live,self]
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,hit,rfl⟩))

theorem Frame.temp {role : String} {σ : Ty} (frame : Frame b Γ c) (space : Spare c)
    (kind : role = "l" ∨ role = "p") :
    Frame b (Γ.extend (c.temp role) σ) c.deeper := by
  obtain ⟨self,locals⟩ := space role kind c.tempDepth (Nat.le_refl _)
  have keep {y : Var} (h : c.self = some y ∨ ∃ x, (x,y) ∈ c.locals) :
      (Γ.extend (c.temp role) σ) y = Γ y := by
    have ne : y ≠ c.temp role := by
      intro eq
      subst y
      rcases h with he | ⟨x,mem⟩
      · exact self he
      · exact locals x mem
    simp [TyEnv.extend,ne]
  have h := frame.retarget keep
  exact ⟨h.unit,h.owner,h.active,h.recording,⟨h.scope.receiver,h.scope.visible⟩⟩

/-- A write at a source name can shadow only that name. The
continuation may have reused targets that are no longer live. -/
theorem Frame.installName {name : String} {t o σ}
    (h : Frame b Γ c) (sep : Separate c) (ext : Preserves c Γ Δ)
    (post : m = push b ⟨.source name,t,o⟩)
    (layout : Front.lay c.st Front.layDepth t = some σ) :
    Frame m (Δ.extend (c.name name) σ) (c.bind name) := by
  subst m
  refine ⟨h.unit,h.owner,h.active,h.recording,nameScope h.scope rfl layout ?_ ?_⟩
  · intro y self
    have ne : y ≠ c.name name := fun eq => sep.1 name (self.trans (congrArg some eq))
    rw [TyEnv.extend,ite_eq_right ne]
    exact ext y (by simp [Cx.live,self])
  · intro x y ne read
    have hit : (x,y) ∈ c.locals := by
      obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp read
      rw [eq]
      simp
    have diff : y ≠ c.name name := by
      intro eq
      subst y
      exact ne (sep.2 x name hit)
    rw [TyEnv.extend,ite_eq_right diff]
    exact ext y (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,hit,rfl⟩)))

theorem Frame.afterName {x : Ident} {path pat t o σ}
    (h : Frame b Γ c) (sep : Separate c)
    (run : (Check.letPatternAt n (.mk (.path ⟨[x],path⟩) pat) t o).run b = .ok ((),m))
    (layout : Front.lay c.st Front.layDepth t = some σ) :
    Frame m (Γ.extend (c.name x.text) σ) (c.bind x.text) := by
  cases n with
  | zero => rw [Check.letPatternAt.eq_1] at run; contradiction
  | succ n =>
    apply h.installName (o := o) sep (fun _ _ => rfl) _ layout
    rw [Check.letPatternAt] at run
    cases run
    rfl

theorem Frame.afterChoice {name : String} {t σ}
    (h : Frame b Γ c) (sep : Separate c) (ext : Preserves c Γ Δ)
    (run : (Check.bind name t).run b = .ok ((),m))
    (layout : Front.lay c.st Front.layDepth t = some σ) :
    Frame m (Δ.extend (c.name name) σ) (c.bind name) := by
  cases run
  exact h.installName (o := .none) sep ext rfl layout

/-- Map choices extend the target environment with picks. A suspended
caller can still name every source local and every checker alias. -/
private def Avoids (v : Var) (c : Cx) : Prop := v ∉ c.live

private theorem Avoids.bind {v} (h : Avoids v c) (x : String) (fresh : v ≠ c.name x) :
    Avoids v (c.bind x) := by
  simp only [Avoids,Cx.live,Cx.bind,Cx.bindVar,List.map_cons,List.cons_append,List.mem_cons,
    fresh,false_or] at *
  exact h

private theorem Avoids.binding {v p t σ bound} {r : PRes Φ}
    (h : Avoids v c) (name : ∀ x, v ≠ c.name x)
    (tuple : v ≠ c.deeper.temp "tuple") (localSlot : v ≠ c.temp "l")
    (run : matchBinding n c.deeper bound (c.temp "l") p t σ = .ok r) : Avoids v r.cx := by
  obtain ⟨self,_,_,all⟩ := planGood (P := fun _ y => v ≠ y) name tuple (fun _ => localSlot)
    (fun x y mem eq => h (by simp [Cx.live,List.mem_map]; exact .inl ⟨x,eq.symm ▸ mem⟩)) run
  have keep := congrArg Cx.reserved (bindingCaller run)
  change r.cx.reserved = c.reserved at keep
  unfold Avoids Cx.live at *
  rw [self,keep]
  intro hit
  rcases List.mem_append.mp hit with left | last
  · rcases List.mem_append.mp left with locals | recv
    · obtain ⟨⟨x,y⟩,mem,eq⟩ := List.mem_map.mp locals
      exact all x y mem eq.symm
    · exact h (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr recv))))
  · exact h (List.mem_append.mpr (.inr last))

private theorem StmtPath.unusedRole {st : St} {rs : BodyLimits.RequestRoots st} {e step d xs}
    (path : StmtPath rs e step d b xs n Γ c) (role suffix : String)
    (tuple : ∀ post, generated role suffix ≠ generated "tuple" post)
    (localSlot : ∀ post, generated role suffix ≠ generated "l" post) :
    generated role suffix ∉ c.live := by
  change Avoids _ _
  have root {st u k fn f} : Avoids (generated role suffix)
      ((Cx.forCall st u k fn).bindState f) := by
    unfold Cx.bindState
    split <;> simp [Avoids,Cx.live,Cx.bindVar,(generated_ne_state _ _).1]
  induction path with
  | root entry _ =>
    have req := entry.requested
    unfold BodyEntry.Requested at req
    split at req
    · rcases req with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · simp [Avoids,Cx.live]
      · exact root
    · rw [req.2]
      exact root
  | suffix _ _ move h =>
    cases move with
    | guard => exact h
    | name | choice => exact h.bind _ (generated_ne_source _ _ _ _)
    | pattern _ _ _ _ run _ | bound _ _ _ _ run _ _ =>
      apply h.binding (fun x => generated_ne_source _ _ _ x) _ _ run
      · exact tuple _
      · exact localSlot _
    | matching _ _ run =>
      exact (matchInvariant (Avoids (generated role suffix)) (fun _ a => a)
        (fun _ x a => a.bind x (generated_ne_source _ _ _ x)) _ _).1 _ _ _ _ _ _ run h

/-- Nested record updates may choose any deeper base slot. -/
theorem StmtPath.recordBaseFresh {st : St} {rs : BodyLimits.RequestRoots st} {e step d xs}
    (path : StmtPath rs e step d b xs n Γ c) (a : Cx) : a.temp "base" ∉ c.live := by
  apply path.unusedRole
  all_goals
    intro post eq
    have first := congrArg (fun v : String => v.toList[1]?) eq
    simp only [generated,String.toList_append] at first
    cases first

theorem StmtPath.pickFresh {st : St} {rs : BodyLimits.RequestRoots st} {e step d xs}
    (path : StmtPath rs e step d b xs n Γ c) (i : Nat) :
    c.temp s!"pick{i}" ∉ c.live := by
  apply path.unusedRole
  all_goals
    intro post eq
    have first := congrArg (fun v : String => v.toList[1]?) eq
    simp only [generated,String.toList_append] at first
    cases first

/-- A callee can have a different function name and depth. The
receiver role stays disjoint independently of that suffix. -/
theorem StmtPath.receiverFresh {st : St} {rs : BodyLimits.RequestRoots st} {e step d xs}
    (path : StmtPath rs e step d b xs n Γ c) (a : Cx) :
    a.temp "receiver" ∉ c.live := by
  apply path.unusedRole
  all_goals
    intro post eq
    have first := congrArg (fun v : String => v.toList[1]?) eq
    simp only [generated,String.toList_append] at first
    cases first

/-- A computed spread can put a map field one temporary deeper.
The entry role is free at either depth. -/
theorem StmtPath.entryFresh {st : St} {rs : BodyLimits.RequestRoots st} {e step d xs}
    (path : StmtPath rs e step d b xs n Γ c) (a : Cx) : a.temp "entry" ∉ c.live := by
  apply path.unusedRole
  all_goals
    intro post eq
    have first := congrArg (fun v : String => v.toList[1]?) eq
    simp only [generated,String.toList_append] at first
    cases first

/-- Ordered matching saves the scrutinee under ms. Flat matching
uses m for a sum suffix and p or ignore for the payload. -/
theorem StmtPath.matchFresh {st : St} {rs : BodyLimits.RequestRoots st} {e step d xs}
    (path : StmtPath rs e step d b xs n Γ c) :
    (∀ a : Cx, a.temp "ms" ∉ c.live) ∧ ∀ role ∈ ["m","ignore","p"], generated role ∉ c.live := by
  constructor
  · intro a
    apply path.unusedRole
    all_goals
      intro post eq
      have first := congrArg (fun v : String => v.toList[1]?) eq
      simp only [generated,String.toList_append] at first
      cases first
  · intro role mem
    apply path.unusedRole
    all_goals
      intro post eq
      have first := congrArg (fun v : String => v.toList[1]?) eq
      simp only [generated,String.toList_append] at first
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl <;> cases first

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
