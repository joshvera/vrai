import Pipeline.Surface.Tr.Whole.Records.BodyProvenance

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

private theorem matchSeparate (Φ : FnTyEnv) (n : Nat) :
    (∀ c p t σ v (r : PRes Φ), matchPat n c p t σ v = .ok r → Separate c → Separate r.cx) ∧
    (∀ c ts v ps (a r : PRes Φ), subPats n c ts v ps a = .ok r →
      Separate a.cx → Separate r.cx) ∧
    (∀ c x ts i fs ps σ v (r : PRes Φ), payload n c x ts i fs ps σ v = .ok r →
      Separate c → Separate r.cx) := by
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
          | solve | cases h <;> first | exact sep | exact sep.bind _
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
      exact sep

private def Good (c : Cx) (w : BindingWrite Φ) : Prop :=
  ∀ x, w.localEntry.2 = c.name x → w.localEntry.1 = x

private theorem partsGood {α : Type} {f : α → Except String (List (BindingWrite Φ))}
    {xs : List α} {ys : List (List (BindingWrite Φ))}
    (children : ∀ a ws, f a = .ok ws → ∀ w ∈ ws, Good c w) (ok : xs.mapM f = .ok ys) :
    ∀ w ∈ ys.flatten, Good c w := by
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

private theorem writesGood {root : Option Var} {p t σ v} {ws : List (BindingWrite Φ)}
    (fresh : ∀ x, root ≠ some (c.name x))
    (ok : bindingWrites n c root p t σ v = .ok ws) : ∀ w ∈ ws, Good c w := by
  induction n generalizing root p t σ ws with
  | zero => rw [bindingWrites] at ok; contradiction
  | succ n ih =>
    obtain ⟨kind,sp⟩ := p
    cases kind <;> rw [bindingWrites.eq_def] at ok <;> dsimp only at ok <;> try contradiction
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
              intro x eq
              cases root with
              | none => exact False.elim (Cx.temp_ne_name _ _ _ _ eq)
              | some y => exact False.elim (fresh x (congrArg some eq))
      · contradiction
    all_goals
      cases ok
      intro w mem
      obtain rfl := List.mem_singleton.mp mem
      intro x eq
      exact (String.append_right_inj (c.fn ++ ".")).mp eq

private theorem install {ws : List (BindingWrite Φ)} (h : Separate c)
    (good : ∀ w ∈ ws, Good c w) :
    Separate { c with locals := ws.foldl (fun ls w => w.localEntry :: ls) c.locals } := by
  refine ⟨h.1,?_⟩
  intro y x hit
  have start : (y,c.name x) ∈ c.locals → y = x := h.2 y x
  change (y,c.name x) ∈ ws.foldl _ c.locals at hit
  generalize c.locals = ls at hit start
  induction ws generalizing ls with
  | nil => exact start hit
  | cons w ws ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp good
    refine ih rest _ hit ?_
    intro seen
    rcases List.mem_cons.mp seen with eq | old
    · exact (congrArg Prod.fst eq).trans (head x (congrArg Prod.snd eq.symm))
    · exact start old

theorem Separate.binding {p t σ bound} {r : PRes Φ}
    (h : Separate c)
    (run : matchBinding n c.deeper bound (c.temp "l") p t σ = .ok r) : Separate r.cx := by
  simp only [matchBinding,Bind.bind,Except.bind,pure,Except.pure] at run
  split at run
  · contradiction
  · rename_i ws ok
    cases run
    have good := writesGood (fun x => fun eq => Cx.temp_ne_name c c.deeper "l" x
      (Option.some.inj eq)) ok
    apply install (c := c.deeper) h
    split
    · exact good
    · rw [List.forall_mem_cons]
      exact ⟨fun x eq => False.elim (Cx.temp_ne_name _ _ _ _ eq),good⟩
    · exact good

theorem Separate.move {j step stmt cost c'} (h : Separate c)
    (edge : Move Γ c j m step stmt cost Δ c') : Separate c' := by
  cases edge with
  | guard => exact h
  | name | choice => exact h.bind _
  | pattern _ _ _ _ run _ | bound _ _ _ _ run _ _ => exact h.binding run
  | matching _ _ run => exact (matchSeparate _ _).1 _ _ _ _ _ _ run h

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
    have eq := BodyBindings.patternRun run
    simpa [BodyBindings.writes,Check.pathText] using eq

theorem Frame.afterChoice {name : String} {t σ}
    (h : Frame b Γ c) (sep : Separate c) (ext : Preserves c Γ Δ)
    (run : (Check.bind name t).run b = .ok ((),m))
    (layout : Front.lay c.st Front.layDepth t = some σ) :
    Frame m (Δ.extend (c.name name) σ) (c.bind name) := by
  cases run
  exact h.installName (o := .none) sep ext rfl layout

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
