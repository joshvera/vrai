import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinders

/-! F0019, #440. Tuple map keys made of individual names. These are
the projections in the second mapOf scope, after checking the key.
They never dispatch a tuple pattern or enumerate a domain. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {kt vt τ : Ty} {st before after : St} {rs : BodyLimits.RequestRoots st}

variable {value : SExpr} {names : List String} {cs : List Check.Ty}
  {ts : List Ty} {base : Cx}

def keyWrites (pairs : List (String × Check.Ty)) : Check.M Unit := do
  for (name,t) in pairs do Check.bind name t

private theorem keyCons {x : String} {t : Check.Ty}
    (run : (keyWrites ((x :: names).zip (t :: cs))).run before = .ok ((),after)) :
    ∃ s, (Check.bind x t).run before = .ok ((),s) ∧
      (keyWrites (names.zip cs)).run s = .ok ((),after) := by
  have eq : keyWrites ((x :: names).zip (t :: cs)) =
      (Check.bind x t >>= fun _ => keyWrites (names.zip cs)) := by
    simp only [keyWrites,List.zip_cons_cons,List.forIn_cons,bind_assoc,pure_bind] <;> rfl
  rw [eq] at run
  obtain ⟨_,s,head,tail⟩ := BodyHistory.bindRun run
  exact ⟨s,head,tail⟩

/-- Consume one actual checker write for each projected field. A source
name can overwrite a prior source name but cannot overwrite mapKey.
The empty list still spends one dispatch before the value. -/
theorem keyFields {i : Nat}
    (frame : BodyStmt.Frame before Γ cx) (sep : BodyStmt.Separate cx)
    (read : Γ (base.temp "mapKey") = some (Front.tupTy ts))
    (arity : names.length = cs.length)
    (layout : ∀ j t, cs[j]? = some t →
      ∃ σ, ts[i+j]? = some σ ∧ Front.lay cx.st Front.layDepth t = some σ)
    (run : (keyWrites (names.zip cs)).run before = .ok ((),after))
    (child : ∀ Δ c, BodyStmt.Frame after Δ c → BodyStmt.Separate c →
      c.st = cx.st → c.key = cx.key → c.recs = cx.recs →
      Δ (base.temp "mapKey") = some (Front.tupTy ts) →
      ∃ u, trAt k Φ Δ c vt value = .ok u) :
    ∃ u, trBinds (k+names.length+1) Φ Γ cx vt ts (base.temp "mapKey")
      ((names.zipIdx i).map fun (x,j) => (j,x)) value = .ok u := by
  induction names generalizing i cs before Γ cx with
  | nil =>
    cases cs with
    | cons => contradiction
    | nil =>
      cases run
      rw [List.length_nil,List.zipIdx_nil,List.map_nil,trBinds.eq_def]
      exact child Γ cx frame sep rfl rfl rfl read
  | cons x names ih =>
    cases cs with
    | nil => contradiction
    | cons t cs =>
      obtain ⟨s,write,rest⟩ := keyCons run
      obtain ⟨σ,item,lay⟩ := layout 0 t rfl
      obtain ⟨pv,hit⟩ := BodyStmt.Guard.variableRead (Φ := Φ) read
      obtain ⟨field,project⟩ := BodyExpr.fieldAt (i := i) item pv
      have post := frame.afterChoice (Δ := Γ) sep (fun _ _ => rfl) write lay
      have kept : Γ.extend (cx.name x) σ (base.temp "mapKey") = some (Front.tupTy ts) := by
        rw [TyEnv.extend,if_neg (Cx.temp_ne_name ..),read]
      obtain ⟨u,tail⟩ := ih (i := i+1) post (sep.bind x) kept (Nat.succ.inj arity)
        (by
          intro j a pos
          rw [show i+1+j = i+(j+1) by omega]
          exact layout (j+1) a pos) rest child
      rw [List.length_cons,List.zipIdx_cons,List.map_cons,trBinds.eq_def]
      simp only [Nat.add_succ,hit,project,tail,Bind.bind,Except.bind,pure,Except.pure]
      exact ⟨_,rfl⟩

/-- The checker slot is an alias of the key temporary. It is installed
even if a later source component is itself spelled "(key)". -/
theorem keyFrame {t : Check.Ty}
    (frame : BodyStmt.Frame before Γ cx) (sep : BodyStmt.Separate cx)
    (free : cx.temp "mapKey" ∉ cx.live)
    (write : (Check.bind "(key)" t).run before = .ok ((),after))
    (layout : Front.lay cx.st Front.layDepth t = some kt) :
    BodyStmt.Frame after (Γ.extend (cx.temp "mapKey") kt)
        (cx.deeper.bindVar BindingOrigin.key.name (cx.temp "mapKey")) ∧
      BodyStmt.Separate (cx.deeper.bindVar BindingOrigin.key.name (cx.temp "mapKey")) := by
  cases write
  refine ⟨⟨frame.unit,frame.owner,frame.active,frame.recording,?_⟩,sep.1,?_⟩
  · refine BodyStmt.writeScope (Γ := Γ) (c := cx.deeper) (w := ⟨.key,t,.none⟩)
      ⟨frame.scope.receiver,frame.scope.visible⟩ rfl layout (by simp [TyEnv.extend]) ?_ ?_
    · intro y receiver
      have ne : y ≠ cx.temp "mapKey" := by
        intro eq
        apply free
        change cx.self = some y at receiver
        simp [Cx.live,receiver,eq]
      simp [TyEnv.extend,ne]
    · intro name y _ hit
      have ne : y ≠ cx.temp "mapKey" := by
        intro eq
        apply free
        obtain ⟨_,_,h,_⟩ := List.lookup_eq_some_iff.mp hit
        have mem : (name,y) ∈ cx.locals := by
          change (name,y) ∈ cx.deeper.locals
          simp [h]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,eq⟩))
      simp [TyEnv.extend,ne]
  · intro y x hit
    rcases List.mem_cons.mp hit with eq | old
    · exact False.elim (Cx.temp_ne_name cx cx "mapKey" x (Prod.mk.inj eq).2.symm)
    · exact sep.2 _ _ old

theorem keyBody
    (frame : BodyStmt.Frame before Γ cx) (sep : BodyStmt.Separate cx)
    (free : cx.temp "mapKey" ∉ cx.live)
    (arity : names.length = cs.length)
    (layout : Front.lay cx.st Front.layDepth (.tuple cs) = some kt)
    {m : St} (write : (Check.bind "(key)" (.tuple cs)).run before = .ok ((),m))
    (run : (keyWrites (names.zip cs)).run m = .ok ((),after))
    (child : ∀ Δ c, BodyStmt.Frame after Δ c → BodyStmt.Separate c →
      c.st = cx.st → c.key = cx.key → c.recs = cx.recs →
      Δ (cx.temp "mapKey") = some kt → ∃ u, trAt k Φ Δ c vt value = .ok u) :
    ∃ ts u, kt = Front.tupTy ts ∧ cs.mapM cx.lay = .ok ts ∧
      trBinds (k+names.length+1) Φ (Γ.extend (cx.temp "mapKey") kt)
        (cx.deeper.bindVar BindingOrigin.key.name (cx.temp "mapKey")) vt ts (cx.temp "mapKey")
        (names.zipIdx.map fun (x,j) => (j,x)) value = .ok u := by
  obtain ⟨ts,rfl,mapped,fields⟩ := BodyStmt.Guard.tupleLayout (a := cx) layout
  obtain ⟨post,sep'⟩ := keyFrame frame sep free write layout
  obtain ⟨u,hit⟩ := keyFields (base := cx) (i := 0) (ts := ts) post sep'
    (by simp [TyEnv.extend]) arity (by
      intro j t item
      rw [Nat.zero_add]
      exact fields j t item) run child
  exact ⟨ts,u,rfl,mapped,hit⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
