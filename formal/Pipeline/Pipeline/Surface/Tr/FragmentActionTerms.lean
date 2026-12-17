import Pipeline.Surface.Tr.FragmentActionReads

/-! # Experimental F0019 / #248, translating singleton actions at arbitrary source spans -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Action
open _root_.Surface _root_.Surface.Check TypedTLA Capture

variable {Γ : TyEnv} {cx : Cx} {id : Nat}

structure Layout (id : Nat) (cx : Cx) : Prop where
  plain : NamedLt.Plain cx.st
  slot : cx.st.types[id]? = some ⟨"S", state⟩

theorem literal (n : Nat) (v : Int) {sp : Span} (plain : NamedLt.Plain cx.st)
    (ty : cx.tyAtRec cx.unit sp = some .int) :
    tr (n+1) .empty Γ cx (.mk (.int v) sp) = .ok ⟨.int, Tm.intLit v⟩ := by
  have bv : bvAt cx sp = none := by rw [bvAt, ty]; rfl
  rw [tr, plain.want]
  simp only [bv]
  rfl

/-- The singleton Int field need not have the witness's spelling. -/
structure FieldLayout (id : Nat) (cx : Cx) (owner key : String) : Prop where
  plain : NamedLt.Plain cx.st
  slot : cx.st.types[id]? = some ⟨owner, .struct [⟨key, .int⟩]⟩

variable {ownerName key : String}

theorem lay_field {st : St} (clear : st.opaqueTys = [])
    (slot : st.types[id]? = some ⟨ownerName, .struct [⟨key, .int⟩]⟩) (n : Nat) :
    Front.lay st (n + 3) (.def_ id) = some .int := by
  rw [Front.lay, clear]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, slot,
    Bind.bind, Option.bind, List.map_cons, List.map_nil]
  rw [Front.layAll, Front.lay, Front.layAll]
  rfl

theorem return_field (n : Nat) (owner : _root_.Surface.Path) {field : Ident} {sp : Span}
    {e : SExpr} {t : Tm .empty Γ .int} (layout : FieldLayout id cx ownerName key)
    (label : field.text = key) (ty : cx.tyAtRec cx.unit sp = some (.def_ id))
    (value : tr n .empty Γ cx e = .ok ⟨.int, t⟩) :
    trBlockA (n+6) .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) []
      (.mk (.struct owner [] [(field, some e)] none) sp) = .ok (Ta.ret t) := by
  have fields : trFields (n+3) .empty Γ cx [⟨key, .int⟩] [.int] [(field, some e)] none =
      .ok [⟨.int, t⟩] := by
    rw [trFields]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.zipIdx_cons, List.zipIdx_nil,
      List.mapM_cons, List.find?_cons, label, beq_self_eq_true, field_value n value]
    rfl
  have lay : cx.lay (.def_ id) = .ok .int := by
    unfold Cx.lay
    rw [show Front.lay cx.st Front.layDepth (.def_ id) = some .int from
      lay_field layout.plain.clear layout.slot (Front.layDepth - 3)]
    rfl
  have recorded : cx.checkTy sp = .ok (.def_ id) := by rw [Cx.checkTy, ty]; rfl
  have laid : ([⟨key, .int⟩] : List Check.Field).mapM (cx.lay ·.ty) = .ok [.int] := by rfl
  let recd : SExpr := .mk (.struct owner [] [(field, some e)] none) sp
  have term : tr (n+4) .empty Γ cx recd = .ok ⟨.int, t⟩ := by
    unfold recd
    rw [tr, layout.plain.want]
    simp only [recorded, Bind.bind, Except.bind, lay, layout.slot, laid, fields]
    rfl
  rw [trBlockA.eq_def]
  change trA (n+5) .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) recd = _
  rw [trA.eq_def]
  change (do let v ← tr (n+4) .empty Γ cx recd
             (Out.top (Φ := .empty) .int).k Γ v) = _
  rw [term]
  rfl

theorem return_struct (n : Nat) (owner : _root_.Surface.Path) {field : Ident} {sp : Span}
    {e : SExpr} {t : Tm .empty Γ .int} (layout : Layout id cx)
    (label : field.text = "n") (ty : cx.tyAtRec cx.unit sp = some (.def_ id))
    (value : tr n .empty Γ cx e = .ok ⟨.int, t⟩) :
    trBlockA (n+6) .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) []
      (.mk (.struct owner [] [(field, some e)] none) sp) = .ok (Ta.ret t) :=
  return_field n owner (id := id) (ownerName := "S") (key := "n")
    ⟨layout.plain, layout.slot⟩ label ty value

theorem local_value_exact (n : Nat) (Γ : TyEnv) {x : Ident} {p : Span} (sp : Span)
    (plain : NamedLt.Plain cx.st) (hit : cx.resAtRec cx.unit p = some (.local_ x.text)) :
    tr (n+2) .empty (Γ.extend (cx.name x.text) .int) (cx.bind x.text)
      (.mk (.path ⟨[x],p⟩) sp) =
        .ok ⟨.int, ⟨.var (cx.name x.text), .var (by simp [TyEnv.extend])⟩⟩ := by
  let env' := Γ.extend (cx.name x.text) .int
  have found : env' (cx.name x.text) = some .int := by simp [env', TyEnv.extend]
  let t : Tm .empty env' .int := ⟨.var (cx.name x.text), .var found⟩
  have v : Tm.var (Φ := .empty) (Γ := env') (cx.name x.text) = .ok ⟨.int,t⟩ := by
    unfold Tm.var
    split <;> rename_i he <;> rw [found] at he
    · cases he; rfl
    · contradiction
  have no : NamedLt.Plain (cx.bind x.text).st := plain
  have resolved : (cx.bind x.text).res p = .ok (.local_ x.text) := by
    have read : (cx.bind x.text).resAtRec (cx.bind x.text).unit p = some (.local_ x.text) := hit
    rw [Cx.res, read]; rfl
  rw [tr, no.want]
  simp only [trPath, Bind.bind, Except.bind, resolved]
  simp only [Cx.bind, Cx.bindVar, List.lookup,
    beq_self_eq_true]
  exact v

theorem local_value (n : Nat) (Γ : TyEnv) {x : Ident} {p : Span} (sp : Span)
    (plain : NamedLt.Plain cx.st) (hit : cx.resAtRec cx.unit p = some (.local_ x.text)) :
    ∃ t : Tm .empty (Γ.extend (cx.name x.text) .int) .int,
      tr (n+2) .empty (Γ.extend (cx.name x.text) .int) (cx.bind x.text)
        (.mk (.path ⟨[x],p⟩) sp) = .ok ⟨.int, t⟩ :=
  ⟨_,local_value_exact n Γ (x := x) sp plain hit⟩

/-- Common continuation of literal and projection bindings. The body
sees the new local even when it shadows the state parameter. -/
theorem let_field (n : Nat) (owner : _root_.Surface.Path)
    (binder bindPath pat stmt inner : Span) {x field : Ident} {p outer : Span}
    {e : SExpr} {t : Tm .empty Γ .int} (layout : FieldLayout id cx ownerName key)
    (label : field.text = key) (ty : cx.tyAtRec cx.unit outer = some (.def_ id))
    (hit : cx.resAtRec cx.unit p = some (.local_ x.text))
    (ordinary : calledAction cx e = none)
    (value : tr (n+7) .empty Γ cx e = .ok ⟨.int,t⟩) :
    ∃ a, trLet (n+9) .empty Γ cx _ (Alg.act .empty .int) (Out.top .int)
      [.let_ (.mk (.path ⟨[⟨x.text, binder⟩], bindPath⟩) pat) none e stmt]
      (.mk (.struct owner [] [(field, some (.mk (.path ⟨[x],p⟩) inner))] none) outer) = .ok a := by
  obtain ⟨_, localEq⟩ := local_value n Γ (x := x) inner layout.plain hit
  have tail := return_field (n+2) owner (field := field) (sp := outer)
    (id := id) (ownerName := ownerName) (cx := cx.bind x.text) ⟨layout.plain, layout.slot⟩ label ty localEq
  have init : trLetValue (n+8) .empty Γ cx none e = .ok ⟨.int,t⟩ := by
    rw [trLetValue.eq_def]; exact value
  rw [trLet.eq_def]
  simp only [ordinary, init, Bind.bind, Except.bind]
  erw [tail]
  exact ⟨_, rfl⟩

theorem let_record (n : Nat) (owner : _root_.Surface.Path)
    (binder bindPath pat stmt inner : Span) {x field : Ident} {p outer : Span}
    {e : SExpr} {t : Tm .empty Γ .int} (layout : Layout id cx)
    (label : field.text = "n") (ty : cx.tyAtRec cx.unit outer = some (.def_ id))
    (hit : cx.resAtRec cx.unit p = some (.local_ x.text))
    (ordinary : calledAction cx e = none)
    (value : tr (n+7) .empty Γ cx e = .ok ⟨.int,t⟩) :
    ∃ a, trLet (n+9) .empty Γ cx _ (Alg.act .empty .int) (Out.top .int)
      [.let_ (.mk (.path ⟨[⟨x.text, binder⟩], bindPath⟩) pat) none e stmt]
      (.mk (.struct owner [] [(field, some (.mk (.path ⟨[x],p⟩) inner))] none) outer) = .ok a :=
  let_field n owner binder bindPath pat stmt inner (id := id) (ownerName := "S") (key := "n")
    ⟨layout.plain, layout.slot⟩ label ty hit ordinary value

theorem project_field (n : Nat) {field : Ident} (sp : Span)
    {e : SExpr} {t : Tm .empty Γ .int} (layout : FieldLayout id cx ownerName key)
    (label : field.text = key) (ty : cx.tyAtRec cx.unit e.sp = some (.def_ id))
    (value : tr n .empty Γ cx e = .ok ⟨.int,t⟩) :
    tr (n+2) .empty Γ cx (.mk (.field e field) sp) = .ok ⟨.int,t⟩ := by
  have recorded : cx.checkTy e.sp = .ok (.def_ id) := by rw [Cx.checkTy, ty]; rfl
  have fields : cx.structFields (.def_ id) = .ok [⟨key, .int⟩] := by
    rw [Cx.structFields, layout.slot]; rfl
  have handler : readsHandler cx (.def_ id) = .ok () := by
    rw [readsHandler, layout.plain.clear]; rfl
  have laid : ([⟨key, .int⟩] : List Check.Field).mapM (cx.lay ·.ty) = .ok [.int] := by rfl
  have base := at_int n value
  rw [tr, layout.plain.want]
  simp only [recorded, Bind.bind, Except.bind, handler, fields, laid, label]
  erw [base]
  simp only [List.findIdx?_cons, beq_self_eq_true, ↓reduceIte]
  rfl

theorem projection (n : Nat) {field : Ident} (sp : Span)
    {e : SExpr} {t : Tm .empty Γ .int} (layout : Layout id cx)
    (label : field.text = "n") (ty : cx.tyAtRec cx.unit e.sp = some (.def_ id))
    (value : tr n .empty Γ cx e = .ok ⟨.int,t⟩) :
    tr (n+2) .empty Γ cx (.mk (.field e field) sp) = .ok ⟨.int,t⟩ :=
  project_field n sp (id := id) (ownerName := "S") (key := "n")
    ⟨layout.plain, layout.slot⟩ label ty value

end Pipeline.Surface.Tr.Fragment.Witness.Action
