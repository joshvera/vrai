import Pipeline.Surface.Tr.FragmentActionTerms

/-! # Experimental F0019 / #248, action bodies on the final checker state -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Action
open _root_.Surface _root_.Surface.Check TypedTLA Capture

variable {s : Schema} {h : Header} {st last : St} {id : Nat} {next : Bool}
  {hs : List Header}

theorem Shape.leaf (a : Shape h id next) (n : Nat) (ref : FieldCopy.Base) {sp t}
    (sig : Signature s h) (loc : Syntax.Located h.2.span (.mk ref.kind sp))
    (leaf : StateLeaf (enterBody id h st) id (headerKey h) ref.kind t)
    (plain : NamedLt.Plain last)
    (name : let cx := context next h last
      match ref with
      | .receiver => True
      | .named x p => cx.resAtRec cx.unit p = some (.local_ x.text)) :
    ∃ v : Tm .empty (env next) .int,
      tr (n+2) .empty (env next) (context next h last) (.mk ref.kind sp) = .ok ⟨.int,v⟩ := by
  have no : NamedLt.Plain (context next h last).st := by
    rw [(context_frame _ _ _).1]; exact plain
  cases ref with
  | receiver =>
    cases leaf with
    | self has _ =>
      have present : h.2.selfParam.isSome = true := has
      obtain rfl := a.receiver present
      obtain ⟨self, someSelf⟩ := Option.isSome_iff_exists.mp present
      refine ⟨selfTerm, ?_⟩
      rw [FieldCopy.Base.kind, tr, no.want]
      simp only [context, ↓reduceIte, NamedLt.bound, Cx.bindState, someSelf]
      rfl
  | named x p =>
    obtain ⟨rfl, absent, y, ty, pos, one, eq⟩ := a.named sig loc leaf
    let cx := context true h last
    have res : cx.res p = .ok (.local_ x.text) := by
      have read : cx.resAtRec cx.unit p = some (.local_ x.text) := name
      rw [Cx.res, read]; rfl
    refine ⟨selfTerm, ?_⟩
    rw [FieldCopy.Base.kind, tr, no.want]
    simp only [trPath, Bind.bind, Except.bind]
    rw [res]
    dsimp only
    simp only [context, ↓reduceIte, NamedLt.bound, Cx.bindState, absent,
      one, Cx.bindVar, eq, List.lookup, beq_self_eq_true]
    rfl

def Translates (Γ : TyEnv) (cx : Cx) (body : _root_.Surface.Block) : Prop :=
  let .mk stmts tail _ := body
  ∃ a, trBlockA 1000 .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) stmts tail = .ok a

theorem Shape.identity (a : Shape h id next) (v : RecordingCase h)
    (ready : LoopReady s id (h :: hs) st)
    (read : Hits h (v.finish id st) (context next h last))
    (plain : NamedLt.Plain last) :
    Translates (env next) (context next h last) h.2.body := by
  obtain ⟨placed, input, sig, _⟩ := ready.inputs h (.head _)
  let cx := context next h last
  cases v with
  | predicate fn => cases fn.symm.trans a.act
  | @receiver _ has sp _ shape =>
    obtain ⟨v, trEq⟩ := a.leaf 996 .receiver sig (placed.tail shape)
      (st := st) (.self has (by simp [enterBody, bodyContext, has])) plain trivial
    rw [shape]
    refine ⟨Ta.ret v, ?_⟩
    rw [trBlockA.eq_def]
    change trA 999 .empty (env next) cx _ (Alg.act .empty .int) (Out.top .int)
      (.mk .selfValue sp) = _
    rw [trA.eq_def]
    change (do let t ← tr 998 .empty (env next) cx (.mk .selfValue sp)
               (Out.top (Φ := .empty) .int).k (env next) t) = _
    unfold FieldCopy.Base.kind at trEq
    rw [trEq]; rfl
  | @parameter _ x p sp _ shape =>
    have name : cx.resAtRec cx.unit p = some (.local_ x.text) := by
      have pos := (placed.tail shape).pathSpan
      have fresh := (ready.clear h (.head _) p pos).monoRes (headerKey h)
      rw [Std.HashMap.get?_eq_getElem?] at fresh
      have empty : (headerKey h, 0, p.lo, p.hi) ∉ st.monoRes := by
        simp [Std.HashMap.mem_iff_isSome_getElem?, fresh]
      apply read.res pos
      cases syn : lawCopy h.1 h.2 <;>
        simp only [RecordingCase.finish, leaveBody, saveType, saveLocal, enterBody, syn,
          ready.scope.plain.cur, Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_eq_getElem?,
          Std.HashMap.getElem?_insertIfNew, Std.HashMap.getElem?_insert, empty,
          beq_self_eq_true, not_false_eq_true, and_self]
    obtain ⟨v, trEq⟩ := a.leaf 996 (.named x p) sig (placed.tail shape)
      (param_leaf input a.act shape id st) plain name
    rw [shape]
    refine ⟨Ta.ret v, ?_⟩
    rw [trBlockA.eq_def]
    change trA 999 .empty (env next) cx _ (Alg.act .empty .int) (Out.top .int)
      (.mk (.path ⟨[x],p⟩) sp) = _
    rw [trA.eq_def]
    change (do let t ← tr 998 .empty (env next) cx (.mk (.path ⟨[x],p⟩) sp)
               (Out.top (Φ := .empty) .int).k (env next) t) = _
    unfold FieldCopy.Base.kind at trEq
    rw [trEq]; rfl

theorem Shape.body_of_reads (a : Shape h id next) {c : CoveredBody h} {owner key : String}
    (ready : LoopReady s id (h :: hs) st)
    (read : Hits h (c.finish id st) (context next h last))
    (fields : s.fields = [(key, .int)]) (plain : NamedLt.Plain last)
    (slot : last.types[id]? = some ⟨owner, .struct [⟨key, .int⟩]⟩) :
    Translates (env next) (context next h last) h.2.body := by
  obtain ⟨placed, input, sig, _⟩ := ready.inputs h (.head _)
  let cx := context next h last
  have layout : FieldLayout id cx owner key := by
    constructor <;> rw [show cx.st = last from (context_frame _ _ _).1] <;> assumption
  have label : ∀ {x ty}, s.fields = [(x, ty)] → x = key :=
    fun {_ _} eq => (Prod.mk.inj (List.cons.inj (eq.symm.trans fields)).1).1
  cases c with
  | comparison _ shape => cases shape.fn.symm.trans a.act
  | visit v => exact a.identity v ready read plain
  | literal r _ shape =>
    have name := label (r.inputs input shape).2
    rw [shape]
    unfold IntRecord.term at shape
    have loc := placed.tail shape
    have value : cx.tyAtRec cx.unit r.inner = some .int := by
      apply read.ty loc.one_field.1
      cases syn : lawCopy h.1 h.2 <;>
        simp only [CoveredBody.finish, IntRecord.finish, IntRecord.written, saveType, enterBody,
          syn, leaveBody, ready.scope.plain.cur, Bool.false_eq_true, ↓reduceIte,
          Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, Nat.ne_of_lt loc.one_field.2] <;>
        simp
    have outer : cx.tyAtRec cx.unit r.outer = some (.def_ id) := by
      apply read.ty loc.span
      cases syn : lawCopy h.1 h.2 <;>
        simp [CoveredBody.finish, IntRecord.finish, IntRecord.written, saveType, enterBody,
          syn, leaveBody, ready.scope.plain.cur]
    exact ⟨_, return_field 994 _ layout name outer (literal 993 _ layout.plain value)⟩
  | binding r _ shape =>
    have name := label (r.inputs input shape).2
    have saved := r.recorded ready shape
    rw [shape]
    unfold LocalRecord.body LocalRecord.binding IntRecord.localTerm at shape
    have tail := placed.tail shape
    have lit := read.ty (placed.let_record shape).1 saved.1
    have res := read.res tail.field_value.pathSpan saved.2.1
    have outer := read.ty tail.span saved.2.2.2
    simp only [Translates, LocalRecord.body]
    rw [trBlockA.eq_def]
    exact let_field 990 _ r.binder r.bindPath r.pat r.stmt r.recd.inner (x := r.x)
      (field := r.recd.field) layout name outer res rfl (literal 996 r.recd.value layout.plain lit)
  | copy r ref _ shape =>
    obtain ⟨_, ⟨_, eq⟩, leaves⟩ := r.inputs ref placed sig input shape
    have name := label eq
    have saved := r.recorded ref ready shape .int
    rw [shape]
    unfold FieldCopy.body FieldCopy.binding FieldCopy.term at shape
    have tail := placed.tail shape
    have loc := (placed.let_projection shape).1.projection.1
    have ty := read.ty loc.span saved.1
    have res := read.res tail.field_value.pathSpan saved.2.2.2.2.1
    have outer := read.ty tail.span saved.2.2.2.1
    have base := a.leaf 993 ref sig loc (leaves id st) plain
    obtain ⟨v, term⟩ := base (by
      cases ref with
      | receiver => trivial
      | named x p => exact read.res loc.pathSpan saved.2.2.2.2.2)
    have src := project_field 995 (field := r.field) r.proj layout name
      (e := .mk ref.kind r.base) ty term
    simp only [Translates, FieldCopy.body]
    rw [trBlockA.eq_def]
    exact let_field 990 _ r.binder r.bindPath r.pat r.stmt r.inner (x := r.x)
      (field := ⟨r.field.text, r.label⟩) layout name outer res rfl src

theorem Active.leaf (a : Active h id next) (n : Nat) (ref : FieldCopy.Base) {sp t}
    (sig : Signature s h) (loc : Syntax.Located h.2.span (.mk ref.kind sp))
    (leaf : StateLeaf (enterBody id h st) id (headerKey h) ref.kind t)
    (plain : NamedLt.Plain last)
    (name : let cx := context next h last
      match ref with
      | .receiver => True
      | .named x p => cx.resAtRec cx.unit p = some (.local_ x.text)) :
    ∃ v : Tm .empty (env next) .int,
      tr (n+2) .empty (env next) (context next h last) (.mk ref.kind sp) = .ok ⟨.int,v⟩ :=
  a.shape.leaf n ref sig loc leaf plain name

theorem Active.identity (a : Active h id next) (v : RecordingCase h)
    (ready : LoopReady s id (h :: hs) st)
    (read : Reads h (v.finish id st) (context next h last))
    (plain : NamedLt.Plain last) :
    Translates (env next) (context next h last) h.2.body :=
  a.shape.identity v ready (read.hits a.ordinary) plain

theorem Active.body_of_reads (a : Active h id next) {c : CoveredBody h} {owner key : String}
    (ready : LoopReady s id (h :: hs) st)
    (read : Reads h (c.finish id st) (context next h last))
    (fields : s.fields = [(key, .int)]) (plain : NamedLt.Plain last)
    (slot : last.types[id]? = some ⟨owner, .struct [⟨key, .int⟩]⟩) :
    Translates (env next) (context next h last) h.2.body :=
  a.shape.body_of_reads ready (read.hits a.ordinary) fields plain slot

theorem Active.body (a : Active h id next) {c : CoveredBody h} (site : Site s id h c last)
    (fields : s.fields = [("n", .int)]) (plain : NamedLt.Plain last)
    (slot : last.types[id]? = some ⟨"S", state⟩) :
    Translates (env next) (context next h last) h.2.body := by
  obtain ⟨t, _, ready, keep⟩ := site.visit
  exact a.body_of_reads (owner := "S") ready (a.reads c ready keep) fields plain slot

theorem step_of_body (plain : NamedLt.Plain last)
    (body : Translates (env next) (context next h last) h.2.body) :
    ∃ t, stepActOf last .int (h.2, 0, headerKey h) (env next) next = .ok t := by
  have checked : (NamedLt.context h last).checkedState h.2 = .ok (NamedLt.bound h last) := by
    simp only [Cx.checkedState, NamedLt.context, plain.effects]; rfl
  unfold stepActOf stepIn
  generalize eq : trBlockA 1000 = block
  unfold Translates at body
  cases shape : h.2.body with
  | mk stmts tail sp =>
    rw [shape, eq] at body
    unfold NamedLt.context at checked
    cases next <;>
      simp only [Bool.false_eq_true, ↓reduceIte, checked, shape, Steps.act,
        Bind.bind, Except.bind] <;> exact body

theorem Active.translate (a : Active h id next) {c : CoveredBody h} (site : Site s id h c last)
    (fields : s.fields = [("n", .int)]) (plain : NamedLt.Plain last)
    (slot : last.types[id]? = some ⟨"S", state⟩) :
    ∃ t, stepActOf last .int (h.2, 0, headerKey h) (env next) next = .ok t := by
  exact step_of_body plain (a.body site fields plain slot)

end Pipeline.Surface.Tr.Fragment.Witness.Action
