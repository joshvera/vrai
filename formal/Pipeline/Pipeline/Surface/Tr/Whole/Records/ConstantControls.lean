import Pipeline.Surface.Tr.Whole.Records.ConstantFrame
import Pipeline.Surface.Tr.Families.Records

/-! A body rule for an explicit, one-field integer record initializer.
The two sibling instantiations differ only in the model-supplied number. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Constants
open _root_.Surface TypedTLA
open Whole2 (Ref)

variable {ds : List Atoms.Binding} {cs : List Binding} {cx : Cx}
  {b : Binding} {sp : Span} {x : Ident} {uses : List Site} {v : Value}
  {k : Nat} {p : Input} {g : Graph} {m : String}

theorem initial {r : Ref} {st : Check.St} {owner : String} {id : Nat}
    {field : Ident} {path loc outer num} {n : Int}
    (plain : NamedLt.Plain st) (tables : Atoms.Tables st ds)
    (slots : ∀ d ∈ cs, Slot st d) (mem : b ∈ cs)
    (body : r.decl.body =
      .mk [] (.mk (.struct path [] [(field,some (pathAt x sp))] none) loc) outer)
    (shape : (r.cx st).tyAtRec r.unit loc = some (.def_ id))
    (record : st.types[id]? = some ⟨owner,.struct [⟨field.text,.int⟩]⟩)
    (name : x.text = b.key) (bound : b.value = .mk (.int n) num)
    (use : Resolved ⟨r.cx st,sp,b,992,.number n⟩)
    (literal : (own (r.cx st) b).tyAtRec 0 num = some .int) :
    stepActOf st .int r.resolved (fun _ => none) false = .ok (Ta.ret (Tm.intLit n)) := by
  let c := r.cx st
  let Δ : TyEnv := fun _ => none
  have src : Source ds cs (own c b) 990 b.value (.number n) [] := by
    rw [bound]
    exact .number literal
  have read := Source.ref (x := x) mem name use src
  have dest : trDest 996 .empty Δ c .int .int (pathAt x sp) = .ok (Tm.intLit n) :=
    (read.sound plain tables slots).1.dest plain _ _
  have lay : Front.lay st Front.layDepth (.def_ id) = some .int := by
    rw [Front.layDepth,Front.lay]
    simp only [plain.clear,record]
    rfl
  have layout : Families.Records.Layout c loc id owner [⟨field.text,.int⟩] [.int] :=
    ⟨plain.want _,by rw [Cx.checkTy]; erw [shape]; rfl,by rw [Cx.lay]; erw [lay]; rfl,record,rfl⟩
  have hit := Families.Records.construct (gs := [(field,some (pathAt x sp))]) layout
    (.cons (.explicit (x := field) (by simp) dest) .nil) path []
  simp only [stepActOf,stepIn,Ref.resolved,Bool.false_eq_true,↓reduceIte,pure,Except.pure,
    Bind.bind,Except.bind,body]
  change trBlockA 1000 .empty Δ c _ (Alg.act .empty .int) (Out.top .int) [] _ = _
  rw [trBlockA.eq_def]
  change trA 999 .empty Δ c _ (Alg.act .empty .int) (Out.top .int) _ = _
  rw [trA.eq_def]
  dsimp only
  erw [hit]
  rfl

theorem siblings :
    (Ta.ret (Φ := .empty) (Γ := fun _ => none) (Tm.intLit 1)).a ≠
    (Ta.ret (Φ := .empty) (Γ := fun _ => none) (Tm.intLit 2)).a := by decide

theorem rejectsMissing (missing : bindings p.st.model.entries = []) :
    ¬ FromConstants ds cs g m p := by
  intro h
  exact h.present (by simpa [missing] using h.inventory.symm)

theorem rejectsDuplicate (duplicate : ¬ (cs.map (·.key)).Nodup) :
    ¬ FromConstants ds cs g m p := fun h => duplicate h.unique

theorem rejectsRequest (extra : requests p.st.model.entries ≠ p.entries) :
    ¬ FromConstants ds cs g m p := fun h => extra h.rest

theorem rejectsDefinition {d : Check.ConstDef} (mem : b ∈ cs)
    (hit : p.st.consts.get? b.key = some d) (wrong : d ≠ b.definition) :
    ¬ FromConstants ds cs g m p :=
  fun h => wrong (Option.some.inj (hit.symm.trans (h.slots b mem).source))

theorem rejectsType (mem : b ∈ cs) (wrong : p.st.constTys.get? b.key ≠ some b.ty) :
    ¬ FromConstants ds cs g m p := fun h => wrong (h.slots b mem).declared

theorem rejectsShadow (localHit : cx.resAtRec cx.unit sp = some (.local_ x.text)) :
    ¬ Resolved ⟨cx,sp,b,k,v⟩ := by
  intro h
  cases Option.some.inj (localHit.symm.trans h.resolution)

theorem rejectsUseType (wrong : cx.tyAtRec cx.unit sp ≠ some b.ty) :
    ¬ Resolved ⟨cx,sp,b,k,v⟩ := fun h => wrong h.type

theorem rejectsLabel {id i : Nat} (wrong : ∀ d ∈ ds, d.id = id → d.labels[i]? ≠ some x.text) :
    ¬ Label ds cx id i x sp := by
  intro h
  obtain ⟨d,mem,ty,hit⟩ := h.position
  exact wrong d mem ty hit

theorem rejectsActive (active : cx.consts.contains b.key = true) :
    ¬ Resolved ⟨cx,sp,b,k,v⟩ := by
  intro h
  cases active.symm.trans h.inactive

theorem rejectsOmission (resolved : cx.resAtRec cx.unit sp = some (.const b.key)) :
    ¬ Source ds cs cx k (pathAt x sp) v [] := by
  intro h
  cases h with
  | label h => cases Option.some.inj (resolved.symm.trans h.resolution)

theorem rejectsSilentPath (resolved : cx.resAtRec cx.unit sp = some (.const b.key)) :
    ¬ Walk ds cs cx k (pathAt x sp) [] := by
  intro h
  cases h with
  | leaf h => exact rejectsOmission resolved h
  | localName res _ _ => cases Option.some.inj (resolved.symm.trans res)

/-- At four steps the nested value would have to be translated with zero fuel. -/
theorem rejectsFour (resolved : cx.resAtRec cx.unit sp = some (.const b.key)) :
    ¬ Source ds cs cx 4 (pathAt x sp) v uses := by
  intro h
  cases h with
  | label h => cases Option.some.inj (resolved.symm.trans h.resolution)
  | ref _ _ _ child => cases child

end Pipeline.Surface.Tr.Fragment.Whole.Records.Constants
