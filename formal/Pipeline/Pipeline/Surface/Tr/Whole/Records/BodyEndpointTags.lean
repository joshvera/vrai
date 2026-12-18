import Pipeline.Surface.Tr.Whole.Records.BodyEndpointDeclarationDispatch

/-! F0019, #440. A constructor resolution can precede the fill of its
type. Track a local row or a published index until the registry is
complete. A later reader can inherit either kind of resolution. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstructorHistory
open _root_.Surface
open _root_.Surface.Check (St M Res)
open BodyHistory
open BodyExpr.Lexical (Keeps seq ret)
open BodyStmt.Guard (variants variantRun foundIndex)
variable {r s t : St} {ty : Check.Ty} {idx : Nat} {α : Type}

/-- Global registration publishes the index before installing the
row. An instance-local row instead has no global name. -/
def Known (s : St) (ty : Check.Ty) (idx : Nat) : Prop :=
  (∃ rows row, variants s ty = some rows ∧ rows[idx]? = some row) ∨
  ∃ id key, ty = .def_ id ∧ (id,idx) ∈ s.ctors.getD key []

theorem knownTag (hit : RecordVisit.Tag s ty idx) : Known s ty idx := by
  cases hit with
  | localIndex decl row => exact .inl ⟨_,_,decl,row⟩
  | globalIndex row => exact .inr ⟨_,_,rfl,Pass.Published.refl.singleton row⟩

theorem localRow {id : Nat} {cs : List Check.Ctor}
    (hit : variants s (.def_ id) = some cs) :
    ∃ name, s.types[id]? = some ⟨name,.variant cs⟩ := by
  simp only [variants] at hit
  by_cases lt : id < s.types.size
  · rw [getElem!_pos s.types id lt] at hit
    rw [Array.getElem?_eq_getElem lt]
    generalize s.types[id] = slot at *
    obtain ⟨name,kind⟩ := slot
    cases kind <;> try contradiction
    cases hit
    exact ⟨_,rfl⟩
  rw [getElem!_neg s.types id lt] at hit
  contradiction

theorem Known.keep (h : Known s ty idx)
    (rows : ∀ {id : Nat} {name head tail},
      s.types[id]? = some ⟨name,.variant (head :: tail)⟩ →
      t.types[id]? = some ⟨name,.variant (head :: tail)⟩)
    (pub : Pass.Published s.ctors t.ctors) : Known t ty idx := by
  rcases h with ⟨cs,row,hit,pos⟩ | ⟨id,key,rfl,hit⟩
  · refine .inl ⟨cs,row,?_,pos⟩
    cases ty <;> first | exact hit | contradiction | skip
    obtain ⟨_,slot⟩ := localRow hit
    cases cs with
    | nil => simp at pos
    | cons => simp only [variants,getElem!_def,rows slot]
  exact .inr ⟨id,key,rfl,pub key hit⟩

def Valid (s : St) : Prop :=
  (∀ p ty idx, s.resAt.get? p = some (.ctor ty idx) → Known s ty idx) ∧
  (∀ p ty idx, s.monoRes.get? p = some (.ctor ty idx) → Known s ty idx)

/-- Keep all tags available at entry, including one selected before
checking actual arguments but not yet written to the resolution map. -/
def Frame (r s : St) : Prop := Valid s ∧ ∀ ty idx, Known r ty idx → Known s ty idx

theorem Frame.refl (valid : Valid s) : Frame s s := ⟨valid,fun _ _ => id⟩

theorem Frame.trans (first : Frame r s) (last : Frame s t) : Frame r t :=
  ⟨last.1,fun ty idx h => last.2 ty idx (first.2 ty idx h)⟩

theorem Frame.move (h : Frame r s) (map : t.resAt = s.resAt) (mono : t.monoRes = s.monoRes)
    (rows : ∀ {id : Nat} {name head tail},
      s.types[id]? = some ⟨name,.variant (head :: tail)⟩ →
      t.types[id]? = some ⟨name,.variant (head :: tail)⟩)
    (pub : Pass.Published s.ctors t.ctors) : Frame r t := by
  refine ⟨?_,fun ty idx old => (h.2 ty idx old).keep rows pub⟩
  constructor <;> intro p ty idx hit
  · rw [map] at hit
    exact (h.1.1 _ _ _ hit).keep rows pub
  rw [mono] at hit
  exact (h.1.2 _ _ _ hit).keep rows pub

theorem Frame.push {row} (h : Frame r s) : Frame r {s with types := s.types.push row} := by
  refine h.move rfl rfl ?_ .refl
  intro id name head tail hit
  have lt := (Array.getElem?_eq_some_iff.mp hit).choose
  rw [Array.getElem?_push_lt lt,← Array.getElem?_eq_getElem lt]
  exact hit

theorem Frame.publish {k pair} (h : Frame r s) :
    Frame r {s with ctors := s.ctors.insert k (s.ctors.getD k [] ++ [pair])} :=
  h.move rfl rfl (fun hit => hit) .insert

theorem Frame.fill {id name kind} (h : Frame r s) (empty : Pass.Reserved s.types id name) :
    Frame r {s with types := s.types.modify id fun d => {d with kind := kind}} := by
  refine h.move rfl rfl ?_ .refl
  intro j label head tail hit
  have ne : id ≠ j := by
    rintro rfl
    obtain ⟨_,slot,blank⟩ := empty
    rw [hit] at slot
    cases slot
    contradiction
  exact (Array.getElem?_modify.trans (ite_eq_right ne)).trans hit

def Supported (s : St) : Res → Prop
  | .ctor ty idx => Known s ty idx
  | _ => True

theorem Safe.noteRes (sp : Span) (value : Res) (valid : Supported r value) :
    Keeps (Frame r) (Check.noteRes sp value) := by
  intro s h _ t run
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact h
  split at run
  · split at run
    · cases run
      refine ⟨⟨h.1.1,?_⟩,h.2⟩
      intro p ty idx hit
      change (s.monoRes.insertIfNew _ value).get? p = _ at hit
      rw [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew] at hit
      split at hit
      · cases Option.some.inj hit
        exact h.2 _ _ valid
      exact h.1.2 p ty idx (by rwa [Std.HashMap.get?_eq_getElem?])
    cases run
    exact h
  cases run
  refine ⟨⟨?_,h.1.2⟩,h.2⟩
  intro p ty idx hit
  change (s.resAt.insert _ value).get? p = _ at hit
  rw [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases Option.some.inj hit
    exact h.2 _ _ valid
  exact h.1.1 p ty idx (by rwa [Std.HashMap.get?_eq_getElem?])


/-- The resolution may instantiate an alias before it selects a row.
Restart the frame at its exit, so the choice survives later arguments. -/
def resolve (d : Nat) (p : _root_.Surface.Path) (w : Option Check.Ty)
    (k : Option (Check.Ty × Nat) → M α) : M α :=
  Check.resolveCtorAt d p w >>= k

theorem resolve_eq (d p w) (k : Option (Check.Ty × Nat) → M α) :
    (Check.resolveCtorAt d p w >>= k) = resolve d p w k := rfl

theorem Safe.resolve {d p w} {k : Option (Check.Ty × Nat) → M α}
    (walk : Keeps (Frame r) (Check.resolveCtorAt d p w))
    (next : ∀ a reply, (∀ ty i, reply = some (ty,i) → Known a ty i) →
      Keeps (Frame a) (k reply)) : Keeps (Frame r) (resolve d p w k) := by
  intro s h v t run
  obtain ⟨reply,a,lookup,rest⟩ := bindRun run
  have post := walk h lookup
  refine post.trans (next a reply ?_ (.refl post.1) rest)
  rintro ty idx rfl
  cases d with
  | zero => rw [Check.resolveCtorAt] at lookup; contradiction
  | succ => exact knownTag (RecordVisit.tag lookup)

/-- Generic syntax finds its tag directly in the local rows. Ordinary
syntax reads the same rows again after resolving a name. -/
def inspectRows (ty : Check.Ty) (k : Option (List Check.Ctor) → M α) : M α :=
  Check.variantCtors ty >>= k

theorem inspectRows_eq (ty) (k : Option (List Check.Ctor) → M α) :
    (Check.variantCtors ty >>= k) = inspectRows ty k := rfl

theorem Safe.inspectRows {ty} {k : Option (List Check.Ctor) → M α}
    (next : ∀ a result, Frame r a →
      (∀ rows (name : String) i, result = some rows →
        rows.findIdx? (·.name == name) = some i → Known a ty i) →
      Keeps (Frame a) (k result)) : Keeps (Frame r) (inspectRows ty k) := by
  intro s h v t run
  rw [ConstructorHistory.inspectRows,StateT.run_bind,variantRun,okBind] at run
  refine h.trans (next s _ h ?_ (.refl h.1) run)
  intro rows name i decl found
  obtain ⟨_,slot⟩ := foundIndex found
  exact .inl ⟨_,_,decl,slot⟩

theorem Frame.carry (h : Frame r s) (tag : Known r ty idx) : Known s ty idx := h.2 _ _ tag

open Lean Elab Tactic in
private def tagWrite (g : MVarId) : TacticM Unit := do
  if (← observing? g.assumption).isSome then return
  let goals ← getGoals
  setGoals [g]
  evalTactic (← `(tactic| first
    | (apply Frame.push; assumption)
    | (apply Frame.publish; assumption)
    | (simp only [Supported] <;> solve_by_elim [Frame.carry])
    | fail "unproved tag obligation"))
  unless (← getGoals).isEmpty do throwError "remaining tag obligation {g}"
  setGoals goals

open Lean Elab Tactic in
elab "tag_effect" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``Frame).getPrefix ++ `Safe) tagWrite g
  replaceMainGoal []

open Lean Elab Tactic in
elab "tag_step" : tactic => do
  let op := (← getMainTarget).appArg!.getAppFn.constName!
  let eq := mkIdent (op ++ `eq_def)
  evalTactic (← `(tactic| (rw [$eq:ident]; try dsimp -zeta only)))
  evalTactic (← `(tactic| tag_effect))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstructorHistory
