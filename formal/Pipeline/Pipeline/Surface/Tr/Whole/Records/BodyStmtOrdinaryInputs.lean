import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryPieces

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {k : Focus} {s t : St} {u : Nat}

theorem State.cur (h : State k s) : s.cur = k.mode.cur := congrArg Mode.cur h.mode

/-- Declarations may install a new syntax source but cannot edit
the input units or a recording during that installation. -/
theorem State.register (h : State k s)
    (units : t.units = s.units) (mode : Mode.ofState t = Mode.ofState s)
    (ordinary : t.resAt = s.resAt)
    (names : Good k t.names) (consts : Good k t.consts)
    (structs : Good k t.genericStructs) (types : Good k t.genericTypes)
    (impls : Good k t.genericImpls) (builtin : Good k t.builtinImpls)
    (model : Good k t.model) (specs : Good k t.specs) (calls : Good k t.callables) :
    State k t :=
  ⟨⟨names,consts,structs,types,impls,builtin,model,specs,calls,units.symm ▸ h.files⟩,
    mode.trans h.mode,by unfold Address.stored; rw [ordinary]; exact h.stored⟩

local instance aliasAt : Support (TypeExpr × Nat) := ⟨fun k p => Good (k.home p.2) p.1⟩
local instance exprAt : Support (Expr × Nat) := ⟨fun k p => Good (k.home p.2) p.1⟩
local instance settingAt : Support (String × ModelEntry) := ⟨fun k p => Good (k.home 0) p.2⟩

namespace Good

theorem Item_use {a : UseItem} (h : Good k (Item.use a)) : Good k a := h
theorem Item_type {a : TypeItem} (h : Good k (Item.type a)) : Good k a := h
theorem Item_model {a : ModelItem} (h : Good k (Item.model a)) : Good k a := h
theorem Item_struct {a : StructItem} (h : Good k (Item.struct a)) : Good k a := h
theorem Item_fn {a : FnItem} (h : Good k (Item.fn a)) : Good k a := h
theorem Item_spec {a : SpecItem} (h : Good k (Item.spec a)) : Good k a := h
theorem Item_impl {a : ImplItem} (h : Good k (Item.impl a)) : Good k a := h
theorem Item_const {a : ConstItem} (h : Good k (Item.const a)) : Good k a := h
theorem modelEntries {m : ModelItem} (h : Good k m) : Good k m.entries := h
theorem derived {m : StructItem} (h : Good k m) : Good k m.derived := h.2
theorem declared {m : ConstItem} (h : Good k m) : Good k m.ty := h.1
theorem defined {m : ConstItem} (h : Good k m) : Good k m.value := h.2
theorem value {d : Check.ConstDef} (h : Good k d) : Good (k.home d.valueUnit) d.value := h.2
theorem givens {a : UseItem} (h : Good k a) : Good k a.givens := h
theorem typedGiven {p ty sp} (h : Good k (Given.type p ty sp)) : Good k ty := h
theorem valGiven {p v sp} (h : Good k (Given.const p v sp)) : Good k v := h
theorem fromUse {a} (h : Good k ((a,u) : UseItem × Nat)) : Good (k.home u) a := h
theorem fromAlias {a} (h : Good k ((a,u) : TypeExpr × Nat)) : Good (k.home u) a := h
theorem fromExpr {a} (h : Good k ((a,u) : Expr × Nat)) : Good (k.home u) a := h
theorem defGiven {s e} (h : Good k ((s,e) : String × ModelEntry)) : Good (k.home 0) e := h
theorem putAlias {a : TypeExpr} (h : Good (k.home u) a) : Good k (a,u) := h
theorem putExpr {a : Expr} (h : Good (k.home u) a) : Good k (a,u) := h
theorem putType {a : TypeItem} (h : Good (k.home u) a) : Good k (a,u) := h
theorem putStruct {a : StructItem} (h : Good (k.home u) a) : Good k (a,u) := h
theorem putSpec {a : SpecItem} (h : Good (k.home u) a) : Good k (a,u) := h
theorem putImpl {a : ImplItem} (h : Good (k.home u) a) : Good k (u,a) := h
theorem putGiven {s : String} {a : ModelEntry} (h : Good (k.home 0) a) : Good k (s,a) := h
theorem putConst {a val home model} (ha : Good (k.home u) a) (hv : Good (k.home home) val) :
    Good k (Check.ConstDef.mk a u val home model) := ⟨ha.1,hv⟩
theorem emptyDef : Good k (default : Check.ConstDef) := ⟨emptyTy,none⟩
theorem putName {a} (h : Good (k.home u) a) : Good k (Check.TypeName.alias a u) := h
theorem putId {a} : Good k (Check.TypeName.def_ a) := trivial
theorem putFormula {a b} (h : Good (k.home u) a)
    (regular : ¬ (a.kind == .action || a.selfParam.isSome || !a.params.isEmpty) = true)
    (form : BodyHistory.Pass.formulaClass a = Option.some b) :
    Good k (Check.Callable.formula a b u) := by
  apply h.2.2 _ (by rw [form]; simp)
  intro eq
  rw [eq] at regular
  exact regular (by rfl)

theorem fileItems {file : File} (h : Good k file) : Good k file.items := h
theorem used {v : Check.SrcUnit} (h : Good k v) : Good k v.used := h.2
theorem file {v : Check.SrcUnit} (h : Good (k.home u) v) : Good (k.home u) v.file := h.1
theorem fileAt (h : State k s) : Good (k.home u) s.units[u]!.file := (h.files u).1
theorem constants {file : File} (h : Good k file) : Good k (Check.constItems file) := by
  intro a m
  obtain ⟨i,mem,r⟩ := List.mem_filterMap.mp m
  cases i <;> cases r
  exact h _ mem

theorem entryZero {a : List (String × Expr)} (h : Good (k.home 0) a) (same : u = 0) :
    Good (k.home u) a := by rwa [same]

/-- declareCallables consults trait return spelling for opacity only.
It never checks these types or visits an expression below them. -/
@[instance_reducible] def opaqueReturns : Support (Std.HashMap (String × String) TypeExpr) := ⟨fun _ _ => True⟩

theorem emptyTable {α β : Type} [Support β] [BEq α] [Hashable α] :
    Good k (∅ : Std.HashMap α β) := by
  intro j
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_empty]
  exact none

theorem mapD {α β : Type} [Support β] [BEq α] [Hashable α] [LawfulBEq α] {xs : Std.HashMap α β} {q d}
    (h : Good k xs) (init : Good k d) : Good k (xs.getD q d) := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  exact getD (h q) init
theorem atBang {α β : Type} [Support β] [Inhabited β] [BEq α] [Hashable α] [LawfulBEq α]
    {xs : Std.HashMap α β} {q} (h : Good k xs) (d : Good k (default : β)) :
    Good k (xs.get! q) := by
  rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?]
  exact getBang (h q) d

theorem appendArray {α} [Support α] {xs ys : Array α} (h : Good k xs) (p : Good k ys) :
    Good k (xs ++ ys) := by
  change Good k (xs ++ ys).toList
  rw [Array.toList_append]
  exact append h p
theorem emptyArray {α} [Support α] : Good k (#[] : Array α) := nil

end Good

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
