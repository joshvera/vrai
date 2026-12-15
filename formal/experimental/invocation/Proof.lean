import Certificate273.Bridge
import SpockIR.ValueJson

/-! Experimental #273. An explicit finite safety certificate for the single-process
counter layout. The checker recomputes expansions. There is no search or report input. -/

namespace Pipeline.Lowering.NativeCover
open SpockIR (Ctx Val TyId)

/-- The state representation fixes the atom and type IDs, not the counter values. -/
structure Row where
  pc : Nat
  x : Int
  reg : Int

def Row.value (r : Row) : Val :=
  .struct 2 [.int r.x, .map [(.atom 0 0, .ctor 1 r.pc [])], .map [(.atom 0 0, .int r.reg)]]

def row? : Val → Option Row
  | .struct _ [.int x, .map [(_, .ctor _ pc _)], .map [(_, .int r)]] => some ⟨pc, x, r⟩
  | _ => none

/-- Check exact tags and keys by round trip, including both fields of each atom. -/
def valid (c : Ctx) (x : Val) : Bool :=
  (row? x).any fun r =>
    decide (x = r.value) && decide (r.pc < 3) &&
    decide (SpockIR.i64min ≤ r.x ∧ r.x ≤ SpockIR.i64max) &&
    decide (SpockIR.i64min ≤ r.reg ∧ r.reg ≤ SpockIR.i64max) &&
    vtB c.prog (stateTy c.prog) x

def unrestrictedAt (c : Ctx) (i : Nat) : Bool :=
  match c.prog.tys[i]? with
  | some .nat | some (.range _ _) => false
  | _ => true

/-- In this fragment no integer has a Nat or range side condition. -/
def unrestricted (c : Ctx) : Bool :=
  (List.range c.prog.tys.size).all (unrestrictedAt c)

variable {c : Ctx} {xs : List Val} {x : Val}

theorem int_ok (h : unrestricted c = true) (t : TyId) (n : Int) : InTy c t (.int n) := by
  cases ht : c.prog.tys[t]? with
  | none => simp [InTy, ht]
  | some ty =>
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp ht
    unfold unrestricted at h
    have hi := List.all_eq_true.mp h t (List.mem_range.mpr lt)
    unfold unrestrictedAt at hi
    rw [ht] at hi
    cases ty <;> first | exact False.elim (Bool.false_ne_true hi) | simp [InTy, ht]

theorem no_fields (c : Ctx) (ts : List TyId) : InTyL c ts [] := by
  cases ts <;> simp [InTyL]

theorem ctor_ok (c : Ctx) (t pc : Nat) : InTy c t (.ctor 1 pc []) := by
  rw [InTy]
  split
  · split
    · split
      · exact no_fields _ _
      · trivial
    · trivial
  · trivial

theorem singleton_ok {v : Val} (hv : ∀ t, InTy c t v) (t : TyId) :
    InTy c t (.map [(.atom 0 0, v)]) := by
  rw [InTy]
  split
  · rw [InTyM, InTyM]
    exact ⟨⟨by simp [InTy], hv _⟩, trivial⟩
  · trivial

theorem fields_ok (h : unrestricted c = true) (r : Row) (ts : List TyId) :
    InTyL c ts [.int r.x, .map [(.atom 0 0, .ctor 1 r.pc [])], .map [(.atom 0 0, .int r.reg)]] := by
  cases ts with
  | nil => simp [InTyL]
  | cons t ts =>
    rw [InTyL]
    refine ⟨int_ok h t _, ?_⟩
    cases ts with
    | nil => simp [InTyL]
    | cons u ts =>
      rw [InTyL]
      refine ⟨singleton_ok (fun k => ctor_ok c k r.pc) u, ?_⟩
      cases ts with
      | nil => simp [InTyL]
      | cons w ts =>
        rw [InTyL]
        exact ⟨singleton_ok (fun k => int_ok h k r.reg) w, no_fields _ _⟩

theorem row_ok (h : unrestricted c = true) (r : Row) :
    InTy c (stateTy c.prog) r.value := by
  unfold Row.value
  rw [InTy]
  split
  · split
    · exact fields_ok h r _
    · trivial
  · trivial

theorem valid_type (h : unrestricted c = true) (hx : valid c x = true) :
    InTy c (stateTy c.prog) x := by
  unfold valid at hx
  cases he : row? x with
  | none => simp [he] at hx
  | some r =>
    rw [he] at hx
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hx
    rw [hx.1.1.1.1]
    exact row_ok h r

/-- Reject extensions of the plain safety contract at this boundary. -/
def emptyArray : Lean.Json → Bool
  | .arr a => a.isEmpty
  | _ => false

def plain (c : Ctx) : Bool :=
  let m := c.prog.model
  m.constraints.isEmpty && m.stepConstraints.isEmpty && m.stepProperties.isEmpty &&
    m.terminal.isNone && m.log.isNone && m.view.isNone && m.symmetry.isEmpty && m.hidden.isEmpty &&
    m.inductive_.isEmpty && m.fair.isEmpty && m.refinements.isEmpty &&
    emptyArray m.properties && emptyArray m.fairness && !m.invariants.isEmpty

def initOK (c : Ctx) : Bool :=
  c.initStates.toOption.any fun l =>
    !l.isEmpty && l.all fun x => SpockIR.holds (c.stateIn x)

def localFacts (c : Ctx) (x : Val) : Bool :=
  valid c x && SpockIR.holds (c.stateIn x) &&
    (c.prog.model.invariants.all fun f => SpockIR.holds (c.predicate f x))

def nodeOK (c : Ctx) (x : Val) : Bool :=
  localFacts c x && (c.successors x).toOption.any fun ys =>
    (!c.prog.model.deadlock || !ys.isEmpty) && ys.all fun y => SpockIR.holds (c.inModel x y)

def admissible (c : Ctx) (xs : List Val) : Bool :=
  plain c && decide xs.Nodup && unrestricted c &&
    (c.prog.model.assumptions.all fun f => SpockIR.holds (Pipeline.IR.closedPred c f)) &&
    c.prog.ownStepProps.isEmpty

/-- The bridge enumerates only admitted edges. Check raw evaluations before closure. -/
def check (c : Ctx) (xs : List Val) : Bool :=
  admissible c xs && initOK c && xs.all (nodeOK c) && Certificate273.closure c xs

theorem answered {α : Type} {r : SpockIR.M α} {p : α → Bool}
    (h : r.toOption.any p = true) : ∃ a, r = .ok a ∧ p a = true := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | error _ => cases h

theorem expand_ok (ht : unrestricted c = true) (hp : c.prog.ownStepProps = [])
    (h : nodeOK c x = true) : ∃ ys, c.successors x = .ok ys ∧ IRLocal c x ys := by
  unfold nodeOK localFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, SpockIR.holds_iff] at h
  obtain ⟨⟨⟨hv, _⟩, inv⟩, hs⟩ := h
  obtain ⟨ys, eq, ok⟩ := answered hs
  simp only [Bool.and_eq_true, List.all_eq_true, SpockIR.holds_iff] at ok
  obtain ⟨quiet, edges⟩ := ok
  refine ⟨ys, eq, ⟨valid_type ht hv, inv⟩, ?_, ?_⟩
  · intro hd he
    simp [hd, he] at quiet
  · intro y hy
    have admitted := edges y hy
    refine ⟨⟨true, admitted⟩, ?_, ?_⟩
    · intro excluded
      rw [admitted] at excluded
      cases excluded
    · intro _ g hg
      simp [hp] at hg

theorem sound (h : check c xs = true) :
    (∀ x, IRReach c x → x ∈ xs) ∧ IRSafe c := by
  unfold check admissible at h
  simp only [Bool.and_eq_true, List.all_eq_true, SpockIR.holds_iff, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, ht⟩, ha⟩, hp⟩, hi⟩, nodes⟩, hc⟩ := h
  refine Certificate273.cover_sound hc ha ?_ (fun y hy => expand_ok ht hp (nodes y hy))
  unfold initOK at hi
  obtain ⟨l, hl, ok⟩ := answered hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, SpockIR.holds_iff] at ok
  obtain ⟨ne, initial⟩ := ok
  refine ⟨l, hl, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil l ne
    exact ⟨y, hy, initial y hy⟩
  · intro y hy
    have admitted := initial y hy
    refine ⟨⟨true, admitted⟩, ?_⟩
    intro excluded
    rw [admitted] at excluded
    cases excluded

end Pipeline.Lowering.NativeCover

namespace Pipeline.Lowering.NativeCover
open SpockIR (Ctx Val)

/-- Successful evaluation of the entire list, including tags, order and multiplicity. -/
def returnsRows : SpockIR.M (List Val) → List Val → Bool
  | .ok actual, expected => SpockIR.Val.eqBL actual expected
  | .error _, _ => false

theorem returnsRows_ok {r : SpockIR.M (List Val)} {ys : List Val}
    (h : returnsRows r ys = true) : r = .ok ys := by
  cases r with
  | error _ => cases h
  | ok actual =>
    have eq : actual = ys := SpockIR.Val.eqBL_sound actual ys h
    rw [eq]

end Pipeline.Lowering.NativeCover

namespace Pipeline.Lowering.NativeCover
open SpockIR (Ctx Val)

/- Generated from the pinned packet. Span and file annotations are outside Program. -/
def program : SpockIR.Program where
  tys := #[.bool, .int, .defn 0, .defn 1, .map 2 3, .map 2 1, .defn 2]
  types := #[⟨"Proc", .atoms ["a"]⟩, ⟨"Pc", .variant [⟨"Read", []⟩, ⟨"Write", []⟩, ⟨"Done", []⟩]⟩, ⟨"State", .struct [⟨"x", 1⟩, ⟨"pc", 4⟩, ⟨"reg", 5⟩]⟩]
  consts := #[]
  fns := #[⟨"State::no_lost_update", 1, [⟨"self", 6⟩, ⟨"p", 2⟩],
    0, (.mk (.binary .implies (.mk (.quant false [(1, .type 2)] (.mk (.binary .eq (.mk (.index (.mk (.field (.mk (.local_ 0) 6) 1) 4) (.mk (.local_ 1) 2)) 3) (.mk (.ctor 1 2 []) 3)) 0)) 0) (.mk (.call 2 [(.mk (.field (.mk (.local_ 0) 6) 0) 1), (.mk (.builtin .len [(.mk (.field (.mk (.local_ 0) 6) 1) 4)]) 1)]) 0)) 0), false⟩,
    ⟨"State::terminated", 1, [⟨"self", 6⟩, ⟨"p", 2⟩],
    0, (.mk (.quant false [(1, .type 2)] (.mk (.binary .eq (.mk (.index (.mk (.field (.mk (.local_ 0) 6) 1) 4) (.mk (.local_ 1) 2)) 3) (.mk (.ctor 1 2 []) 3)) 0)) 0), false⟩,
    ⟨"rules::right_count", 2, [⟨"x", 1⟩, ⟨"count", 1⟩],
    0, (.mk (.binary .eq (.mk (.local_ 0) 1) (.mk (.local_ 1) 1)) 0), false⟩]
  actions := #[⟨"State::init", 0, [⟨"p", 2⟩, ⟨"p", 2⟩],
    .yield (.mk (.struct 2 [(.mk (.int 0) 1), (.mk (.mapOf 0 (.type 2) (.mk (.ctor 1 0 []) 3)) 4), (.mk (.mapOf 1 (.type 2) (.mk (.int 0) 1)) 5)]) 6)⟩,
    ⟨"State::read", 2, [⟨"self", 6⟩, ⟨"p", 2⟩],
    .ite (.mk (.binary .eq (.mk (.index (.mk (.field (.mk (.local_ 0) 6) 1) 4) (.mk (.local_ 1) 2)) 3) (.mk (.ctor 1 0 []) 3)) 0) (.yield (.mk (.update (.mk (.local_ 0) 6) [([.field 2, .index (.mk (.local_ 1) 2)], (.mk (.field (.mk (.local_ 0) 6) 0) 1)), ([.field 1, .index (.mk (.local_ 1) 2)], (.mk (.ctor 1 1 []) 3))]) 6)) .stop⟩,
    ⟨"State::write", 2, [⟨"self", 6⟩, ⟨"p", 2⟩],
    .ite (.mk (.binary .eq (.mk (.index (.mk (.field (.mk (.local_ 0) 6) 1) 4) (.mk (.local_ 1) 2)) 3) (.mk (.ctor 1 1 []) 3)) 0) (.yield (.mk (.update (.mk (.local_ 0) 6) [([.field 0], (.mk (.binary .add (.mk (.index (.mk (.field (.mk (.local_ 0) 6) 2) 5) (.mk (.local_ 1) 2)) 1) (.mk (.int 1) 1)) 1)), ([.field 1, .index (.mk (.local_ 1) 2)], (.mk (.ctor 1 2 []) 3))]) 6)) .stop⟩,
    ⟨"State::next", 1, [⟨"self", 6⟩, ⟨"p", 2⟩, ⟨"(step)", 6⟩, ⟨"(step)", 6⟩],
    .oneOf 1 (.type 2) (.any [.bind 2 1 [(.mk (.local_ 0) 6), (.mk (.local_ 1) 2)] (.yield (.mk (.local_ 2) 6)), .bind 3 2 [(.mk (.local_ 0) 6), (.mk (.local_ 1) 2)] (.yield (.mk (.local_ 3) 6))])⟩]
  state := 2
  model :=
    { name := "one_proc", init := 0, next := 3, hidden := [], log := none,
      assumptions := [], invariants := [0], inductive_ := [],
      stepProperties := [], constraints := [], stepConstraints := [], properties := .arr #[],
      fairness := .arr #[], symmetry := [], view := none, deadlock := false,
      terminal := none, fair := [], refinements := [] }

def captured : Ctx := ⟨program, #[]⟩

def readRow : Val := .struct 2 [.int 0, .map [(.atom 0 0, .ctor 1 0 [])], .map [(.atom 0 0, .int 0)]]
def writeRow : Val := .struct 2 [.int 0, .map [(.atom 0 0, .ctor 1 1 [])], .map [(.atom 0 0, .int 0)]]
def doneRow : Val := .struct 2 [.int 1, .map [(.atom 0 0, .ctor 1 2 [])], .map [(.atom 0 0, .int 0)]]
def supplied : List Val := [readRow, writeRow, doneRow]

/-- Observed explicit-search inputs plus the requested property and IR deadlock flag.
    The external replay checks the parsed source separately. -/
structure Settings where
  entry : String
  root : String
  model : String
  property : String
  deadlock : Bool
  backend : String
  workers : Nat
  cache : Bool
  gpu : Bool
  progress : Bool
  coi : Bool
  por : Bool
  max_distinct : Option Nat
  expected_distinct : Option Nat
  total_actions : List Nat
  deriving Lean.ToJson

def observed : Settings where
  entry := "specs/lost_update.spock"
  root := "specs"
  model := "one_proc"
  property := "State::no_lost_update"
  deadlock := false
  backend := "Vm"
  workers := 1
  cache := false
  gpu := false
  progress := false
  coi := false
  por := false
  max_distinct := none
  expected_distinct := none
  total_actions := [0]

def explicitProfile (s : Settings) : Bool :=
  s.entry == "specs/lost_update.spock" && s.root == "specs" &&
    s.backend == "Vm" && s.workers == 1 && !s.cache && !s.gpu && !s.progress &&
    !s.coi && !s.por && s.max_distinct.isNone && s.expected_distinct.isNone &&
    s.total_actions == [0] && !s.deadlock

/-- Bind the selection to the program being loaded, including the name at slot zero. -/
def selected (s : Settings) (p : SpockIR.Program) : Prop :=
  p.model.name = s.model ∧ p.model.deadlock = s.deadlock ∧ p.model.invariants = [0] ∧
    (p.fns[0]?).map (·.name) = some s.property

instance (s : Settings) (p : SpockIR.Program) : Decidable (selected s p) := by
  unfold selected
  infer_instance

def verify (s : Settings) (p : SpockIR.Program) (states : List Val) : Bool :=
  explicitProfile s && decide (selected s p) &&
    (Ctx.load p).toOption.any fun c => check c states

theorem verify_sound {s : Settings} {p : SpockIR.Program} {states : List Val}
    (h : verify s p states = true) :
    explicitProfile s = true ∧ selected s p ∧
      ∃ c, Ctx.load p = .ok c ∧ (∀ x, IRReach c x → x ∈ states) ∧ IRSafe c := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨profile, selection⟩, loaded⟩ := h
  obtain ⟨c, hc, ok⟩ := answered loaded
  exact ⟨profile, selection, c, hc, sound ok⟩

/- Cross-check the literal term with the repository decoders as an executable control.
   The kernel proof below uses the constructors and never depends on this computation. -/
def sameInput : Bool :=
  let raw := "{\"files\":[\"specs/lost_update.spock\",\"specs/rules.spock\"],\"tys\":[\"Bool\",\"Int\",{\"Def\":0},{\"Def\":1},{\"Map\":[2,3]},{\"Map\":[2,1]},{\"Def\":2}],\"types\":[{\"name\":\"Proc\",\"kind\":{\"Atoms\":[\"a\"]},\"span\":{\"file\":0,\"lo\":200,\"hi\":210}},{\"name\":\"Pc\",\"kind\":{\"Variant\":[{\"name\":\"Read\",\"fields\":[],\"span\":{\"file\":0,\"lo\":224,\"hi\":228}},{\"name\":\"Write\",\"fields\":[],\"span\":{\"file\":0,\"lo\":231,\"hi\":236}},{\"name\":\"Done\",\"fields\":[],\"span\":{\"file\":0,\"lo\":239,\"hi\":243}}]},\"span\":{\"file\":0,\"lo\":212,\"hi\":243}},{\"name\":\"State\",\"kind\":{\"Struct\":[{\"name\":\"x\",\"ty\":1,\"span\":{\"file\":0,\"lo\":264,\"hi\":270}},{\"name\":\"pc\",\"ty\":4,\"span\":{\"file\":0,\"lo\":276,\"hi\":293}},{\"name\":\"reg\",\"ty\":5,\"span\":{\"file\":0,\"lo\":299,\"hi\":318}}]},\"span\":{\"file\":0,\"lo\":245,\"hi\":321}}],\"consts\":[],\"fns\":[{\"name\":\"State::no_lost_update\",\"params\":1,\"locals\":[{\"name\":\"self\",\"ty\":6,\"span\":{\"file\":0,\"lo\":974,\"hi\":978}},{\"name\":\"p\",\"ty\":2,\"span\":{\"file\":0,\"lo\":1002,\"hi\":1003}}],\"ret\":0,\"body\":{\"kind\":{\"Binary\":[\"Implies\",{\"kind\":{\"Quant\":{\"exists\":false,\"binders\":[[1,{\"Type\":2}]],\"body\":{\"kind\":{\"Binary\":[\"Eq\",{\"kind\":{\"Index\":[{\"kind\":{\"Field\":[{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":1012,\"hi\":1016}},1]},\"ty\":4,\"span\":{\"file\":0,\"lo\":1012,\"hi\":1019}},{\"kind\":{\"Local\":1},\"ty\":2,\"span\":{\"file\":0,\"lo\":1020,\"hi\":1021}}]},\"ty\":3,\"span\":{\"file\":0,\"lo\":1012,\"hi\":1022}},{\"kind\":{\"Ctor\":[1,2,[]]},\"ty\":3,\"span\":{\"file\":0,\"lo\":1026,\"hi\":1030}}]},\"ty\":0,\"span\":{\"file\":0,\"lo\":1012,\"hi\":1030}}}},\"ty\":0,\"span\":{\"file\":0,\"lo\":998,\"hi\":1032}},{\"kind\":{\"Call\":[2,[{\"kind\":{\"Field\":[{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":1049,\"hi\":1053}},0]},\"ty\":1,\"span\":{\"file\":0,\"lo\":1049,\"hi\":1055}},{\"kind\":{\"Builtin\":[\"Len\",[{\"kind\":{\"Field\":[{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":1057,\"hi\":1061}},1]},\"ty\":4,\"span\":{\"file\":0,\"lo\":1057,\"hi\":1064}}]]},\"ty\":1,\"span\":{\"file\":0,\"lo\":1057,\"hi\":1070}}]]},\"ty\":0,\"span\":{\"file\":0,\"lo\":1037,\"hi\":1071}}]},\"ty\":0,\"span\":{\"file\":0,\"lo\":998,\"hi\":1071}},\"recursive\":false,\"span\":{\"file\":0,\"lo\":956,\"hi\":1077}},{\"name\":\"State::terminated\",\"params\":1,\"locals\":[{\"name\":\"self\",\"ty\":6,\"span\":{\"file\":0,\"lo\":1097,\"hi\":1101}},{\"name\":\"p\",\"ty\":2,\"span\":{\"file\":0,\"lo\":1125,\"hi\":1126}}],\"ret\":0,\"body\":{\"kind\":{\"Quant\":{\"exists\":false,\"binders\":[[1,{\"Type\":2}]],\"body\":{\"kind\":{\"Binary\":[\"Eq\",{\"kind\":{\"Index\":[{\"kind\":{\"Field\":[{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":1135,\"hi\":1139}},1]},\"ty\":4,\"span\":{\"file\":0,\"lo\":1135,\"hi\":1142}},{\"kind\":{\"Local\":1},\"ty\":2,\"span\":{\"file\":0,\"lo\":1143,\"hi\":1144}}]},\"ty\":3,\"span\":{\"file\":0,\"lo\":1135,\"hi\":1145}},{\"kind\":{\"Ctor\":[1,2,[]]},\"ty\":3,\"span\":{\"file\":0,\"lo\":1149,\"hi\":1153}}]},\"ty\":0,\"span\":{\"file\":0,\"lo\":1135,\"hi\":1153}}}},\"ty\":0,\"span\":{\"file\":0,\"lo\":1121,\"hi\":1155}},\"recursive\":false,\"span\":{\"file\":0,\"lo\":1083,\"hi\":1161}},{\"name\":\"rules::right_count\",\"params\":2,\"locals\":[{\"name\":\"x\",\"ty\":1,\"span\":{\"file\":1,\"lo\":15,\"hi\":16}},{\"name\":\"count\",\"ty\":1,\"span\":{\"file\":1,\"lo\":23,\"hi\":28}}],\"ret\":0,\"body\":{\"kind\":{\"Binary\":[\"Eq\",{\"kind\":{\"Local\":0},\"ty\":1,\"span\":{\"file\":1,\"lo\":45,\"hi\":46}},{\"kind\":{\"Local\":1},\"ty\":1,\"span\":{\"file\":1,\"lo\":50,\"hi\":55}}]},\"ty\":0,\"span\":{\"file\":1,\"lo\":45,\"hi\":55}},\"recursive\":false,\"span\":{\"file\":1,\"lo\":0,\"hi\":57}}],\"actions\":[{\"name\":\"State::init\",\"params\":0,\"locals\":[{\"name\":\"p\",\"ty\":2,\"span\":{\"file\":0,\"lo\":431,\"hi\":432}},{\"name\":\"p\",\"ty\":2,\"span\":{\"file\":0,\"lo\":472,\"hi\":473}}],\"body\":{\"Yield\":{\"kind\":{\"Struct\":[2,[{\"kind\":{\"Int\":0},\"ty\":1,\"span\":{\"file\":0,\"lo\":396,\"hi\":397}},{\"kind\":{\"MapOf\":{\"local\":0,\"domain\":{\"Type\":2},\"value\":{\"kind\":{\"Ctor\":[1,0,[]]},\"ty\":3,\"span\":{\"file\":0,\"lo\":422,\"hi\":426}}}},\"ty\":4,\"span\":{\"file\":0,\"lo\":415,\"hi\":440}},{\"kind\":{\"MapOf\":{\"local\":1,\"domain\":{\"Type\":2},\"value\":{\"kind\":{\"Int\":0},\"ty\":1,\"span\":{\"file\":0,\"lo\":466,\"hi\":467}}}},\"ty\":5,\"span\":{\"file\":0,\"lo\":459,\"hi\":481}}]]},\"ty\":6,\"span\":{\"file\":0,\"lo\":373,\"hi\":492}}},\"span\":{\"file\":0,\"lo\":340,\"hi\":498}},{\"name\":\"State::read\",\"params\":2,\"locals\":[{\"name\":\"self\",\"ty\":6,\"span\":{\"file\":0,\"lo\":516,\"hi\":520}},{\"name\":\"p\",\"ty\":2,\"span\":{\"file\":0,\"lo\":522,\"hi\":523}}],\"body\":{\"If\":{\"cond\":{\"kind\":{\"Binary\":[\"Eq\",{\"kind\":{\"Index\":[{\"kind\":{\"Field\":[{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":558,\"hi\":562}},1]},\"ty\":4,\"span\":{\"file\":0,\"lo\":558,\"hi\":565}},{\"kind\":{\"Local\":1},\"ty\":2,\"span\":{\"file\":0,\"lo\":566,\"hi\":567}}]},\"ty\":3,\"span\":{\"file\":0,\"lo\":558,\"hi\":568}},{\"kind\":{\"Ctor\":[1,0,[]]},\"ty\":3,\"span\":{\"file\":0,\"lo\":572,\"hi\":576}}]},\"ty\":0,\"span\":{\"file\":0,\"lo\":558,\"hi\":576}},\"then\":{\"Yield\":{\"kind\":{\"Update\":{\"base\":{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":595,\"hi\":599}},\"updates\":[[[{\"Field\":2},{\"Index\":{\"kind\":{\"Local\":1},\"ty\":2,\"span\":{\"file\":0,\"lo\":622,\"hi\":623}}}],{\"kind\":{\"Field\":[{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":625,\"hi\":629}},0]},\"ty\":1,\"span\":{\"file\":0,\"lo\":625,\"hi\":631}}],[[{\"Field\":1},{\"Index\":{\"kind\":{\"Local\":1},\"ty\":2,\"span\":{\"file\":0,\"lo\":653,\"hi\":654}}}],{\"kind\":{\"Ctor\":[1,1,[]]},\"ty\":3,\"span\":{\"file\":0,\"lo\":656,\"hi\":661}}]]}},\"ty\":6,\"span\":{\"file\":0,\"lo\":586,\"hi\":664}}},\"otherwise\":\"Stop\"}},\"span\":{\"file\":0,\"lo\":504,\"hi\":670}},{\"name\":\"State::write\",\"params\":2,\"locals\":[{\"name\":\"self\",\"ty\":6,\"span\":{\"file\":0,\"lo\":689,\"hi\":693}},{\"name\":\"p\",\"ty\":2,\"span\":{\"file\":0,\"lo\":695,\"hi\":696}}],\"body\":{\"If\":{\"cond\":{\"kind\":{\"Binary\":[\"Eq\",{\"kind\":{\"Index\":[{\"kind\":{\"Field\":[{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":731,\"hi\":735}},1]},\"ty\":4,\"span\":{\"file\":0,\"lo\":731,\"hi\":738}},{\"kind\":{\"Local\":1},\"ty\":2,\"span\":{\"file\":0,\"lo\":739,\"hi\":740}}]},\"ty\":3,\"span\":{\"file\":0,\"lo\":731,\"hi\":741}},{\"kind\":{\"Ctor\":[1,1,[]]},\"ty\":3,\"span\":{\"file\":0,\"lo\":745,\"hi\":750}}]},\"ty\":0,\"span\":{\"file\":0,\"lo\":731,\"hi\":750}},\"then\":{\"Yield\":{\"kind\":{\"Update\":{\"base\":{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":769,\"hi\":773}},\"updates\":[[[{\"Field\":0}],{\"kind\":{\"Binary\":[\"Add\",{\"kind\":{\"Index\":[{\"kind\":{\"Field\":[{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":778,\"hi\":782}},2]},\"ty\":5,\"span\":{\"file\":0,\"lo\":778,\"hi\":786}},{\"kind\":{\"Local\":1},\"ty\":2,\"span\":{\"file\":0,\"lo\":787,\"hi\":788}}]},\"ty\":1,\"span\":{\"file\":0,\"lo\":778,\"hi\":789}},{\"kind\":{\"Int\":1},\"ty\":1,\"span\":{\"file\":0,\"lo\":792,\"hi\":793}}]},\"ty\":1,\"span\":{\"file\":0,\"lo\":778,\"hi\":793}}],[[{\"Field\":1},{\"Index\":{\"kind\":{\"Local\":1},\"ty\":2,\"span\":{\"file\":0,\"lo\":814,\"hi\":815}}}],{\"kind\":{\"Ctor\":[1,2,[]]},\"ty\":3,\"span\":{\"file\":0,\"lo\":817,\"hi\":821}}]]}},\"ty\":6,\"span\":{\"file\":0,\"lo\":760,\"hi\":824}}},\"otherwise\":\"Stop\"}},\"span\":{\"file\":0,\"lo\":676,\"hi\":830}},{\"name\":\"State::next\",\"params\":1,\"locals\":[{\"name\":\"self\",\"ty\":6,\"span\":{\"file\":0,\"lo\":848,\"hi\":852}},{\"name\":\"p\",\"ty\":2,\"span\":{\"file\":0,\"lo\":877,\"hi\":878}},{\"name\":\"(step)\",\"ty\":6,\"span\":{\"file\":0,\"lo\":905,\"hi\":917}},{\"name\":\"(step)\",\"ty\":6,\"span\":{\"file\":0,\"lo\":919,\"hi\":932}}],\"body\":{\"OneOf\":{\"local\":1,\"domain\":{\"Type\":2},\"then\":{\"Any\":[{\"Bind\":{\"local\":2,\"action\":1,\"args\":[{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":905,\"hi\":909}},{\"kind\":{\"Local\":1},\"ty\":2,\"span\":{\"file\":0,\"lo\":915,\"hi\":916}}],\"then\":{\"Yield\":{\"kind\":{\"Local\":2},\"ty\":6,\"span\":{\"file\":0,\"lo\":905,\"hi\":917}}}}},{\"Bind\":{\"local\":3,\"action\":2,\"args\":[{\"kind\":{\"Local\":0},\"ty\":6,\"span\":{\"file\":0,\"lo\":919,\"hi\":923}},{\"kind\":{\"Local\":1},\"ty\":2,\"span\":{\"file\":0,\"lo\":930,\"hi\":931}}],\"then\":{\"Yield\":{\"kind\":{\"Local\":3},\"ty\":6,\"span\":{\"file\":0,\"lo\":919,\"hi\":932}}}}}]}}},\"span\":{\"file\":0,\"lo\":836,\"hi\":950}}],\"state\":2,\"model\":{\"name\":\"one_proc\",\"init\":0,\"next\":3,\"assumptions\":[],\"invariants\":[0],\"step_properties\":[],\"constraints\":[],\"step_constraints\":[],\"properties\":[],\"fairness\":[],\"symmetry\":[],\"view\":null,\"deadlock\":false,\"span\":{\"file\":0,\"lo\":1442,\"hi\":1593}}}"
  let values := "[{\"Struct\":[2,[{\"Int\":0},{\"Map\":[[{\"Atom\":[0,0]},{\"Ctor\":[1,0,[]]}]]},{\"Map\":[[{\"Atom\":[0,0]},{\"Int\":0}]]}]]},{\"Struct\":[2,[{\"Int\":0},{\"Map\":[[{\"Atom\":[0,0]},{\"Ctor\":[1,1,[]]}]]},{\"Map\":[[{\"Atom\":[0,0]},{\"Int\":0}]]}]]},{\"Struct\":[2,[{\"Int\":1},{\"Map\":[[{\"Atom\":[0,0]},{\"Ctor\":[1,2,[]]}]]},{\"Map\":[[{\"Atom\":[0,0]},{\"Int\":0}]]}]]}]"
  let settings := "{\"backend\":\"Vm\",\"cache\":false,\"coi\":false,\"deadlock\":false,\"entry\":\"specs/lost_update.spock\",\"expected_distinct\":null,\"gpu\":false,\"max_distinct\":null,\"model\":\"one_proc\",\"por\":false,\"progress\":false,\"property\":\"State::no_lost_update\",\"root\":\"specs\",\"total_actions\":[0],\"workers\":1}"
  let decoded : Except String Bool := do
    let p ← SpockIR.decodeProgram (← Lean.Json.parse raw)
    let vs ← (← SpockIR.arr (← Lean.Json.parse values)).mapM SpockIR.decodeVal
    let actual ← Lean.Json.parse settings
    pure (actual.compress == (Lean.toJson observed).compress &&
      (SpockIR.encodeProgram p).compress == (SpockIR.encodeProgram program).compress &&
      decide (vs = supplied))
  decoded.toOption == some true

#guard sameInput
#guard check captured supplied
#guard verify observed program supplied
#guard !verify { observed with workers := 2 } program supplied
#guard !verify { observed with cache := true } program supplied
#guard !verify { observed with backend := "Other" } program supplied
#guard !verify { observed with property := "State::terminated" } program supplied
#guard !verify { observed with model := "two_proc" } program supplied
#guard !verify observed program (supplied.take 2)

theorem load_capture : SpockIR.Ctx.load program = .ok captured := by rfl

/- Closed evaluator observations. None takes a cover argument. -/
theorem initial_result : returnsRows captured.initStates [readRow] = true := by decide +kernel
theorem read_result : returnsRows (captured.successors readRow) [writeRow] = true := by decide +kernel
theorem write_result : returnsRows (captured.successors writeRow) [doneRow] = true := by decide +kernel
theorem done_result : returnsRows (captured.successors doneRow) [] = true := by decide +kernel

theorem read_facts : localFacts captured readRow = true := by decide +kernel
theorem write_facts : localFacts captured writeRow = true := by decide +kernel
theorem done_facts : localFacts captured doneRow = true := by decide +kernel

theorem closed_cover : Certificate273.closure captured supplied = true := by
  decide +kernel

theorem accepted : check captured supplied = true := by
  unfold check
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨rfl, ?_⟩, ?_⟩, closed_cover⟩
  · unfold initOK
    rw [returnsRows_ok initial_result]
    rfl
  · change (nodeOK captured readRow && (nodeOK captured writeRow &&
        (nodeOK captured doneRow && true))) = true
    unfold nodeOK
    rw [read_facts, write_facts, done_facts, returnsRows_ok read_result,
      returnsRows_ok write_result, returnsRows_ok done_result]
    rfl

/- Keep states fixed and alter only the initial or successor indices. -/
open Certificate273 (graph oracle closure)
#guard closure captured supplied
#guard !(oracle captured).safeOK { graph captured supplied with ini := fun _ => 1 }
#guard !(oracle captured).safeOK { graph captured supplied with tgt := fun _ _ => 2 }
#guard !(oracle captured).safeOK { graph captured supplied with tgt := fun _ _ => 1 }
#guard !(oracle captured).safeOK { graph captured supplied with tgt := fun _ _ => 3 }

/- Cert's empty list cannot by itself distinguish a failed enumeration. -/
def badInit : Ctx :=
  { captured with prog := { program with model := { program.model with init := 99 } } }
def badNext : Ctx :=
  { captured with prog := { program with model := { program.model with next := 99 } } }
#guard closure badInit supplied && !check badInit supplied
#guard closure badNext supplied && !check badNext supplied

theorem captured_safe :
    (∀ x, IRReach captured x → x ∈ supplied) ∧ IRSafe captured :=
  sound accepted

/-- Factor out the load so checking a concrete witness does not unfold the evaluator. -/
theorem verify_of_load {c : Ctx} {s : Settings} {p : SpockIR.Program} {states : List Val}
    (profile : explicitProfile s = true) (sel : selected s p)
    (loaded : Ctx.load p = .ok c) (ok : check c states = true) :
    verify s p states = true := by
  unfold verify
  rw [loaded, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨profile, sel⟩, ok⟩

theorem invocation_accepted : verify observed program supplied = true :=
  verify_of_load rfl ⟨rfl, rfl, rfl, rfl⟩ load_capture accepted

theorem invocation_safe :
    explicitProfile observed = true ∧ selected observed program ∧
      ∃ c, Ctx.load program = .ok c ∧ (∀ x, IRReach c x → x ∈ supplied) ∧ IRSafe c :=
  verify_sound invocation_accepted

def extra : Val := Row.value ⟨2, 1, 9⟩

#guard check captured supplied.reverse
#guard check captured (extra :: supplied)
#guard !check captured []
#guard !check captured (extra :: supplied.drop 1)
#guard !check captured (supplied.take 1 ++ [extra] ++ supplied.drop 2)
#guard !check captured (supplied.take 2 ++ [extra])
#guard !check captured (Row.value ⟨2, 0, 9⟩ :: supplied)
#guard !check captured (Row.value ⟨1, 0, SpockIR.i64max⟩ :: supplied)
#guard !check captured (supplied ++ supplied)

def strict : Ctx :=
  { captured with prog := { program with model := { program.model with deadlock := true } } }
#guard !check strict supplied
#guard !verify observed strict.prog supplied

def changedHelper : Ctx :=
  let fns := program.fns.modify 2 fun f =>
    { f with body := .mk (.binary .ne (.mk (.local_ 0) 1) (.mk (.local_ 1) 1)) 0 }
  { captured with prog := { program with fns := fns } }
#guard !check changedHelper supplied
#guard !verify observed changedHelper.prog supplied

def wrongKey : Val :=
  .struct 2 [.int 1, .map [(.atom 1 0, .ctor 1 2 [])], .map [(.atom 0 0, .int 9)]]
#guard !check captured (wrongKey :: supplied)
#guard (wrongKey == extra) && !(SpockCert.memB wrongKey [extra])

#guard !returnsRows (.ok [wrongKey]) [extra]
#guard !returnsRows (captured.successors readRow) []

end Pipeline.Lowering.NativeCover

#print axioms Pipeline.Lowering.NativeCover.int_ok
#print axioms Pipeline.Lowering.NativeCover.no_fields
#print axioms Pipeline.Lowering.NativeCover.ctor_ok
#print axioms Pipeline.Lowering.NativeCover.singleton_ok
#print axioms Pipeline.Lowering.NativeCover.fields_ok
#print axioms Pipeline.Lowering.NativeCover.row_ok
#print axioms Pipeline.Lowering.NativeCover.valid_type
#print axioms Pipeline.Lowering.NativeCover.answered
#print axioms Pipeline.Lowering.NativeCover.expand_ok
#print axioms Pipeline.Lowering.NativeCover.sound
#print axioms Pipeline.Lowering.NativeCover.returnsRows_ok
#print axioms Pipeline.Lowering.NativeCover.verify_sound
#print axioms Pipeline.Lowering.NativeCover.load_capture
#print axioms Pipeline.Lowering.NativeCover.initial_result
#print axioms Pipeline.Lowering.NativeCover.read_result
#print axioms Pipeline.Lowering.NativeCover.write_result
#print axioms Pipeline.Lowering.NativeCover.done_result
#print axioms Pipeline.Lowering.NativeCover.read_facts
#print axioms Pipeline.Lowering.NativeCover.write_facts
#print axioms Pipeline.Lowering.NativeCover.done_facts
#print axioms Pipeline.Lowering.NativeCover.closed_cover
#print axioms Pipeline.Lowering.NativeCover.accepted
#print axioms Pipeline.Lowering.NativeCover.captured_safe
#print axioms Pipeline.Lowering.NativeCover.verify_of_load
#print axioms Pipeline.Lowering.NativeCover.invocation_accepted
#print axioms Pipeline.Lowering.NativeCover.invocation_safe
