import SpockIR.Json

/-! # Experimental #249/#273, recognizing the scalar export

The check covers every field of the decoded program. It does not check
metadata discarded by SpockIR.Json, including source spans. The literal
comes from the second let, independently of the requested graph.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Export
open SpockIR

@[match_pattern] def int (n : Int) : SpockIR.Expr := .mk (.int n) 1
@[match_pattern] def self : SpockIR.Expr := .mk (.field (.mk (.local_ 0) 2) 0) 1
@[match_pattern] def record (v : SpockIR.Expr) : SpockIR.Step := .yield (.mk (.struct 1 [v]) 2)
@[match_pattern] def sum : SpockIR.Expr :=
  .mk (.binary .add (.mk (.binary .add self (int 1)) 1) (int 1)) 1

@[match_pattern] def fixture (q : Int) (name : String := "demo") : Program where
  tys := ⟨[.bool,.int,.defn 1]⟩
  types := ⟨[⟨"E",.variant [⟨"A",[]⟩,⟨"B",[]⟩]⟩,⟨"S",.struct [⟨"n",1⟩]⟩]⟩
  consts := ⟨[]⟩
  fns := ⟨[⟨"S::allowed",1,[⟨"self",2⟩],0,.mk (.bool true) 0,false⟩,
    ⟨"S::safe",1,[⟨"self",2⟩],0,.mk (.binary .lt self (int 2)) 0,false⟩]⟩
  actions := ⟨[⟨"S::start",0,[],record (int 0)⟩,
    ⟨"S::step",1,[⟨"self",2⟩,⟨"x",1⟩,⟨"x",1⟩],
      .let_ 1 sum (.let_ 2 (int q) (record (.mk (.local_ 2) 1)))⟩]⟩
  state := 1
  model := ⟨name,0,1,[],none,[],[1],[],[],[0],[],.arr ⟨[]⟩,.arr ⟨[]⟩,[],none,true,none,[],[]⟩

/-- Match the decoded name as well as the step. A different name does
not become evidence for this selection, even with an identical body. -/
def literalFor (name : String) : Program → Option Int
  | fixture q key => if key = name then some q else none
  | _ => none

def literal := literalFor "demo"

theorem exact_program_for {name : String} {p : Program} {q : Int} :
    literalFor name p = some q ↔ p = fixture q name := by
  constructor
  · intro h
    unfold literalFor at h
    split at h
    · split at h
      · rename_i eq
        cases eq
        cases h
        rfl
      · contradiction
    · contradiction
  · rintro rfl
    change (if name = name then some q else none) = some q
    simp

theorem rejects_name {expected actual : String} (ne : actual ≠ expected) (q : Int) :
    literalFor expected (fixture q actual) = none := by
  change (if actual = expected then some q else none) = none
  simp [ne]

theorem exact_program {p : Program} {q : Int} : literal p = some q ↔ p = fixture q :=
  exact_program_for

def decode (bytes : String) : Except String Program :=
  Lean.Json.parse bytes >>= decodeProgram

def checkFor (name bytes : String) : Option Int :=
  (decode bytes).toOption.bind (literalFor name)

def check := checkFor "demo"

/-- The decoder uses partial functions. Its execution on concrete bytes
is checked separately, outside the kernel. -/
theorem checked_for {name bytes : String} {q : Int} :
    checkFor name bytes = some q ↔ decode bytes = .ok (fixture q name) := by
  unfold checkFor
  cases decode bytes with
  | error => simp [Except.toOption]
  | ok p => simp [Except.toOption,exact_program_for]

theorem checked {bytes : String} {q : Int} :
    check bytes = some q ↔ decode bytes = .ok (fixture q) :=
  checked_for

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Export
