import SpockIR.Json

/-! # Experimental #249/#273, recognizing the scalar export

The check covers every field of the decoded program. It does not check
metadata discarded by SpockIR.Json, including source spans. The literal
comes from the second let, independently of the requested graph.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Export
open SpockIR

@[match_pattern] def int (n : Int) : Expr := .mk (.int n) 1
@[match_pattern] def self : Expr := .mk (.field (.mk (.local_ 0) 2) 0) 1
@[match_pattern] def record (v : Expr) : Step := .yield (.mk (.struct 1 [v]) 2)
@[match_pattern] def sum : Expr :=
  .mk (.binary .add (.mk (.binary .add self (int 1)) 1) (int 1)) 1

@[match_pattern] def fixture (q : Int) : Program where
  tys := ⟨[.bool,.int,.defn 1]⟩
  types := ⟨[⟨"E",.variant [⟨"A",[]⟩,⟨"B",[]⟩]⟩,⟨"S",.struct [⟨"n",1⟩]⟩]⟩
  consts := ⟨[]⟩
  fns := ⟨[⟨"S::allowed",1,[⟨"self",2⟩],0,.mk (.bool true) 0,false⟩,
    ⟨"S::safe",1,[⟨"self",2⟩],0,.mk (.binary .lt self (int 2)) 0,false⟩]⟩
  actions := ⟨[⟨"S::start",0,[],record (int 0)⟩,
    ⟨"S::step",1,[⟨"self",2⟩,⟨"x",1⟩,⟨"x",1⟩],
      .let_ 1 sum (.let_ 2 (int q) (record (.mk (.local_ 2) 1)))⟩]⟩
  state := 1
  model := ⟨"demo",0,1,[],none,[],[1],[],[],[0],[],.arr ⟨[]⟩,.arr ⟨[]⟩,[],none,true,none,[],[]⟩

def literal : Program → Option Int
  | fixture q => some q
  | _ => none

theorem exact_program {p : Program} {q : Int} : literal p = some q ↔ p = fixture q := by
  constructor
  · intro h
    unfold literal at h
    split at h
    · cases h; rfl
    · contradiction
  · rintro rfl
    rfl

def decode (bytes : String) : Except String Program :=
  Lean.Json.parse bytes >>= decodeProgram

def check (bytes : String) : Option Int :=
  (decode bytes).toOption.bind literal

/-- The decoder uses partial functions. Its execution on concrete bytes
is checked separately, outside the kernel. -/
theorem checked {bytes : String} {q : Int} :
    check bytes = some q ↔ decode bytes = .ok (fixture q) := by
  unfold check
  cases decode bytes with
  | error => simp [Except.toOption]
  | ok p => simp [Except.toOption,exact_program]

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Export
