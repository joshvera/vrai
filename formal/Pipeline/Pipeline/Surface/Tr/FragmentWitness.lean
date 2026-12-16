import Pipeline.Surface.Tr.Fragment

/-!
# Non-vacuity of the experimental source judgment

The parsed tree of scripts/fragment-capture.spock, including byte positions.
The two spellings are the same length. Changing a source binder and its use
does not change the size of this tree. No opaque JSON decoding in the proof.
-/

namespace Pipeline.Surface.Tr.Fragment.Witness
open _root_.Surface

def ident (x : String) (lo : Nat) : Ident := ⟨x, lo, lo + x.utf8ByteSize⟩
def path (x : String) (lo : Nat) : Path := ⟨[ident x lo], (ident x lo).span⟩
def ty (x : String) (lo : Nat) : TypeExpr := .mk (.path (path x lo) []) (ident x lo).span
def ref (x : String) (lo : Nat) : Expr := .mk (.path (path x lo)) (ident x lo).span
def field (lo : Nat) : Expr :=
  .mk (.field (.mk .selfValue ⟨lo, lo+4⟩) (ident "n" (lo+5))) ⟨lo, lo+6⟩
def ret (lo hi : Nat) (e : Expr) : Expr :=
  .mk (.struct (path "S" lo) [] [(ident "n" (lo+4), some e)] none) ⟨lo, hi⟩
def methodRef (x : String) (lo hi : Nat) : Expr :=
  .mk (.path ⟨[ident "S" lo, ident x (lo+3)], lo, hi⟩) ⟨lo, hi⟩
def receiver (lo : Nat) : Option SelfParam := some ⟨.move, lo, lo+4⟩

def step (x : String) : FnItem :=
  let stmt := Stmt.let_ (.mk (.path (path x 126)) ⟨126,129⟩) none (field 132) ⟨122,139⟩
  let arms : List Arm := [
    .mk (.mk (.path (path "A" 170)) ⟨170,171⟩) (ret 175 187 (ref x 182)) ⟨170,187⟩,
    .mk (.mk .wild ⟨201,202⟩) (ret 206 216 (.mk (.int 0) ⟨213,214⟩)) ⟨201,216⟩]
  ⟨false, .action, ident "step" 96, receiver 101, [], ty "S" 110,
    .mk [stmt] (.mk (.match_ (ref "A" 154) arms) ⟨148,227⟩) ⟨112,233⟩, ⟨89,233⟩, []⟩

def methods (x : String) : ImplItem :=
  { ty := ident "S" 42, typeParams := [], traitPath := none, traitArgs := [], tyArgs := []
    span := ⟨37,314⟩
    items := [
      ⟨false, .action, ident "start" 57, none, [], ty "S" 68,
        .mk [] (ret 72 82 (.mk (.int 0) ⟨79,80⟩)) ⟨70,84⟩, ⟨50,84⟩, []⟩,
      step x,
      ⟨false, .fn, ident "allowed" 241, receiver 249, [], ty "Bool" 258,
        .mk [] (.mk (.bool true) ⟨265,269⟩) ⟨263,271⟩, ⟨238,271⟩, []⟩,
      ⟨false, .fn, ident "safe" 279, receiver 284, [], ty "Bool" 293,
        .mk [] (.mk (.binary .lt (field 300) (.mk (.int 2) ⟨309,310⟩)) ⟨300,310⟩)
          ⟨298,312⟩, ⟨276,312⟩, []⟩] }

def spec : SpecItem := ⟨ident "behavior" 320, [
  .set (ident "init" 331) (methodRef "start" 338 346) ⟨331,347⟩,
  .set (ident "next" 348) (methodRef "step" 355 362) ⟨348,363⟩], ⟨315,365⟩⟩

def model : ModelItem := ⟨ident "demo" 372, none, [
  .spec (path "behavior" 390) ⟨383,399⟩,
  .set (ident "constraints" 404) (.mk (.seq [methodRef "allowed" 419 429]) ⟨418,430⟩) ⟨404,431⟩,
  .set (ident "invariants" 436) (.mk (.seq [methodRef "safe" 450 457]) ⟨449,458⟩) ⟨436,459⟩,
  .set (ident "deadlock" 464) (.mk (.bool true) ⟨475,479⟩) ⟨464,480⟩], ⟨366,482⟩⟩

def withMethods (i : ImplItem) : Graph :=
  let items : List Item := [
    .type ⟨ident "E" 5, [], .variant [⟨ident "A" 11, .none, ⟨11,12⟩⟩,
      ⟨ident "B" 15, .none, ⟨15,16⟩⟩], ⟨0,16⟩⟩,
    .struct ⟨ident "S" 24, [], [⟨ident "n" 28, ty "Int" 31, ⟨28,34⟩⟩], [], ⟨17,36⟩⟩,
    .impl i, .spec spec, .model model]
  ⟨"capture.spock", ".", ["demo"], [("demo", none)], [⟨"capture.spock", some "capture", ⟨items⟩⟩]⟩

def graph (x : String) := withMethods (methods x)

/-- Same source as the renamed control except for
`fn safe(s: S) -> Bool {    s.n < 2 }`. The parameter occupies the four
bytes of `self` and the extra spaces preserve subsequent spans. -/
def named : Graph :=
  let i := methods "val"
  let lhs := Expr.mk (.field (ref "s" 303) (ident "n" 305)) ⟨303,306⟩
  let body := Block.mk [] (.mk (.binary .lt lhs (.mk (.int 2) ⟨309,310⟩)) ⟨303,310⟩) ⟨298,312⟩
  withMethods { i with items := i.items.map fun f =>
    if f.name.text == "safe" then
      { f with selfParam := none, params := [.mk (ident "s" 284) (ty "S" 287) ⟨284,288⟩], body }
    else f }

theorem named_valid :
    ∃ src, Valid named "demo" src ∧ src.invariant.decl.selfParam.isNone = true := by
  have h : ((bounded named "demo").map fun s => s.invariant.decl.selfParam.isNone) =
      some true := by decide +kernel
  obtain ⟨s, hs, hn⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, bounded_iff.mp hs, hn⟩

theorem capture_valid : ∃ src, Valid (graph "__s") "demo" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

-- The same captured step with a type parameter is outside this fragment.
example :
    let i := methods "__s"
    let generic := { step "__s" with typeParams := [ident "T" 100] }
    (bounded (withMethods { i with items := i.items.set 1 generic }) "demo").isNone = true := by
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Witness
