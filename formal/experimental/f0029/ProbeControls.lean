import RowControls

namespace F0029.Raw.Provider.Controls
open Surface Account Pipeline.Surface.Tr

-- Held out from development of the provider and the accounting projection.
-- The seed is a singleton inside an otherwise empty final block. Checking
-- strips the wrapper. Translation still charges it.
def finalProbe :=
  chain (.mk (.seq []) (atPos 3)) (.mk (.seq []) (atPos 6))
    (.mk (.block (.mk [] (.mk (.seq [.mk (.int 7) (atPos 8)]) (atPos 7)) (atPos 10))) (atPos 9))

def probeCheck (n : Nat) := (Check.exprAt n finalProbe none).run forFn
def probeTr (s : Check.St) (n : Nat) := tr n .empty fnEnv (caller s) finalProbe

#guard match scope choose.params with
  | some Γ =>
    match measured Γ none finalProbe with
    | some ⟨t, a⟩ =>
      t == .seqInt && (a.check.depth, a.tr) == (11,10) &&
      a.check.order.map (·.lo) == [8,7,2,3,5,6,1] &&
      boundary a 0 0 probeCheck probeTr
    | none => false
  | none => false

-- Under a let, this context probe can occur inside the scalar declaration
-- only once sequence-valued RHSs are supported. Keep the gap executable.
#guard (provide (function "Int" (letHere "ys" finalProbe (literal 1))) key).isNone
#guard (provide (values "Int" (some (close false false
    (letHere "ys" finalProbe (literal 1))))) target).isNone

-- A lexical Int named None is a production context probe by spelling.
def shadowProbe : Expr :=
  let rhs := branch (refAt "p" 2) (refAt "None" 3) (.mk (.int 7) (atPos 4)) (atPos 12) (atPos 1)
  binding ⟨"z",atPos 206⟩ (atPos 106) (atPos 1060) (atPos 16) rhs (refAt "z" 5) (atPos 26) (atPos 6)

def shadowFn := callable (library { choose with
  params := [formal "p" "Bool", formal "None" "Int"], ret := ty "Int", body := .mk [] shadowProbe default })

def shadowCheck (record : Bool) :=
  (Check.blockAt checkDepth (.mk [] shadowProbe default) (some .int)).run
    { forFn with record, body := { ctx := .fn, scopes := [[("None", .int, .none), ("p", .bool, .none)]] } }

#guard execute shadowFn key [.bool true, .int 19] == some (.scalar .int, .ok (.int 19))
#guard execute shadowFn key [.bool false, .int 19] == some (.scalar .int, .ok (.int 7))

#guard match declaration shadowFn key, shadowCheck false, shadowCheck true with
  | some ⟨t, a⟩, .ok (p,_), .ok (v,s) =>
    t == .scalar .int && p.ty == .int && v.ty == .int &&
    s.resAt.get? (0,103,104) == some (.local_ "None") && s.wantAt.isEmpty &&
    a.check.order.map (·.lo) == [2,3,4,1,5,6] && visits s == #[4,2,3,1,5,6] &&
    !observed a s
  | _,_,_ => false

end F0029.Raw.Provider.Controls
