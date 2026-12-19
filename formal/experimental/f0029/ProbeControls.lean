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

end F0029.Raw.Provider.Controls
