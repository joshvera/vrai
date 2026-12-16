import Pipeline.Surface.Tr.Expr

/-! Experimental F0019 / #248. The reachable slice of car_talk_puzzle.model_1.
Keep source sites fixed while varying both exponents, both expected answers
and the base case, operation and decrement in the recursive function. -/

namespace Pipeline.Surface.Tr.CarTalk
open _root_.Surface TypedTLA

structure Power where
  initial : Int
  decrement : Int
  multiply : Bool

structure Puzzle where
  power : Power
  first : Int
  second : Int
  left : Int
  right : Int

def original : Puzzle := ⟨⟨1,1,true⟩,5,4,242,121⟩

def path (x : String) (s : Span) : _root_.Surface.Path := ⟨[⟨x,s⟩],s⟩
def ty (x : String) (s : Span) : _root_.Surface.TypeExpr := .mk (.path (path x s) []) s
def ref (x : String) (s : Span) : SExpr := .mk (.path (path x s)) s
def lit (n : Int) (s : Span) : SExpr := .mk (.int n) s
def bin (op : _root_.Surface.BinaryOp) (l r : SExpr) (s : Span) : SExpr := .mk (.binary op l r) s
def invoke (site : Span) (a b : SExpr) (sp : Span) : SExpr :=
  .mk (.call (ref "pow" site) [.mk none a,.mk none b]) sp

def test := bin .eq (ref "exp" ⟨1758,1761⟩) (lit 0 ⟨1765,1766⟩) ⟨1758,1766⟩
def Power.pred (p : Power) :=
  bin .sub (ref "exp" ⟨1797,1800⟩) (lit p.decrement ⟨1803,1804⟩) ⟨1797,1804⟩
def Power.again (p : Power) :=
  invoke ⟨1787,1790⟩ (ref "base" ⟨1791,1795⟩) p.pred ⟨1787,1805⟩
def Power.product (p : Power) :=
  bin (if p.multiply then .mul else .add) (ref "base" ⟨1780,1784⟩) p.again ⟨1780,1805⟩
def Power.body (p : Power) : SExpr :=
  .mk (.if_ test (.mk [] (lit p.initial ⟨1769,1770⟩) ⟨1767,1772⟩)
    (some (.mk (.block (.mk [] p.product ⟨1778,1807⟩)) ⟨1778,1807⟩))) ⟨1755,1807⟩
def Power.fn (p : Power) : SFn :=
  { isSpec := false, kind := .fn, name := ⟨"pow",⟨1717,1720⟩⟩, selfParam := none,
    params := [.mk ⟨"base",⟨1721,1725⟩⟩ (ty "Int" ⟨1727,1730⟩) ⟨1721,1730⟩,
               .mk ⟨"exp",⟨1732,1735⟩⟩ (ty "Int" ⟨1737,1740⟩) ⟨1732,1740⟩],
    ret := ty "Int" ⟨1745,1748⟩, body := .mk [] p.body ⟨1749,1809⟩, span := ⟨1714,1809⟩ }

def Puzzle.lhs (p : Puzzle) : SExpr :=
  .mk (.tuple [
    bin .sub (invoke ⟨1887,1890⟩ (lit 3 ⟨1891,1892⟩) (lit p.first ⟨1894,1895⟩) ⟨1887,1896⟩)
      (lit 1 ⟨1899,1900⟩) ⟨1887,1900⟩,
    bin .add (lit 40 ⟨1902,1904⟩)
      (invoke ⟨1907,1910⟩ (lit 3 ⟨1911,1912⟩) (lit p.second ⟨1914,1915⟩) ⟨1907,1916⟩)
      ⟨1902,1916⟩]) ⟨1886,1917⟩
def Puzzle.rhs (p : Puzzle) : SExpr :=
  .mk (.tuple [lit p.left ⟨1922,1925⟩,lit p.right ⟨1927,1930⟩]) ⟨1921,1931⟩
def Puzzle.expression (p : Puzzle) := bin .eq p.lhs p.rhs ⟨1886,1931⟩
def Puzzle.predicate (p : Puzzle) : SFn :=
  { isSpec := false, kind := .fn, name := ⟨"model_1_prints",⟨1855,1869⟩⟩, selfParam := none,
    params := [], ret := ty "Bool" ⟨1875,1879⟩,
    body := .mk [] p.expression ⟨1880,1933⟩, span := ⟨1852,1933⟩ }

def ints : List (Nat × Nat) :=
  [(1758,1761),(1765,1766),(1769,1770),(1755,1807),(1780,1784),(1787,1805),
   (1791,1795),(1797,1800),(1803,1804),(1887,1896),(1891,1892),(1894,1895),
   (1899,1900),(1902,1904),(1907,1916),(1911,1912),(1914,1915),(1922,1925),(1927,1930)]

def sites : List (Nat × Nat) := [(1787,1790),(1887,1890),(1907,1910)]

structure Reads (p : Power) (st : Check.St) : Prop where
  want : st.wantAt.isEmpty = true
  monoWant : st.monoWant.isEmpty = true
  monoTy : st.monoTy.isEmpty = true
  monoRes : st.monoRes.isEmpty = true
  numbers : ∀ s ∈ ints, st.tyAt.get? (0,s) = some .int
  left : st.tyAt.get? (0,1886,1917) = some (.tuple [.int,.int])
  right : st.tyAt.get? (0,1921,1931) = some (.tuple [.int,.int])
  cond : st.resAt.get? (0,1758,1761) = some (.local_ "exp")
  factor : st.resAt.get? (0,1780,1784) = some (.local_ "base")
  base : st.resAt.get? (0,1791,1795) = some (.local_ "base")
  exp : st.resAt.get? (0,1797,1800) = some (.local_ "exp")
  calls : ∀ s ∈ sites, st.resAt.get? (0,s) = some (.fn "pow")
  decl : st.fnDefs.get? "pow" = some (p.fn,0)
  signature : st.callables.get? "pow" = some (.fn [.int,.int] .int)

end Pipeline.Surface.Tr.CarTalk
