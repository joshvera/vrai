import Pipeline.Surface.Tr.FragmentIntScopeWitness

/-! # Experimental F0019 / #248, roots follow the complete integer segment -/

namespace Pipeline.Surface.Tr.Fragment.Witness.IntScope
open _root_.Surface TypedChain Branch
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open TagCopies (outer)
open Initializers (localMark)
open Interleave (number next_entry tail qualified_init literal_init num_init inside)

variable {s : Schema} {ps ws : List Mark} {ρ : Env} {n d : Nat} {σ : SortTy}

theorem endpoint {I K ss} (c : Line true I K ρ ss ps ws n) :
    ∃ env xs us a, K env xs us a := by
  unfold Line at c
  generalize eq : () = z at c
  clear eq
  induction c with
  | done t => exact ⟨_,_,_,_,t⟩
  | step _ _ _ _ ih => exact ih

theorem intBlock {v q p sp ss}
    (init : Entry true (Branch.Tree true s (d+2) false) σ
      (.mk (.block (.mk ss (.mk (.int v) q) p)) sp) ρ ps ws n) :
    σ = .int ∧ ∃ xs us a, Line true (Branch.Tree true s (d+2) false)
      (Entry true (Branch.Tree true s (d+2) false) .int (.mk (.int v) q)) ρ ss xs us a ∧
      ps = .number sp :: xs ∧ ws = us ++ [.number sp] := by
  cases init with
  | variant t =>
    obtain ⟨_,_,_,c,_⟩ := inside t
    obtain ⟨_,_,_,_,a⟩ := endpoint c
    rcases a with ⟨_,atom,_⟩ | ⟨_,_,_,_,_,_,_,eq,_⟩
    · cases atom
    cases eq
  | block c => exact ⟨rfl,_,_,_,c.line,rfl,rfl⟩

theorem intGroup {r : LocalRef} {p sp}
    (init : Entry true (Branch.Tree true s (d+2) false) σ
      (.mk (.block (.mk [] r.name p)) sp) ρ ps ws n)
    (hit : ρ.lookup r.use.text = some .int) :
    σ = .int ∧ ps = [.number sp,.copy r] ∧ ws = [.copy r,.number sp] := by
  cases init with
  | variant t =>
    obtain ⟨_,_,_,c,_⟩ := inside t
    have impossible := num_init (r := r) (.variant (tail c)) hit
    cases impossible.1
  | block c =>
    obtain ⟨_,rfl,rfl⟩ := num_init (r := r) (tail c.line) hit
    exact ⟨rfl,rfl,rfl⟩

def tag : Mark := .ctor "E" ⟨[ident "E" 302,ident "B" 305],⟨302,306⟩⟩ ⟨302,306⟩
def lhs : Mark := .use "E" (useAt "None" 313)
def rhs : Mark := .use "E" (useAt "None" 339)
def mid : List Mark := [.copy (useAt "None" 330),.number ⟨334,335⟩]
def sourceOrder (rev : Bool) : List Mark := if rev then
  [tag,.number ⟨310,311⟩,.root "E" ⟨312,318⟩,lhs,.root "E" ⟨319,347⟩,
   .number ⟨321,336⟩,.number ⟨326,329⟩,.copy (useAt "n" 327)] ++ mid ++ [.copy (useAt "j" 337),rhs]
  else [tag,.number ⟨308,312⟩,.number ⟨310,311⟩,lhs,rhs]

def checkOrder (rev : Bool) : List Mark := if rev then
  [tag,.number ⟨310,311⟩,.copy (useAt "n" 327),.number ⟨326,329⟩] ++ mid ++
  [.number ⟨321,336⟩,.copy (useAt "j" 337),rhs,.root "E" ⟨319,347⟩,lhs,.root "E" ⟨312,318⟩]
  else [tag,.number ⟨310,311⟩,.number ⟨308,312⟩,lhs,rhs]

theorem order {rev} (plan : Schedule s (head rev) ps ws) :
    ps = sourceOrder rev ∧ ws = checkOrder rev := by
  obtain ⟨_,_,_,_,_,_,_,body,c,_⟩ := plan
  cases rev <;> cases body <;>
    obtain ⟨_,_,_,_,_,_,_,init,rest,rfl,rfl⟩ := next_entry outer c <;>
    obtain ⟨rfl,rfl,rfl⟩ := qualified_init init
  · obtain ⟨_,_,_,_,_,_,_,v,c0,rfl,rfl⟩ := next_entry seven rest
    obtain ⟨rfl,_,_,_,c1,rfl,rfl⟩ := intBlock v
    obtain ⟨_,rfl,rfl⟩ := literal_init (tail c1)
    obtain ⟨_,_,_,_,_,_,l,r,rfl,rfl,_⟩ := tail c0
    obtain ⟨_,x,rfl,rfl⟩ := Interleave.path l
    obtain ⟨rfl,rfl⟩ := localMark (r := useAt "None" 313) (w := "E") x rfl
    obtain ⟨_,y,rfl,rfl⟩ := Interleave.path r
    obtain ⟨_,rfl⟩ := localMark (r := useAt "None" 339) (w := "E") y rfl
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,num,sides,rfl,rfl⟩ := next_entry number rest
  obtain ⟨rfl,rfl,rfl⟩ := literal_init num
  obtain ⟨_,_,_,_,_,_,l,r,rfl,rfl,_⟩ := tail sides
  obtain ⟨_,_,_,c0,rfl,rfl⟩ := inside r
  obtain ⟨_,_,_,_,_,_,_,j,c1,rfl,rfl⟩ := next_entry inner c0
  obtain ⟨rfl,_,_,_,b0,rfl,rfl⟩ := intBlock j
  obtain ⟨_,_,_,_,_,_,_,sh,b1,rfl,rfl⟩ := next_entry shadow b0
  obtain ⟨rfl,rfl,rfl⟩ := intGroup (r := useAt "n" 327) sh rfl
  obtain ⟨_,_,_,_,_,_,_,z,b2,rfl,rfl⟩ := next_entry relay b1
  obtain ⟨rfl,rfl,rfl⟩ := num_init (r := useAt "None" 330) z rfl
  obtain ⟨_,rfl,rfl⟩ := literal_init (tail b2)
  obtain ⟨_,_,_,_,_,_,_,k,c2,rfl,rfl⟩ := next_entry reuse c1
  obtain ⟨rfl,rfl,rfl⟩ := num_init (r := useAt "j" 337) k rfl
  obtain ⟨_,a,rfl,rfl⟩ := Interleave.path (tail c2)
  obtain ⟨rfl,rfl⟩ := localMark (r := useAt "None" 339) (w := "E") a rfl
  obtain ⟨_,_,_,side,rfl,rfl⟩ := inside l
  obtain ⟨_,a,rfl,rfl⟩ := Interleave.path (tail side)
  obtain ⟨_,rfl⟩ := localMark (r := useAt "None" 313) (w := "E") a rfl
  exact ⟨rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.IntScope
