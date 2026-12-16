import Pipeline.Surface.Tr.FragmentDerivedWitness

/-! # Experimental F0019 / #248, actual order and owner restoration -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Derived
open _root_.Surface TypedChain Branch
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open Interleave (next_entry tail inside qualified_init hit_init literal_init num_init)

variable {s : Schema} {ps ws : List Mark} {ρ : Env} {n d : Nat}

theorem bareMark {o sel m} {r : LocalRef} (a : Atom s ρ sel r.name o m)
    (miss : ρ.lookup r.use.text = none) :
    m = .ctor o ⟨[r.use],r.path⟩ r.ref := by
  generalize eq : r.name = e at a
  cases a with
  | ctor => cases eq; rfl
  | use x hit =>
    cases r; cases x; cases eq
    rw [miss] at hit
    cases hit

def segment : List Mark :=
  [.ctor "F" ⟨[ident "F" 312,ident "X" 315],⟨312,316⟩⟩ ⟨312,316⟩,
   .use "F" (useAt "None" 317),.number ⟨322,323⟩]

theorem number_order {σ} (v : Entry true (Branch.Tree true s (d+2) false) σ number.value ρ ps ws n) :
    σ = .int ∧ ps = .number ⟨306,324⟩ :: segment ∧ ws = segment ++ [.number ⟨306,324⟩] := by
  obtain ⟨rfl,_,_,_,c,rfl,rfl⟩ := IntScope.intBlock v
  obtain ⟨_,_,_,_,_,_,_,init,c1,rfl,rfl⟩ := next_entry shadow c
  obtain ⟨rfl,rfl,rfl⟩ := qualified_init init
  obtain ⟨_,_,_,_,_,_,_,z,c2,rfl,rfl⟩ := next_entry relay c1
  obtain ⟨rfl,rfl,rfl⟩ := hit_init (r := useAt "None" 317) (o := "F") z rfl
  obtain ⟨_,rfl,rfl⟩ := literal_init (tail c2)
  exact ⟨rfl,rfl,rfl⟩

def tag : Mark := .ctor "E" ⟨[ident "E" 328,ident "B" 331],⟨328,332⟩⟩ ⟨328,332⟩
def left : Mark := .ctor "E" ⟨[ident "None" 299],⟨299,303⟩⟩ ⟨299,303⟩
def right : Mark := .ctor "E" ⟨[ident "None" 338],⟨338,342⟩⟩ ⟨338,342⟩

def sourceOrder (rev : Bool) : List Mark := if rev then
  [.number ⟨297,298⟩,.root "E" ⟨298,304⟩,left,.root "E" ⟨304,333⟩,.number ⟨306,324⟩] ++
    segment ++ [.copy (useAt "n" 326),tag]
  else [.number ⟨306,324⟩] ++ segment ++ [.root "E" ⟨324,333⟩,.copy (useAt "n" 326),tag,
    .root "E" ⟨334,347⟩,.copy (useAt "n" 336),right]

def checkOrder (rev : Bool) : List Mark := if rev then
  [.number ⟨297,298⟩] ++ segment ++ [.number ⟨306,324⟩,.copy (useAt "n" 326),tag,
    .root "E" ⟨304,333⟩,left,.root "E" ⟨298,304⟩]
  else segment ++ [.number ⟨306,324⟩,.copy (useAt "n" 326),tag,.root "E" ⟨324,333⟩,
    .copy (useAt "n" 336),right,.root "E" ⟨334,347⟩]

theorem order {rev} (plan : Schedule s (head rev) ps ws) :
    ps = sourceOrder rev ∧ ws = checkOrder rev := by
  obtain ⟨_,_,_,_,_,_,_,body,c,_⟩ := plan
  cases rev <;> cases body
  · obtain ⟨_,_,_,_,_,_,_,v,c0,rfl,rfl⟩ := next_entry number c
    obtain ⟨rfl,rfl,rfl⟩ := number_order v
    obtain ⟨_,_,_,_,_,_,l,r,rfl,rfl,_⟩ := tail c0
    obtain ⟨_,_,_,lhs,rfl,rfl⟩ := inside l
    obtain ⟨_,_,_,_,_,_,_,j,c1,rfl,rfl⟩ := next_entry reuse lhs
    obtain ⟨rfl,rfl,rfl⟩ := num_init (r := useAt "n" 326) j rfl
    obtain ⟨_,a,rfl,rfl⟩ := Interleave.path (tail c1)
    obtain ⟨rfl,rfl⟩ := Initializers.qualified a
    obtain ⟨_,_,_,rhs,rfl,rfl⟩ := inside r
    obtain ⟨_,_,_,_,_,_,_,m,c2,rfl,rfl⟩ := next_entry sibling rhs
    obtain ⟨rfl,rfl,rfl⟩ := num_init (r := useAt "n" 336) m rfl
    obtain ⟨_,a,rfl,rfl⟩ := Interleave.path (tail c2)
    obtain rfl := bareMark (r := useAt "None" 338) a rfl
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,i,c0,rfl,rfl⟩ := next_entry first c
  obtain ⟨rfl,rfl,rfl⟩ := literal_init i
  obtain ⟨_,_,_,_,_,_,l,r,rfl,rfl,_⟩ := tail c0
  obtain ⟨_,_,_,rhs,rfl,rfl⟩ := inside r
  obtain ⟨_,_,_,_,_,_,_,v,c1,rfl,rfl⟩ := next_entry number rhs
  obtain ⟨rfl,rfl,rfl⟩ := number_order v
  obtain ⟨_,_,_,_,_,_,_,j,c2,rfl,rfl⟩ := next_entry reuse c1
  obtain ⟨rfl,rfl,rfl⟩ := num_init (r := useAt "n" 326) j rfl
  obtain ⟨_,a,rfl,rfl⟩ := Interleave.path (tail c2)
  obtain ⟨rfl,rfl⟩ := Initializers.qualified a
  obtain ⟨_,_,_,lhs,rfl,rfl⟩ := inside l
  obtain ⟨_,a,rfl,rfl⟩ := Interleave.path (tail lhs)
  obtain rfl := bareMark (r := useAt "None" 299) a rfl
  exact ⟨rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.Derived
