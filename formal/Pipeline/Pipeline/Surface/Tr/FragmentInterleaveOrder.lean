import Pipeline.Surface.Tr.FragmentInterleaveWitness

/-! # Experimental F0019 / #248, exact writes for the right-first mixed prefix -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Interleave
open _root_.Surface TypedChain Branch
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open TagCopies (outer)
open Initializers (localMark qualified)

variable {s : Schema} {ps ws : List Mark} {ρ : Env} {n d : Nat}
  {sel : Bool} {o : String} {σ : SortTy}

theorem next_entry {I K ss} (b : Sequential.Binding)
    (c : Line true I K ρ (b.stmt :: ss) ps ws n) :
    ∃ w xs us ys vs i j, Entry true I w b.value ρ xs us i ∧
      Line true I K ((b.binder.text,w) :: ρ) ss ys vs j ∧
      ps = xs ++ ys ∧ ws = us ++ vs := by
  generalize eq : b.stmt :: ss = stmts at c
  cases c with
  | done => contradiction
  | step a _ init rest =>
    cases b; cases a; cases eq
    exact ⟨_,_,_,_,_,_,_,init,rest,rfl,rfl⟩

theorem tail {I K} (c : Line true I K ρ [] ps ws n) : K ρ ps ws n := by
  cases c
  assumption

theorem path {p sp} (v : Branch.Tree true s (d+1) sel o (.mk (.path p) sp) ρ ps ws n) :
    ∃ m, Atom s ρ sel (.mk (.path p) sp) o m ∧ ps = [m] ∧ ws = [m] := by
  rcases v with ⟨_,a,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,eq,_⟩
  · exact ⟨_,a,rfl,rfl⟩
  cases eq

theorem inside {ss t p sp}
    (v : Branch.Tree true s (d+1) sel o (.mk (.block (.mk ss t p)) sp) ρ ps ws n) :
    ∃ qs us a, Line true (Branch.Tree true s d false) (Branch.Tree true s d sel o t) ρ ss qs us a ∧
      ps = .root o sp :: qs ∧ ws = us ++ [.root o sp] := by
  rcases v with ⟨_,atom,_⟩ | ⟨_,_,_,_,_,_,_,eq,c,rfl,rfl,_⟩
  · cases atom
  cases eq
  exact ⟨_,_,_,c,rfl,rfl⟩

theorem qualified_init {x y q sp}
    (v : Entry true (Branch.Tree true s (d+1) false) σ (.mk (.path ⟨[x,y],q⟩) sp) ρ ps ws n) :
    σ = .tag x.text ∧ ps = [.ctor x.text ⟨[x,y],q⟩ sp] ∧ ws = ps := by
  cases v with
  | variant t =>
    obtain ⟨_,a,rfl,rfl⟩ := path t
    obtain ⟨rfl,rfl⟩ := qualified a
    exact ⟨rfl,rfl,rfl⟩

theorem hit_init {r : LocalRef}
    (v : Entry true (Branch.Tree true s (d+1) false) σ r.name ρ ps ws n)
    (hit : ρ.lookup r.use.text = some (.tag o)) :
    σ = .tag o ∧ ps = [.use o r] ∧ ws = ps := by
  generalize eq : r.name = e at v
  cases v with
  | variant t =>
    subst e
    obtain ⟨_,a,rfl,rfl⟩ := path t
    obtain ⟨rfl,rfl⟩ := localMark (r := r) a hit
    exact ⟨rfl,rfl,rfl⟩
  | literal | block => cases eq
  | copy x _ found =>
    cases r; cases x; cases eq
    rw [hit] at found
    cases found

theorem num_init {r : LocalRef}
    (v : Entry true (Branch.Tree true s (d+1) false) σ r.name ρ ps ws n)
    (hit : ρ.lookup r.use.text = some .int) :
    σ = .int ∧ ps = [.copy r] ∧ ws = ps := by
  generalize eq : r.name = e at v
  cases v with
  | variant t =>
    subst e
    obtain ⟨_,a,_,_⟩ := path t
    change Atom s ρ false r.name _ _ at a
    generalize hp : r.name = u at a
    cases a with
    | ctor tree =>
      cases hp
      cases tree with
      | bare b => have miss := b.absent; rw [hit] at miss; contradiction
    | use x found => cases r; cases x; cases hp; rw [hit] at found; cases found
  | literal | block => cases eq
  | copy x _ _ => cases r; cases x; cases eq; exact ⟨rfl,rfl,rfl⟩

theorem literal_init {v sp}
    (p : Entry true (Branch.Tree true s (d+1) false) σ (.mk (.int v) sp) ρ ps ws n) :
    σ = .int ∧ ps = [.number sp] ∧ ws = ps := by
  cases p with
  | variant t =>
    rcases t with ⟨_,a,_⟩ | ⟨_,_,_,_,_,_,_,eq,_⟩
    · cases a
    cases eq
  | literal => exact ⟨rfl,rfl,rfl⟩

def start : List Mark :=
  [.ctor "E" ⟨[ident "E" 302,ident "B" 305],⟨302,306⟩⟩ ⟨302,306⟩,.number ⟨310,311⟩]
def inner : List Mark :=
  [.use "E" (useAt "None" 321),.copy (useAt "n" 329),.copy (useAt "None" 331),
   .ctor "F" ⟨[ident "F" 337,ident "X" 340],⟨337,341⟩⟩ ⟨337,341⟩,.use "E" (useAt "x" 343)]

def sourceOrder : List Mark :=
  start ++ [.root "E" ⟨312,318⟩,.use "E" (useAt "None" 313),.root "E" ⟨319,347⟩] ++ inner
def checkOrder : List Mark :=
  start ++ inner ++ [.root "E" ⟨319,347⟩,.use "E" (useAt "None" 313),.root "E" ⟨312,318⟩]

theorem order (plan : Schedule s (head true) ps ws) : ps = sourceOrder ∧ ws = checkOrder := by
  obtain ⟨_,_,_,_,_,_,_,body,c,_⟩ := plan
  cases body
  obtain ⟨_,_,_,_,_,_,_,init,rest,rfl,rfl⟩ := next_entry outer c
  obtain ⟨rfl,rfl,rfl⟩ := qualified_init init
  obtain ⟨_,_,_,_,_,_,_,num,sides,rfl,rfl⟩ := next_entry number rest
  obtain ⟨rfl,rfl,rfl⟩ := literal_init num
  obtain ⟨_,_,_,_,_,_,l,r,rfl,rfl,_⟩ := tail sides
  obtain ⟨_,_,_,c0,rfl,rfl⟩ := inside r
  obtain ⟨_,_,_,_,_,_,_,cp,c1,rfl,rfl⟩ := next_entry capture c0
  obtain ⟨rfl,rfl,rfl⟩ := hit_init (r := useAt "None" 321) (o := "E") cp rfl
  obtain ⟨_,_,_,_,_,_,_,sh,c2,rfl,rfl⟩ := next_entry shadow c1
  obtain ⟨rfl,rfl,rfl⟩ := num_init (r := useAt "n" 329) sh rfl
  obtain ⟨_,_,_,_,_,_,_,j,c3,rfl,rfl⟩ := next_entry copy c2
  obtain ⟨rfl,rfl,rfl⟩ := num_init (r := useAt "None" 331) j rfl
  obtain ⟨_,_,_,_,_,_,_,f,c4,rfl,rfl⟩ := next_entry other c3
  obtain ⟨rfl,rfl,rfl⟩ := qualified_init f
  obtain ⟨_,a,rfl,rfl⟩ := path (tail c4)
  obtain ⟨rfl,rfl⟩ := localMark (r := useAt "x" 343) (w := "E") a rfl
  obtain ⟨_,_,_,side,rfl,rfl⟩ := inside l
  obtain ⟨_,a,rfl,rfl⟩ := path (tail side)
  obtain ⟨_,rfl⟩ := localMark (r := useAt "None" 313) (w := "E") a rfl
  exact ⟨rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.Interleave
