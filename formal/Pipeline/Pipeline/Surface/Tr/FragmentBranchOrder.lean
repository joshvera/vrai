import Pipeline.Surface.Tr.FragmentBranchWitness

/-! # Experimental F0019 / #248, distinguish a full segment from a global unwind -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Initializers
open _root_.Surface TypedChain Branch
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

variable {s : Schema} {d : Nat} {sel : Bool} {o : String} {ρ : Env}
  {ps ws : List Mark} {n : Nat}

theorem split_init {I K ss} (b : Sequential.Binding)
    (c : Spine I K ρ (b.stmt :: ss) ps ws n) :
    ∃ w xs us ys vs i j, I w b.value ρ xs us i ∧
      Spine I K ((b.binder.text,.tag w) :: ρ) ss ys vs j ∧
      ps = xs ++ ys ∧ ws = us ++ vs ∧ n = max i j + 1 := by
  generalize eq : b.stmt :: ss = stmts at c
  cases c with
  | done => contradiction
  | step a _ init rest =>
    cases b; cases a; cases eq
    exact ⟨_,_,_,_,_,_,_,init,rest,rfl,rfl,rfl⟩

theorem terminal {I K} (c : Spine I K ρ [] ps ws n) : K ρ ps ws n := by
  cases c
  assumption

theorem inside {ss t p sp}
    (v : Value s (d+1) sel o (.mk (.block (.mk ss t p)) sp) ρ ps ws n) :
    ∃ qs us a, Spine (Value s d false) (Value s d sel o t) ρ ss qs us a ∧
      ps = .root o sp :: qs ∧ ws = us ++ [.root o sp] ∧ n = a+1 := by
  rcases v with ⟨_,atom,_⟩ | ⟨_,_,_,_,_,_,_,eq,c,rfl,rfl,rfl⟩
  · cases atom
  cases eq
  exact ⟨_,_,_,c,rfl,rfl,rfl⟩

theorem path {u sp} (v : Value s (d+1) sel o (.mk (.path u) sp) ρ ps ws n) :
    ∃ m, Atom s ρ sel (.mk (.path u) sp) o m ∧ ps = [m] ∧ ws = [m] ∧ n = 1 := by
  rcases v with atom | ⟨_,_,_,_,_,_,_,eq,_⟩
  · exact atom
  cases eq

def ctorB : Mark := .ctor "E" ⟨[ident "E" 303,ident "B" 306],⟨303,307⟩⟩ ⟨303,307⟩
def innerRoot : Mark := .root "E" ⟨301,310⟩
def outerRoot : Mark := .root "E" ⟨300,311⟩
def keyRead : Mark := .use "E" (useAt "k" 321)
def blockRoot : Mark := .root "E" ⟨296,324⟩

theorem localMark {p w} {r : LocalRef} (a : Atom s ρ sel r.name o p)
    (hit : ρ.lookup r.use.text = some (.tag w)) : o = w ∧ p = .use w r := by
  generalize eq : r.name = e at a
  cases a with
  | ctor tree =>
    cases eq
    cases tree with
    | bare b => rw [b.absent] at hit; contradiction
  | use a found =>
    cases a; cases r; cases eq
    rw [hit] at found
    cases found; exact ⟨rfl,rfl⟩

theorem qualified {x y q sp p} (a : Atom s ρ sel (.mk (.path ⟨[x,y],q⟩) sp) o p) :
    o = x.text ∧ p = .ctor x.text ⟨[x,y],q⟩ sp := by
  cases a with
  | ctor tree =>
    cases tree with
    | qualified name _ => cases name; exact ⟨rfl,rfl⟩

theorem key_order (v : Value s (d+3) false o key.value ρ ps ws n) :
    o = "E" ∧ ps = [outerRoot,innerRoot,ctorB] ∧ ws = [ctorB,innerRoot,outerRoot] ∧ n = 3 := by
  obtain ⟨_,_,_,c,rfl,rfl,rfl⟩ := inside v
  obtain ⟨_,_,_,u,rfl,rfl,rfl⟩ := inside (terminal c)
  obtain ⟨_,a,rfl,rfl,rfl⟩ := path (terminal u)
  obtain ⟨rfl,rfl⟩ := qualified a
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- One statement, three initializer marks, then the returned local
and finally the enclosing root. Neither shallow width nor recursively
moving all roots to the end of the list gets this order right. -/
theorem order (v : Value s 15 sel o blockKey ρ ps ws n) :
    ps = [blockRoot,outerRoot,innerRoot,ctorB,keyRead] ∧
    ws = [ctorB,innerRoot,outerRoot,keyRead,blockRoot] ∧
    ps.length = 5 ∧ Scoped.extent 15 blockKey = 3 ∧ ws ≠ Scoped.writes ps := by
  obtain ⟨_,_,_,c,rfl,rfl,rfl⟩ := inside v
  obtain ⟨_,_,_,_,_,_,_,init,rest,rfl,rfl,rfl⟩ := split_init key c
  obtain ⟨rfl,rfl,rfl,rfl⟩ := key_order init
  obtain ⟨_,a,rfl,rfl,rfl⟩ := path (terminal rest)
  obtain ⟨rfl,rfl⟩ := localMark (r := useAt "k" 321) (w := "E") a rfl
  exact ⟨rfl,rfl,rfl,rfl,by intro bad; cases bad⟩

theorem order_of_plan (plan : Branch.Plan s (head .sideLet) ps ws) :
    ps.take 5 = [blockRoot,outerRoot,innerRoot,ctorB,keyRead] ∧
    ws.take 5 = [ctorB,innerRoot,outerRoot,keyRead,blockRoot] ∧
    ws.take 5 ≠ Scoped.writes (ps.take 5) := by
  obtain ⟨_,_,_,_,_,_,_,body,c,_⟩ := plan
  cases body
  obtain ⟨_,_,_,_,_,_,l,_,rfl,rfl,_⟩ := terminal c
  obtain ⟨rfl,rfl,_⟩ := order l
  exact ⟨rfl,rfl,by intro bad; cases bad⟩

end Pipeline.Surface.Tr.Fragment.Witness.Initializers
