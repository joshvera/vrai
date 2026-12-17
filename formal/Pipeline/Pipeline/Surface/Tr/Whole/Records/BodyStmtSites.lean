import Pipeline.Surface.Tr.Whole.Records.BodySlotOrder
import Pipeline.Surface.Tr.Whole.Records.BodyStmtProbe

/-! F0019, #440. Count the callee key, including when the checker
returns without recording it. A path's expression span can differ
from its resolution span, and both roles can use the same bytes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
open _root_.Surface
open BodyLimits.Occurrence
open BodyHistory.Slots (Walk statements blockSites functions sourceFns bodySites)

variable {α : Type} {a b : Collect} {k : Key} {n i j : Nat}

def AtLeast (k : Key) (f : Collect) (n : Nat) :=
  ∀ xs ys, f.run xs = some ((),ys) → xs.count k + n ≤ ys.count k

def AtMost (k : Key) (f : Collect) (n : Nat) :=
  ∃ xs ys, f.run xs = some ((),ys) ∧ ys.count k ≤ xs.count k + n

private theorem parts {xs ys} (h : (a >>= fun _ => b).run xs = some ((),ys)) :
    ∃ zs, a.run xs = some ((),zs) ∧ b.run zs = some ((),ys) := by
  rw [StateT.run_bind] at h
  cases e : a.run xs with
  | none => rw [e] at h; contradiction
  | some z => obtain ⟨⟨⟩,zs⟩ := z; rw [e] at h; exact ⟨zs,rfl,h⟩

theorem AtLeast.seq (p : AtLeast k a i) (q : AtLeast k b j) :
    AtLeast k (a >>= fun _ => b) (i+j) := by
  intro xs ys h
  obtain ⟨zs,l,r⟩ := parts h
  rw [← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_right (p _ _ l) _) (q _ _ r)

theorem AtMost.split (h : AtMost k (a >>= fun _ => b) n)
    (p : AtLeast k a i) (q : AtLeast k b j) :
    AtMost k a (n-j) ∧ AtMost k b (n-i) := by
  obtain ⟨xs,ys,h,bound⟩ := h
  obtain ⟨zs,l,r⟩ := parts h
  have := p _ _ l
  have := q _ _ r
  exact ⟨⟨xs,zs,l,by omega⟩,⟨zs,ys,r,by omega⟩⟩

abbrev Grows (k : Key) (f : Collect) := AtLeast k f 0

private theorem seq (p : Grows k a) (q : Grows k b) :
    Grows k (a >>= fun _ => b) := p.seq q

private theorem pureStep : Grows k (pure ()) := by
  intro x y h; cases h; exact Nat.le_refl _

theorem mark {role sp} : Grows k (add role sp) := by
  intro x y h; cases h; simp [List.count_cons]

theorem many {xs : List α} {f : α → Collect} (p : ∀ x, Grows k (f x)) :
    Grows k (xs.forM f) := by
  induction xs with
  | nil => exact pureStep
  | cons x xs ih => exact seq (p x) ih

theorem optional {x : Option α} {f : α → Collect} (p : ∀ x, Grows k (f x)) :
    Grows k (x.forM f) := by cases x; exact pureStep; exact p _

private def Yield (k : Key) (f : Walk (ForInStep Unit)) :=
  ∀ x y v, f.run x = some (v,y) → v = .yield () ∧ x.count k ≤ y.count k

private theorem loop {xs : List α} {f : α → Unit → Walk (ForInStep Unit)}
    (p : ∀ x, Yield k (f x ())) : Grows k (forIn xs () f) := by
  induction xs with
  | nil => exact pureStep
  | cons x xs ih =>
    intro l r h
    rw [List.forIn_cons,StateT.run_bind] at h
    cases e : (f x ()).run l with
    | none => rw [e] at h; contradiction
    | some z =>
      obtain ⟨v,m⟩ := z
      obtain ⟨rfl,le⟩ := p x _ _ _ e
      rw [e] at h
      exact Nat.le_trans le (ih m r h)

private theorem next {f : Walk (ForInStep Unit)} (p : Grows k a) (q : Yield k f) :
    Yield k (a >>= fun _ => f) := by
  intro x y v h
  rw [StateT.run_bind] at h
  cases e : a.run x with
  | none => rw [e] at h; contradiction
  | some z =>
    obtain ⟨⟨⟩,m⟩ := z
    rw [e] at h
    obtain ⟨rfl,le⟩ := q m y v h
    exact ⟨rfl,Nat.le_trans (p _ _ e) le⟩

private theorem yielded : Yield k (pure (.yield ())) := by
  intro x y v h; cases h; exact ⟨rfl,Nat.le_refl _⟩

local macro "count_keys" : tactic => `(tactic|
  repeat' first
    | exact mark | exact pureStep | exact yielded
    | apply seq | apply next
    | apply many | apply optional | apply loop
    | apply_assumption
    | split | intro x)

set_option maxHeartbeats 1500000 in
theorem node {d : Nat} {x : Node} : Grows k (visit d x) := by
  induction d generalizing x with
  | zero => intro a b h; rw [visit] at h; contradiction
  | succ d ih =>
    rw [visit.eq_def]
    dsimp only
    count_keys

theorem stmt {x d} : Grows k (statements d x) := by
  cases x <;> simp only [statements] <;>
    (repeat' first | apply node | apply seq | apply optional | intro)

private theorem fn {f} : Grows k (functionSites f) := by
  have h : ∀ d x, Grows k (visit d x) := fun _ _ => node
  unfold functionSites signature typeSites
  count_keys

private theorem item {i} : Grows k (itemSites i) := by
  have h : ∀ d x, Grows k (visit d x) := fun _ _ => node
  have g : ∀ f, Grows k (functionSites f) := fun _ => fn
  have entry : ∀ a, Grows k (entrySites a) := by
    intro a; cases a <;> simp only [entrySites,exprSites,typeSites] <;> count_keys
  cases i <;> simp only [itemSites,signature,exprSites,typeSites] <;> count_keys

theorem AtMost.each {xs : List α} {f : α → Collect} (h : AtMost k (xs.forM f) n)
    (g : ∀ x, Grows k (f x)) : ∀ x ∈ xs, AtMost k (f x) n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change AtMost k (f x >>= fun _ => xs.forM f) n at h
    obtain ⟨first,rest⟩ := h.split (g x) (many g)
    exact List.forall_mem_cons.mpr ⟨first,ih rest⟩

private theorem fromItem {x : Item} {f : FnItem} (h : AtMost k (itemSites x) 1)
    (mem : f ∈ functions x) : AtMost k (functionSites f) 1 := by
  have g : ∀ d x, Grows k (visit d x) := fun _ _ => node
  cases x <;> simp only [functions] at mem <;> try contradiction
  case fn => cases List.mem_singleton.mp mem; exact h
  case struct =>
    simp only [itemSites,typeSites] at h
    exact (h.split (by count_keys) (many fun _ => fn)).2.each (fun _ => fn) f mem
  case impl =>
    simp only [itemSites] at h
    have rest := (h.split (by count_keys) (seq (by count_keys) (many fun _ => fn))).2
    exact (rest.split (by count_keys) (many fun _ => fn)).2.each (fun _ => fn) f mem

theorem fileRoom {s : Check.St} {u : Nat} (inj : BodyLimits.SpanInjective s)
    (lt : u < s.units.size) : AtMost k (s.units[u]!.file.items.forM itemSites) 1 := by
  obtain ⟨ks,eq,nd⟩ := inj s.units[u]!.file (by
    rw [getElem!_pos s.units u lt]
    exact List.mem_map.mpr ⟨_,by simp,rfl⟩)
  unfold keys at eq
  obtain ⟨⟨⟨⟩,ys⟩,run,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨[],ys,run,by simp [nd.count]; split <;> decide⟩

theorem source {s : Check.St} {u : Nat} {f : FnItem} (inj : BodyLimits.SpanInjective s)
    (lt : u < s.units.size) (mem : f ∈ sourceFns s u) : AtMost k (bodySites f) 1 := by
  have file := fileRoom (k := k) inj lt
  obtain ⟨i,m,h⟩ := List.mem_flatMap.mp mem
  have bound := fromItem (file.each (fun _ => item) i m) h
  have g : ∀ d x, Grows k (visit d x) := fun _ _ => node
  unfold functionSites signature typeSites at bound
  exact (bound.split (by count_keys) node).2

def resolution (sp : Span) : Key := (.resolution,sp.lo,sp.hi)

private theorem charge (sp : Span) : AtLeast (resolution sp) (add .resolution sp) 1 := by
  intro x y h
  cases h
  change x.count (resolution sp) + 1 ≤ (resolution sp :: x).count (resolution sp)
  simp

def argSites (n : Nat) (a : Arg) : Collect :=
  match a with
  | .mk _ e => visit n (.expr e)

theorem arg (a : Arg) : Grows k (argSites n a) := by cases a; exact node

variable {e tail : Expr} {sp : Span} {recv : Option Expr} {args : List Arg}

private theorem direct {f : Collect} {t : Span} (paid : AtLeast k f 1) :
    AtLeast k (add .expression t >>= fun _ => f >>= fun _ => args.forM (argSites n)) 1 ∧
    (AtMost k (add .expression t >>= fun _ => f >>= fun _ => args.forM (argSites n)) 1 →
      (∀ r : Expr, none = some r → AtMost k (visit n (.expr r)) 0) ∧
      (∀ a ∈ args, AtMost k (argSites n a) 0)) := by
  refine ⟨AtLeast.seq mark (paid.seq (many arg)), fun room => ⟨by simp,?_⟩⟩
  have rest := (room.split mark (paid.seq (many arg))).2
  exact (rest.split paid (many arg)).2.each arg

/-- The walk records a method at the member, a direct or generic
call at the path, independently of the enclosing expression span. -/
theorem callee (site : Calls.CallSite e sp recv args) (n : Nat) :
    AtLeast (resolution sp) (visit n (.expr e)) 1 ∧
    (AtMost (resolution sp) (visit n (.expr e)) 1 →
      (∀ r, recv = some r → AtMost (resolution sp) (visit (n-1) (.expr r)) 0) ∧
      (∀ a ∈ args, AtMost (resolution sp) (argSites (n-1) a) 0)) := by
  cases n with
  | zero =>
    constructor
    · intro _ _ h; contradiction
    · rintro ⟨_,_,bad,_⟩; contradiction
  | succ n =>
    cases site
    case method =>
      rw [visit.eq_def]
      refine ⟨AtLeast.seq mark (AtLeast.seq node ((charge _).seq (many (arg (n := n))))),?_⟩
      intro room
      have rest := (room.split mark (AtLeast.seq node ((charge _).seq (many (arg (n := n)))))).2
      obtain ⟨receiver,after⟩ := rest.split node ((charge _).seq (many (arg (n := n))))
      exact ⟨by intro r eq; cases eq; exact receiver, (after.split (charge _) (many arg)).2.each arg⟩
    all_goals
      rw [visit.eq_def]
      apply direct
      cases n with
      | zero => intro _ _ h; contradiction
      | succ n =>
        dsimp only
        rw [visit.eq_def]
        first | exact AtLeast.seq mark (charge _)
              | exact AtLeast.seq mark ((charge _).seq (many fun _ => node))

def suffix (n : Nat) (xs : List Stmt) (tail : Expr) : Collect := do
  xs.forM (statements n)
  visit n (.expr tail)

private theorem siblings {xs : List Stmt} : Grows k (suffix n xs tail) :=
  seq (many fun _ => stmt) node

private theorem cons {x : Stmt} {xs : List Stmt} :
    suffix n (x::xs) tail = (statements n x >>= fun _ => suffix n xs tail) := by
  unfold suffix
  change ((statements n x >>= fun _ => xs.forM (statements n)) >>=
    fun _ => visit n (.expr tail)) = _
  rw [bind_assoc]

theorem AtMost.suffixCons {x xs} (room : AtMost k (suffix n (x :: xs) tail) 0) :
    AtMost k (statements n x) 0 ∧ AtMost k (suffix n xs tail) 0 := by
  rw [cons] at room
  exact room.split stmt siblings

variable {ann : Option TypeExpr} {p : Pattern} {s : Span} {xs : List Stmt}

private theorem head (site : Calls.CallSite e sp recv args) :
    AtLeast (resolution sp) (statements n (.let_ p ann e s)) 1 := by
  rw [statements]
  exact AtLeast.seq node (AtLeast.seq (optional fun _ => node) (callee site n).1)

/-- No sibling or recursively checked argument can spend the same key.
A method receiver is checked also during the negative action probe. -/
structure Separate (sp : Span) (n : Nat) (pre : List Stmt) (ann : Option TypeExpr)
    (recv : Option Expr) (args : List Arg) (xs : List Stmt) (tail : Expr) : Prop where
  earlier : ∀ x ∈ pre, AtMost (resolution sp) (statements n x) 0
  annotation : ∀ t, ann = some t → AtMost (resolution sp) (visit n (.ty t)) 0
  receiver : ∀ r, recv = some r → AtMost (resolution sp) (visit (n-1) (.expr r)) 0
  arguments : ∀ a ∈ args, AtMost (resolution sp) (argSites (n-1) a) 0
  later : AtMost (resolution sp) (suffix n xs tail) 0

theorem separate {pre : List Stmt} (site : Calls.CallSite e sp recv args)
    (room : AtMost (resolution sp) (suffix n (pre ++ .let_ p ann e s :: xs) tail) 1) :
    Separate sp n pre ann recv args xs tail := by
  have paid : AtLeast (resolution sp) (suffix n (.let_ p ann e s :: xs) tail) 1 := by
    rw [cons]; exact (head site).seq siblings
  rw [show suffix n (pre ++ .let_ p ann e s :: xs) tail =
      (pre.forM (statements n) >>= fun _ => suffix n (.let_ p ann e s :: xs) tail) by
        clear room
        induction pre with
        | nil => simp
        | cons a pre ih =>
          rw [List.cons_append,cons,ih]
          change _ = ((statements n a >>= fun _ => pre.forM (statements n)) >>= _)
          rw [bind_assoc]] at room
  obtain ⟨before,atHead⟩ := room.split (many fun _ => stmt) paid
  rw [cons] at atHead
  obtain ⟨first,later⟩ := atHead.split (head site) siblings
  rw [statements] at first
  have rhs := (first.split node (AtLeast.seq (optional fun _ => node) (callee site n).1)).2
  obtain ⟨annot,call⟩ := rhs.split (optional fun _ => node) (callee site n).1
  obtain ⟨receiver,arguments⟩ := (callee site n).2 call
  exact ⟨before.each (fun _ => stmt),by rintro _ rfl; exact annot,receiver,arguments,later⟩

theorem excludes {other : Span} (site : Calls.CallSite e other recv args)
    (apart : AtMost (resolution sp) (visit n (.expr e)) 0) : other ≠ sp := by
  rintro rfl
  obtain ⟨a,b,run,le⟩ := apart
  have := (callee site n).1 a b run
  omega

theorem AtLeast.member {xs : List α} {f : α → Collect} {x : α}
    (paid : AtLeast k (f x) 1) (all : ∀ a, Grows k (f a)) (mem : x ∈ xs) :
    AtLeast k (xs.forM f) 1 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact paid.seq (many all)
    · exact AtLeast.seq (all a) (ih m)

theorem AtMost.others {xs : List α} {f : α → Collect} {x : α}
    (room : AtMost k (xs.forM f) 1) (all : ∀ a, Grows k (f a))
    (mem : x ∈ xs) (paid : AtLeast k (f x) 1) :
    ∀ y ∈ xs, y ≠ x → AtMost k (f y) 0 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change AtMost k (f a >>= fun _ => xs.forM f) 1 at room
    intro y m ne
    rcases List.mem_cons.mp mem with rfl | h
    · exact (room.split paid (many all)).2.each all y ((List.mem_cons.mp m).resolve_left ne)
    · obtain ⟨first,rest⟩ := room.split (all a) (paid.member all h)
      rcases List.mem_cons.mp m with rfl | q
      · exact first
      · exact ih rest h y q ne

private theorem signatureGrowth {ps t} : Grows k (signature ps t) := by
  have h : ∀ d x, Grows k (visit d x) := fun _ _ => node
  unfold signature typeSites
  count_keys

theorem reservedBody {f : FnItem} {pre loc}
    (site : Calls.CallSite e sp recv args)
    (body : f.body = .mk (pre ++ .let_ p ann e s :: xs) tail loc) :
    AtLeast (resolution sp) (bodySites f) 1 := by
  rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
  exact AtLeast.seq ((head (p := p) (ann := ann) (s := s) site).member
    (fun _ => stmt) (by simp)) node

private theorem reservedItem {x : Item} {f : FnItem}
    (mem : f ∈ functions x) (paid : AtLeast k (functionSites f) 1) :
    AtLeast k (itemSites x) 1 := by
  have g : ∀ d x, Grows k (visit d x) := fun _ _ => node
  cases x <;> simp only [functions] at mem <;> try contradiction
  case fn => cases List.mem_singleton.mp mem; exact paid
  case struct =>
    simp only [itemSites,typeSites]
    exact AtLeast.seq (show Grows _ _ from by count_keys) (paid.member (fun _ => fn) mem)
  case impl =>
    simp only [itemSites]
    exact AtLeast.seq (many fun _ => node) (AtLeast.seq (many fun _ => node)
      (paid.member (fun _ => fn) mem))

/-- A method with a reserved body cannot be declared by a second
source item in the same unit, even under a different owner. -/
theorem uniqueOwner {st : Check.St} {u : Nat} {f : FnItem} {x y : Item}
    (inj : BodyLimits.SpanInjective st) (lt : u < st.units.size)
    (paid : AtLeast k (bodySites f) 1)
    (a : x ∈ st.units[u]!.file.items) (b : y ∈ st.units[u]!.file.items)
    (left : f ∈ functions x) (right : f ∈ functions y) : x = y := by
  apply Classical.byContradiction
  intro ne
  have cost : AtLeast k (functionSites f) 1 := AtLeast.seq signatureGrowth paid
  obtain ⟨xs,ys,run,bound⟩ := (fileRoom inj lt).others (fun _ => item)
    b (reservedItem right cost) x a ne
  have := reservedItem left cost xs ys run
  omega

/-- All declaration inputs are disjoint, including the signature of
the function that contains the call. Only its body may use this key. -/
def Outside (k : Key) (f : FnItem) : Item → Prop
  | .fn g => AtMost k (signature g.params g.ret) 0 ∧
      (g = f ∨ AtMost k (bodySites g) 0)
  | .struct x =>
      AtMost k (forIn x.fields () fun a _ => do typeSites a.ty; pure (.yield ())) 0 ∧
        ∀ g ∈ x.derived, AtMost k (signature g.params g.ret) 0 ∧
          (g = f ∨ AtMost k (bodySites g) 0)
  | .impl x =>
      AtMost k (x.traitArgs.forM typeSites) 0 ∧ AtMost k (x.tyArgs.forM typeSites) 0 ∧
        ∀ g ∈ x.items, AtMost k (signature g.params g.ret) 0 ∧
          (g = f ∨ AtMost k (bodySites g) 0)
  | x => AtMost k (itemSites x) 0

open Classical in
private theorem outsideFns {f : FnItem} {fs : List FnItem}
    (paid : AtLeast k (bodySites f) 1)
    (room : AtMost k (fs.forM functionSites) (if f ∈ fs then 1 else 0)) :
    ∀ g ∈ fs, AtMost k (signature g.params g.ret) 0 ∧ (g = f ∨ AtMost k (bodySites g) 0) := by
  intro g mem
  by_cases eq : g = f
  · subst g
    rw [ite_eq_left mem] at room
    exact ⟨((room.each (fun _ => fn) _ mem).split signatureGrowth paid).1,.inl rfl⟩
  have other : AtMost k (functionSites g) 0 := by
    split at room
    · exact room.others (fun _ => fn) (by assumption) (AtLeast.seq signatureGrowth paid) g mem eq
    · exact room.each (fun _ => fn) g mem
  obtain ⟨s,b⟩ := other.split signatureGrowth node
  exact ⟨s,.inr b⟩

open Classical in
theorem outside {st : Check.St} {u : Nat} {f : FnItem}
    (inj : BodyLimits.SpanInjective st) (lt : u < st.units.size)
    (mem : f ∈ sourceFns st u) (paid : AtLeast k (bodySites f) 1) :
    ∀ i ∈ st.units[u]!.file.items, Outside k f i := by
  have all := fileRoom (k := k) inj lt
  obtain ⟨chosen,here,member⟩ := List.mem_flatMap.mp mem
  have cost : AtLeast k (functionSites f) 1 := AtLeast.seq signatureGrowth paid
  intro i m
  have bound : AtMost k (itemSites i) (if f ∈ functions i then 1 else 0) := by
    split
    · exact all.each (fun _ => item) _ m
    · exact all.others (fun _ => item) here (reservedItem member cost) i m
        (by rintro rfl; contradiction)
  have sub : AtLeast k ((functions i).forM functionSites) (if f ∈ functions i then 1 else 0) := by
    split
    · exact cost.member (fun _ => fn) (by assumption)
    · exact many fun _ => fn
  have g : ∀ d x, Grows k (visit d x) := fun _ _ => node
  cases i <;> simp only [functions] at bound sub <;> try exact bound
  case fn x =>
    apply outsideFns (fs := [x]) paid _ x (.head _)
    change AtMost k (functionSites x >>= fun _ => pure ()) _
    rw [bind_pure]
    exact bound
  case struct x =>
    simp only [itemSites] at bound
    obtain ⟨fields,fs⟩ := bound.split (by unfold typeSites; count_keys) sub
    exact ⟨by simpa using fields,outsideFns paid fs⟩
  case impl x =>
    simp only [itemSites] at bound
    obtain ⟨traits,rest⟩ := bound.split (many fun _ => node) (AtLeast.seq (many fun _ => node) sub)
    obtain ⟨args,fs⟩ := rest.split (many fun _ => node) sub
    exact ⟨by simpa using traits,by simpa using args,outsideFns paid fs⟩

/-- The source declaration in the caller's unit, with its exact
prefix, continuation and disjoint subwalks. -/
def InSource (st : Check.St) (unit : Nat) (p : Pattern) (ann : Option TypeExpr) (e : Expr)
    (s : Span) (xs : List Stmt) (tail : Expr) (sp : Span) (recv : Option Expr)
    (args : List Arg) : Prop :=
  ∃ f ∈ sourceFns st unit, ∃ pre loc,
    f.body = .mk (pre ++ .let_ p ann e s :: xs) tail loc ∧
    (∀ i ∈ st.units[unit]!.file.items, Outside (resolution sp) f i) ∧
    Separate sp (checkDepth-1) pre ann recv args xs tail

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
