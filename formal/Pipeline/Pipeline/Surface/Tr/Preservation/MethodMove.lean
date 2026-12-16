import Pipeline.Surface.Tr.Preservation.ScalarInvariance

/-! # Experimental #249, moving the four scalar methods

The declarations occur in the selected source. Rebuild these bindings
while reusing the successful statement and expression walks.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface
open BlockAt (Surround MethodSites PredicateSites Outer)
namespace BlockAt

-- Syntax.Placed hides its ordered walk. These helpers expose the
-- definitional shape of its checks. Each use of reposition below
-- instantiates the walk by reduction and proves its equations by rfl'.
private abbrev Walk := Nat → List (Option Span) → Option Nat

private def within (walk : Walk) (s : Span) (xs : List (Option Span)) : Option Span := do
  guard (s.lo < s.hi)
  let n ← walk s.lo xs
  guard (n ≤ s.hi)
  return s

private def nameAt (x : Ident) : Option Span := do
  guard (identifier x.text && x.span.hi == x.span.lo + x.text.utf8ByteSize)
  return x.span

private def resultAt (walk : Walk) (x : Ident) : Option Span :=
  within walk x.span [do
    guard (![x].isEmpty)
    within walk x.span [nameAt x]]

private def bodyAt (walk : Walk) (b : Span) (children : List (Option Span)) (tail : Option Span) : Option Span := do
  let t ← tail
  guard (t.hi < b.hi)
  within walk b (children ++ [some t])

private def parts (x t : Ident) (r : Option SelfParam) (walk : Walk)
    (b : Span) (children : List (Option Span)) (tail : Option Span) :=
  -- Keep the empty parameter list in the same position as in Syntax.Placed.
  [nameAt x] ++ r.toList.map (some ·.span) ++ [] ++
    [resultAt walk t, bodyAt walk b children tail]

private structure Laws (w : Walk) : Prop where
  stop : ∀ n, w n [] = some n
  fail : ∀ n xs, w n (none :: xs) = none
  next : ∀ n p xs, w n (some p :: xs) =
    (do guard (n ≤ p.lo && p.lo < p.hi); w p.hi xs)

private theorem within_eq {w s xs t} (h : within w s xs = some t) : t = s := by
  simp only [within, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,eq⟩ := h
  exact eq.symm

private theorem name_eq (x : String) (n : Nat) (ok : identifier x) :
    nameAt (Witness.ident x n) = some ⟨n,n+x.utf8ByteSize⟩ := by
  simp [nameAt,Witness.ident,ok,guard]

private theorem result_eq {w} (laws : Laws w) (t : String) (n : Nat)
    (ok : identifier t) (pos : 0 < t.utf8ByteSize) :
    resultAt w (Witness.ident t n) = some ⟨n,n+t.utf8ByteSize⟩ := by
  simp [resultAt,within,laws.next,laws.stop,guard,pos,Witness.ident,nameAt,ok]

private theorem body_eq {w b xs t r} (h : bodyAt w b xs t = some r) :
    r = b ∧ b.lo < b.hi := by
  simp only [bodyAt,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,ok⟩ := h
  refine ⟨within_eq ok,?_⟩
  simp only [within,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,lt,_⟩ := ok
  simpa [guard,failure] using lt

/-- The receiver, when present, occupies four bytes. -/
def TokenOrder (s : Span) (name width : Nat) (self : Option Nat) (result size : Nat) (b : Span) : Prop :=
  s.lo ≤ name ∧
  (match self with
   | none => name + width ≤ result
   | some n => name + width ≤ n ∧ n + 4 ≤ result) ∧
  result + size ≤ b.lo ∧ b.hi ≤ s.hi

private def receiver (r : Option Nat) : Option SelfParam := r.bind Witness.receiver

private theorem signature_iff {w} (laws : Laws w) (s : Span) (x t : String)
    (n : Nat) (r : Option Nat) (k : Nat) (b : Span) (xs : List (Option Span)) (e : Option Span)
    (nx : identifier x) (nt : identifier t) (lx : 0 < x.utf8ByteSize) (lt : 0 < t.utf8ByteSize) :
    within w s (parts (Witness.ident x n) (Witness.ident t k) (receiver r) w b xs e) = some s ↔
    TokenOrder s n x.utf8ByteSize r k t.utf8ByteSize b ∧ bodyAt w b xs e = some b := by
  cases hb : bodyAt w b xs e with
  | none =>
    cases r <;> simp [parts,within,name_eq x n nx,result_eq laws t k nt lt,receiver,Witness.receiver,
      hb,laws.next,laws.fail,guard,failure]
  | some z =>
    obtain ⟨rfl,len⟩ := body_eq hb
    cases r <;> simp [parts,within,name_eq x n nx,result_eq laws t k nt lt,receiver,Witness.receiver,
      hb,laws.next,laws.stop,guard,failure,Option.bind_eq_some_iff,TokenOrder,lx,lt,len,and_assoc] <;>
      omega

private theorem Laws.last {w : Walk} (h : Laws w) {lo hi xs t}
    (run : w lo (xs ++ [some t]) = some hi) : hi = t.hi ∧ lo < t.hi := by
  induction xs generalizing lo with
  | nil =>
    simp [h.next,h.stop,guard,Option.bind_eq_some_iff,failure] at run
    omega
  | cons x xs ih =>
    cases x with
    | none => simp [h.fail] at run
    | some p =>
      simp [h.next,guard,Option.bind_eq_some_iff,failure] at run
      obtain ⟨_,rest⟩ := run
      have := ih rest
      omega

-- The first child may touch the opening boundary. The closing
-- boundary is strict. The walk after the first child is unchanged.
private theorem body_move {w : Walk} (laws : Laws w) {b : Span} {xs e}
    (old : bodyAt w b xs e = some b) (b' first last : Span)
    (finish : ∀ t, e = some t → t = last)
    (start : ∃ x ys, xs ++ [some last] = x :: ys ∧ ∀ t, x = some t → t = first) :
    bodyAt w b' xs e = some b' ↔ b'.lo ≤ first.lo ∧ last.hi < b'.hi := by
  simp only [bodyAt,within,Option.bind_eq_bind,Option.bind_eq_some_iff] at old
  obtain ⟨t,hit,_,_,_,_,n,run,_⟩ := old
  obtain rfl := finish t hit
  obtain ⟨rfl,_⟩ := laws.last run
  obtain ⟨x,ys,eq,head⟩ := start
  rw [eq] at run
  cases x with
  | none => simp [laws.fail] at run
  | some p =>
    obtain rfl := head p rfl
    simp [laws.next,guard,Option.bind_eq_some_iff,failure] at run
    obtain ⟨⟨_,lt⟩,rest⟩ := run
    have bound : p.lo < t.hi := (laws.last (hi := t.hi) (lo := p.lo) (xs := xs) (t := t)
      (by rw [eq,laws.next]; simp [guard,lt,rest])).2
    simp [bodyAt,hit,within,eq,laws.next,guard,lt,rest,Option.bind_eq_some_iff,failure,and_assoc]
    omega

private theorem reposition {w : Walk} (laws : Laws w) {s s' b b' n n' r r' k k' xs e}
    {x t : String} (nx : identifier x) (nt : identifier t)
    (lx : 0 < x.utf8ByteSize) (lt : 0 < t.utf8ByteSize)
    (old : within w s (parts (Witness.ident x n) (Witness.ident t k) (receiver r) w b xs e) = some s)
    (first last : Span)
    (finish : ∀ z, e = some z → z = last)
    (start : ∃ a ys, xs ++ [some last] = a :: ys ∧ ∀ z, a = some z → z = first) :
    within w s' (parts (Witness.ident x n') (Witness.ident t k') (receiver r') w b' xs e) = some s' ↔
      TokenOrder s' n' x.utf8ByteSize r' k' t.utf8ByteSize b' ∧ b'.lo ≤ first.lo ∧ last.hi < b'.hi := by
  rw [signature_iff laws _ _ _ _ _ _ _ _ _ nx nt lx lt] at old ⊢
  rw [body_move laws old.2 b' first last finish start]

private theorem init_move (p u : Surround)
    (old : Syntax.Placed p.start.2)
    (same : u.reset = p.reset) :
    Syntax.Placed u.start.2 ↔ TokenOrder u.init u.name 5 none u.result 1 u.block ∧
      u.block.lo ≤ p.record.lo ∧ p.record.hi < u.block.hi := by
  unfold Surround.start at *
  rw [same]
  unfold Syntax.Placed at *
  with_unfolding_all change (within _ p.init
    (parts (Witness.ident "start" p.name) (Witness.ident "S" p.result) (receiver none) _ p.block [] _) =
    some p.init) at old
  with_unfolding_all change (within _ u.init
    (parts (Witness.ident "start" u.name) (Witness.ident "S" u.result) (receiver none) _ u.block [] _) =
    some u.init) ↔ _
  refine reposition ?_ (by decide) (by decide) (by decide) (by decide) old p.record p.record ?_ ?_
  · exact ⟨by intro; rfl',by intros; rfl',by intros; rfl'⟩
  · intro z hz
    with_unfolding_all change within _ p.record _ = some z at hz
    exact within_eq hz
  · exact ⟨_,_,rfl,fun _ h => (Option.some.inj h).symm⟩

private theorem allowed_move (p u : Surround) (old : Syntax.Placed p.allowed.2)
    (same : u.truth = p.truth) :
    Syntax.Placed u.allowed.2 ↔
      TokenOrder u.constraint.extent u.constraint.name 7 (some u.constraint.receiver)
        u.constraint.result 4 u.constraint.block ∧
      u.constraint.block.lo ≤ p.truth.lo ∧ p.truth.hi < u.constraint.block.hi := by
  unfold Surround.allowed at *
  rw [same]
  unfold Syntax.Placed at *
  with_unfolding_all change (within _ p.constraint.extent
    (parts (Witness.ident "allowed" p.constraint.name) (Witness.ident "Bool" p.constraint.result)
      (receiver (some p.constraint.receiver)) _ p.constraint.block [] (some p.truth)) =
    some p.constraint.extent) at old
  with_unfolding_all change (within _ u.constraint.extent
    (parts (Witness.ident "allowed" u.constraint.name) (Witness.ident "Bool" u.constraint.result)
      (receiver (some u.constraint.receiver)) _ u.constraint.block [] (some p.truth)) =
    some u.constraint.extent) ↔ _
  refine reposition ?_ (by decide) (by decide) (by decide) (by decide) old p.truth p.truth ?_ ?_
  · exact ⟨by intro; rfl',by intros; rfl',by intros; rfl'⟩
  · exact fun _ h => (Option.some.inj h).symm
  · exact ⟨_,_,rfl,fun _ h => (Option.some.inj h).symm⟩

private theorem safe_move (p u : Surround) (old : Syntax.Placed p.safe.2)
    (same : u.test = p.test) :
    Syntax.Placed u.safe.2 ↔
      TokenOrder u.invariant.extent u.invariant.name 4 (some u.invariant.receiver)
        u.invariant.result 4 u.invariant.block ∧
      u.invariant.block.lo ≤ p.comparison.lo ∧ p.comparison.hi < u.invariant.block.hi := by
  unfold Surround.safe at *
  rw [same]
  unfold Syntax.Placed at *
  with_unfolding_all change (within _ p.invariant.extent
    (parts (Witness.ident "safe" p.invariant.name) (Witness.ident "Bool" p.invariant.result)
      (receiver (some p.invariant.receiver)) _ p.invariant.block [] _) =
    some p.invariant.extent) at old
  with_unfolding_all change (within _ u.invariant.extent
    (parts (Witness.ident "safe" u.invariant.name) (Witness.ident "Bool" u.invariant.result)
      (receiver (some u.invariant.receiver)) _ u.invariant.block [] _) =
    some u.invariant.extent) ↔ _
  refine reposition ?_ (by decide) (by decide) (by decide) (by decide) old p.comparison p.comparison ?_ ?_
  · exact ⟨by intro; rfl',by intros; rfl',by intros; rfl'⟩
  · intro z hz
    with_unfolding_all change within _ p.comparison _ = some z at hz
    exact within_eq hz
  · exact ⟨_,_,rfl,fun _ h => (Option.some.inj h).symm⟩

private theorem step_move (a : ScalarDemo.Sites) (q : Int) (m m' : MethodSites) (b b' : Span)
    (old : Syntax.Placed (m.header b (a.body q) a.result).2) :
    Syntax.Placed (m'.header b' (a.body q) a.result).2 ↔
      TokenOrder m'.extent m'.name 4 (some m'.receiver) m'.result 1 b' ∧
      b'.lo ≤ a.first.lo ∧ a.record.hi < b'.hi := by
  unfold Syntax.Placed at *
  with_unfolding_all change (within _ m.extent
    (parts (Witness.ident "step" m.name) (Witness.ident "S" m.result)
      (receiver (some m.receiver)) _ b _ _) = some m.extent) at old
  with_unfolding_all change (within _ m'.extent
    (parts (Witness.ident "step" m'.name) (Witness.ident "S" m'.result)
      (receiver (some m'.receiver)) _ b' _ _) = some m'.extent) ↔ _
  refine reposition ?_ (by decide) (by decide) (by decide) (by decide) old a.first a.record ?_ ?_
  · exact ⟨by intro; rfl',by intros; rfl',by intros; rfl'⟩
  · intro z hz
    with_unfolding_all change within _ a.record _ = some z at hz
    exact within_eq hz
  · with_unfolding_all change ∃ x ys, _ :: _ :: [some a.record] = x :: ys ∧ _
    refine ⟨_,_,rfl,?_⟩
    intro z hz
    with_unfolding_all change within _ a.first _ = some z at hz
    exact within_eq hz

/-- All four signatures, declaration extents and block boundaries.
The statements and expressions remain at their original locations. -/
structure Declarations where
  init : Span
  name : Nat
  result : Nat
  block : Span
  step : MethodSites
  body : Span
  allow : PredicateSites
  safe : PredicateSites

def Declarations.apply (r : Declarations) (p : Surround) (t : Span) : Surround :=
  {p with
    extent := t, init := r.init, name := r.name, result := r.result,
    block := r.block, constraint := r.allow, invariant := r.safe}

end BlockAt

namespace ScalarDemo.Sites
open BlockAt (Declarations)

variable {d : Outer} {o : Nat} {p : Surround} {m : MethodSites} {b : Span}
  {a : Sites} {q : Int} {src : Source}

/-- All internal tests are inequalities on the new signature and block
positions, the original body endpoints, and the implementation. -/
def FitsMethods (a : Sites) (p : Surround) (r : Declarations) (o : Nat) (t : Span) : Prop :=
  (BlockAt.TokenOrder r.init r.name 5 none r.result 1 r.block ∧
    r.block.lo ≤ p.record.lo ∧ p.record.hi < r.block.hi) ∧
  (BlockAt.TokenOrder r.step.extent r.step.name 4 (some r.step.receiver) r.step.result 1 r.body ∧
    r.body.lo ≤ a.first.lo ∧ a.record.hi < r.body.hi) ∧
  (BlockAt.TokenOrder r.allow.extent r.allow.name 7 (some r.allow.receiver) r.allow.result 4 r.allow.block ∧
    r.allow.block.lo ≤ p.truth.lo ∧ p.truth.hi < r.allow.block.hi) ∧
  (BlockAt.TokenOrder r.safe.extent r.safe.name 4 (some r.safe.receiver) r.safe.result 4 r.safe.block ∧
    r.safe.block.lo ≤ p.comparison.lo ∧ p.comparison.hi < r.safe.block.hi) ∧
  o < r.init.lo ∧ r.safe.extent.hi ≤ t.hi ∧ r.init.hi ≤ r.step.extent.lo ∧
  r.step.extent.hi ≤ r.allow.extent.lo ∧ r.allow.extent.hi ≤ r.safe.extent.lo

def Envelope (d : Outer) (o : Nat) (t : Span) : Prop :=
  d.placed ∧ d.structSpan.hi ≤ t.lo ∧ t.lo ≤ o ∧ t.hi ≤ d.specSpan.lo

theorem method_placement (wf : wellFormed (a.atFile d o p m b q))
    (r : Declarations) (d' : Outer) (o' : Nat) (t : Span) :
    wellFormed (a.atFile d' o' (r.apply p t) r.step r.body q) ↔
      Envelope d' o' t ∧ a.FitsMethods p r o' t := by
  obtain ⟨start,step,allow,safe,_⟩ := MethodSites.file_checks.mp wf
  unfold atFile
  rw [MethodSites.file_checks, BlockAt.init_move p (r.apply p t) start rfl,
    BlockAt.step_move a q m _ b _ step, BlockAt.allowed_move p (r.apply p t) allow rfl,
    BlockAt.safe_move p (r.apply p t) safe rfl]
  constructor
  · rintro ⟨i,s,c,v,⟨items,l,x,y,z,h⟩,order⟩
    exact ⟨⟨items,l,x,h⟩,i,s,c,v,y,z,order⟩
  · rintro ⟨⟨items,l,x,h⟩,i,s,c,v,y,z,order⟩
    exact ⟨i,s,c,v,⟨items,l,x,y,z,h⟩,order⟩

/-- Replace just the selected declarations. The four paths, schema
and resource counts belong to the original independent selection. -/
def rebind (a : Sites) (p : Surround) (m : MethodSites) (b : Span) (q : Int) (s : Source) : Source :=
  {s with
    init := {s.init with decl := p.start.2}
    next := {s.next with decl := (m.header b (a.body q) a.result).2}
    constraint := {s.constraint with decl := p.allowed.2}
    invariant := {s.invariant with decl := p.safe.2}}

theorem read_methods (a a' : Sites) (q : Int) (d d' : Outer) (o o' : Nat)
    (p p' : Surround) (m m' : MethodSites) (b b' : Span) :
    read (a'.atFile d' o' p' m' b' q) d'.selection.key =
      (read (a.atFile d o p m b q) d.selection.key).map (a'.rebind p' m' b' q) := by
  unfold atFile
  rw [d.read_eq,d'.read_eq]
  unfold Witness.withMethods read
  have items (a : Sites) (m : MethodSites) (o : Nat) (p : Surround) (b : Span) : (m.ownedDecl o p b (a.body q) a.result).items =
      [p.start.2,(m.header b (a.body q) a.result).2,p.allowed.2,p.safe.2] := rfl
  simp only [items,List.filterMap_cons,List.filterMap_nil,List.flatMap_cons,List.flatMap_nil,
    List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.map_bind,Function.comp_def,Option.bind_some,pure,Option.map_some]
  rfl

theorem valid_rebind (v : Valid (a.atFile d o p m b q) d.selection.key src)
    (a' : Sites) (d' : Outer) (o' : Nat) (p' : Surround) (m' : MethodSites) (b' : Span) :
    Valid (a'.atFile d' o' p' m' b' q) d'.selection.key (a'.rebind p' m' b' q src) ↔
      wellFormed (a'.atFile d' o' p' m' b' q) := by
  unfold Valid
  rw [read_methods a a' q d d' o o' p p' m m' b b',v.1,Option.map_some,and_iff_right rfl]
  exact and_iff_left v.2.2

/-- The local resolution, type recordings and retained translation
belong to the same final state, even after changing the step region. -/
theorem PreservedFile.recording {u : TFull} (h : PreservedFile a d o p m b q src u) :
    ∃ last id, Front.run (a.atFile d o p m b q) d.selection.key = .ok last ∧
      last.stateTy = some (.def_ id) ∧ MethodSites.RecordedIn m.extent id last a.writes ∧
      (Capture.stepCx last).resAtRec 0 a.readSpan = some (.local_ "x") ∧
      trFull last = .ok u ∧ Retains src last u := by
  obtain ⟨_,_,_,_,_,front,x⟩ := accepted_file h.valid
  obtain ⟨last,id,run,state,_,reads,full,_,_,kept,_⟩ := h.translated
  obtain rfl := Except.ok.inj (front.symm.trans run)
  exact ⟨_,id,run,state,reads,x,full,kept⟩

/-- For arbitrary changes to expression sites the target still needs
its syntax walk, but no second source, size or typing premise. -/
theorem relocate_rebind (v : Valid (a.atFile d o p m b q) d.selection.key src)
    {a' : Sites} {d' : Outer} {o' : Nat} {p' : Surround} {m' : MethodSites} {b' : Span}
    (wf : wellFormed (a'.atFile d' o' p' m' b' q)) :
    let other := a'.rebind p' m' b' q src
    ∃ u w, PreservedFile a d o p m b q src u ∧
      PreservedFile a' d' o' p' m' b' q other w ∧ u.model.M = w.model.M ∧
      ∀ n, successors src (row "n" n) = successors other (row "n" n) :=
  relocate_file v ((valid_rebind v a' d' o' p' m' b').mpr wf)

theorem valid_methods (v : Valid (a.atFile d o p m b q) d.selection.key src)
    (r : Declarations) (d' : Outer) (o' : Nat) (t : Span) :
    Valid (a.atFile d' o' (r.apply p t) r.step r.body q) d'.selection.key
      (a.rebind (r.apply p t) r.step r.body q src) ↔
      Envelope d' o' t ∧ a.FitsMethods p r o' t :=
  (valid_rebind v _ _ _ _ _ _).trans (method_placement v.2.1 r d' o' t)

/-- One valid input determines the source bindings and scalar model
after relocation. The accepted translations have their own tables. -/
def Replayed (a : Sites) (d : Outer) (o : Nat) (p : Surround) (m : MethodSites) (b : Span)
    (q : Int) (src : Source) (r : Declarations) (d' : Outer) (o' : Nat) (t : Span) : Prop :=
  let p' := r.apply p t
  let other := a.rebind p' r.step r.body q src
  ∃ u v, PreservedFile a d o p m b q src u ∧
    PreservedFile a d' o' p' r.step r.body q other v ∧ u.model.M = v.model.M ∧
    ∀ n, successors src (row "n" n) = successors other (row "n" n)

theorem move_methods_iff (v : Valid (a.atFile d o p m b q) d.selection.key src)
    (r : Declarations) (d' : Outer) (o' : Nat) (t : Span) :
    a.Replayed d o p m b q src r d' o' t ↔ Envelope d' o' t ∧ a.FitsMethods p r o' t := by
  constructor
  · rintro ⟨_,_,_,target,_⟩
    exact (valid_methods v r d' o' t).mp target.valid
  · intro fit
    exact relocate_rebind v ((method_placement v.2.1 r d' o' t).mpr fit)

/-- When only methods move, no exterior check remains. -/
theorem internal_iff (v : Valid (a.atFile d o p m b q) d.selection.key src) (r : Declarations) :
    a.Replayed d o p m b q src r d o p.extent ↔ a.FitsMethods p r o p.extent := by
  obtain ⟨_,_,_,_,⟨items,l,x,_,_,h⟩,_⟩ := MethodSites.file_checks.mp v.2.1
  exact (move_methods_iff v r d o p.extent).trans (and_iff_right ⟨items,l,x,h⟩)

/-- The three boundaries can move independently. The upper limits
put each left sibling exactly against the next declaration. -/
def joined (i j k : Nat) : Declarations :=
  ⟨⟨43,i⟩,66,71,⟨72,83⟩,⟨⟨109,j⟩,109,113,117⟩,⟨118,179⟩,
    ⟨⟨250,k⟩,250,257,261,⟨265,270⟩⟩,⟨⟨288,314⟩,288,292,296,⟨300,311⟩⟩⟩

theorem joint_windows (v : Valid (original.input q) "demo" src) (i j k : Nat) :
    original.Replayed .standard 42 .standard .standard ⟨112,233⟩ q src (joined i j k)
      .standard 42 ⟨37,314⟩ ↔
      83 ≤ i ∧ i ≤ 109 ∧ 179 ≤ j ∧ j ≤ 250 ∧ 270 ≤ k ∧ k ≤ 288 := by
  have old : Valid (original.atFile .standard 42 .standard .standard ⟨112,233⟩ q) "demo" src := v
  refine (internal_iff old (joined i j k)).trans ?_
  simp [FitsMethods,BlockAt.TokenOrder,joined,original,Surround.standard]
  omega

/-- All three contacts work together. A one-byte overlap at any
one boundary fails independently of the value of the literal. -/
theorem joint_neighbors (v : Valid (original.input q) "demo" src) :
    let ok := fun i j k => original.Replayed .standard 42 .standard .standard ⟨112,233⟩ q src
      (joined i j k) .standard 42 ⟨37,314⟩
    ok 109 250 288 ∧ ¬ok 110 250 288 ∧ ¬ok 109 251 288 ∧ ¬ok 109 250 289 := by
  dsimp only
  simp only [joint_windows v]
  decide

/-- A second set of touching methods, with a different step body
layout, implementation and request sites. -/
def compact : Declarations :=
  ⟨⟨15,83⟩,15,20,⟨21,83⟩,⟨⟨83,233⟩,83,87,91⟩,⟨92,233⟩,
    ⟨⟨233,270⟩,233,240,244,⟨248,270⟩⟩,⟨⟨270,311⟩,270,274,278,⟨282,311⟩⟩⟩

theorem compact_move (v : Valid (moved.input q) "demo" src) :
    moved.Replayed .standard 42 .standard .standard ⟨112,233⟩ q src compact extended 14 ⟨14,311⟩ ∧
    (moved.rebind (compact.apply .standard ⟨14,311⟩) compact.step compact.body q src).next.decl.span ≠
      src.next.decl.span := by
  have old : Valid (moved.atFile .standard 42 .standard .standard ⟨112,233⟩ q) "demo" src := v
  refine ⟨(move_methods_iff old compact extended 14 ⟨14,311⟩).mpr ?_,?_⟩
  · unfold Envelope FitsMethods BlockAt.TokenOrder
    decide +kernel
  · have next := (MethodSites.selection_file old).2.2.2.2.2
    rw [next]
    change (⟨83,233⟩ : Span) ≠ ⟨89,233⟩
    exact fun h => by cases h

end ScalarDemo.Sites
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
