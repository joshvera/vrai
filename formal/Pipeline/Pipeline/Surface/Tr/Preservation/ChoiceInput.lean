import Pipeline.Surface.Tr.Preservation.Levels

/-!
# Experimental #249, source syntax for heterogeneous action alternatives

The outer let introduces x once. Every arm starts in that same environment.
The syntax indices describe source positions and the operand traversal.
They impose no lookup, execution or checker hypotheses.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail

def choiceOf (es : List SExpr) : SExpr := .mk (.any [] (.arms es)) ⟨142,230⟩
def modelFor (req : InputFile) (es : List SExpr) := graphAt req [lexicalLet] (choiceOf es)
def model (es : List SExpr) := modelFor .demo es
def blockAt (p : Span) (b : List SStmt × SExpr) : SExpr :=
  .mk (.block (.mk b.1 b.2 p)) p

def compute (lo pos : Nat) (e : SExpr) : SExpr :=
  blockAt ⟨lo,pos+11⟩
    ([.let_ (.mk (.path (Witness.path "x" lo)) ⟨lo,lo+1⟩) none e ⟨lo,pos⟩], readX pos)

def guardedRead (lo pos : Nat) (e : SExpr) :=
  blockAt ⟨lo,pos+11⟩ ([.require e ⟨lo,pos⟩],readX pos)

def guardedSeries (lo : Nat) (stmt : Span) (e : SExpr) (ss : List SStmt) :=
  blockAt ⟨lo,181⟩ (.require e stmt :: ss,useX)

def localResult (pos : Nat) : Writes := ⟨returned pos,xNames pos⟩

/-- The return field supplies an integer expectation. Its local may
shadow a constructor. The receiver still has dedicated syntax. -/
def LocalName (z : String) := 0 < z.utf8ByteSize ∧ z ≠ "self"

def nameResult (z : String) (pos : Nat) : Writes :=
  ⟨nameTypes z pos,[(nameSpan z pos,z)]⟩

def nestedAt (start : Nat) (ss : List SStmt) (qs : List Int) :=
  blockAt ⟨start,Levels.stop qs.length⟩ (Levels.body start ss qs)

/-- The Boolean index records whether a guard occurs. A suffix may
finish exactly at the return, whereas any statement needs space. -/
inductive Statements : Bool → List SStmt → Nat → Writes → Prop where
  | finish {lo} (room : lo ≤ 168) : Statements false [] lo ⟨returned 168,letNames⟩
  | check {g lo stmt l r sp w n ss v} (tree : Test "x" (.mk (.binary .lt l r) sp) w n)
      (loc : Syntax.Located ⟨lo,168⟩ (.mk (.binary .lt l r) sp)) (rest : Statements g ss sp.hi v) :
      Statements true (.require (.mk (.binary .lt l r) sp) stmt :: ss) lo (w.thenWrite v)
  | bind {g lo p pat stmt e w flat n ss v} (x : Ident) (src : x.text ≠ "self")
      (tree : Operand e w flat n) (bare : Unambiguous e) (loc : Syntax.Located ⟨lo,168⟩ e)
      (rest : Statements g ss e.sp.hi v) :
      Statements g (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss) lo (w.thenWrite v)

/-- Direct blocks may return at any site. Keep the original Statements
inductive and its recursor for clients using the fixed layout. -/
inductive StatementsAt (pos : Nat) : Bool → List SStmt → Nat → Writes → Prop where
  | finish {lo} (room : lo ≤ pos) : StatementsAt pos false [] lo (localResult pos)
  | check {g lo stmt l r sp w n ss v} (tree : Test "x" (.mk (.binary .lt l r) sp) w n)
      (loc : Syntax.Located ⟨lo,pos⟩ (.mk (.binary .lt l r) sp)) (rest : StatementsAt pos g ss sp.hi v) :
      StatementsAt pos true (.require (.mk (.binary .lt l r) sp) stmt :: ss) lo (w.thenWrite v)
  | bind {g lo p pat stmt e w flat n ss v} (x : Ident) (src : x.text ≠ "self")
      (tree : Operand e w flat n) (bare : Unambiguous e) (loc : Syntax.Located ⟨lo,pos⟩ e)
      (rest : StatementsAt pos g ss e.sp.hi v) :
      StatementsAt pos g (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss) lo (w.thenWrite v)

/-- The final expression supplies its own position and writes. A generated
Levels shadow has a fixed three-byte layout, even at a symbolic offset. -/
inductive Prefix (pos : Nat) (endWrites : Writes) : List SStmt → Nat → Writes → Prop where
  | finish {lo} (room : lo ≤ pos) : Prefix pos endWrites [] lo endWrites
  | check {lo stmt l r sp w n ss v} (tree : Test "x" (.mk (.binary .lt l r) sp) w n)
      (loc : Syntax.Located ⟨lo,pos⟩ (.mk (.binary .lt l r) sp)) (rest : Prefix pos endWrites ss sp.hi v) :
      Prefix pos endWrites (.require (.mk (.binary .lt l r) sp) stmt :: ss) lo (w.thenWrite v)
  | bind {lo p pat stmt e w flat n ss v} (x : Ident) (src : x.text ≠ "self")
      (tree : Operand e w flat n) (bare : Unambiguous e) (loc : Syntax.Located ⟨lo,pos⟩ e)
      (rest : Prefix pos endWrites ss e.sp.hi v) :
      Prefix pos endWrites (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss) lo (w.thenWrite v)
  | shift {lo ss v} (q : Int) (rest : Prefix pos endWrites ss (lo+3) v) :
      Prefix pos endWrites (Levels.shadow lo q :: ss) lo ((Levels.shiftWrites lo).thenWrite v)

/-- The extra case describes only syntax. The referenced name must
already occur in the prefix or its enclosing blocks, before this let. -/
def Initializer (ns : List String) (e : SExpr) :=
  Unambiguous e ∨ ∃ r : LocalRef, e = r.name ∧ r.use.text ≠ "self" ∧ r.use.text ∈ ns

/-- Index the same statement grammar by incoming and outgoing names.
The checker and the source environment do not occur in these indices. -/
inductive PrefixIn (pos : Nat) (endWrites : Writes) :
    List String → List String → List SStmt → Nat → Writes → Prop where
  | finish {ns lo} (room : lo ≤ pos) : PrefixIn pos endWrites ns ns [] lo endWrites
  | check {ns ns' lo stmt l r sp w n ss v} (tree : Test "x" (.mk (.binary .lt l r) sp) w n)
      (loc : Syntax.Located ⟨lo,pos⟩ (.mk (.binary .lt l r) sp))
      (rest : PrefixIn pos endWrites ns ns' ss sp.hi v) :
      PrefixIn pos endWrites ns ns' (.require (.mk (.binary .lt l r) sp) stmt :: ss) lo (w.thenWrite v)
  | bind {ns ns' lo p pat stmt e w flat n ss v} (x : Ident) (src : x.text ≠ "self")
      (tree : Operand e w flat n) (bare : Initializer ns e) (loc : Syntax.Located ⟨lo,pos⟩ e)
      (rest : PrefixIn pos endWrites (x.text :: ns) ns' ss e.sp.hi v) :
      PrefixIn pos endWrites ns ns' (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss) lo (w.thenWrite v)
  | shift {ns ns' lo ss v} (q : Int) (rest : PrefixIn pos endWrites ("x" :: ns) ns' ss (lo+3) v) :
      PrefixIn pos endWrites ns ns' (Levels.shadow lo q :: ss) lo ((Levels.shiftWrites lo).thenWrite v)

theorem Prefix.inScope {pos u ss lo w} (a : Prefix pos u ss lo w) (ns : List String) :
    ∃ ns', PrefixIn pos u ns ns' ss lo w := by
  induction a generalizing ns with
  | finish room => exact ⟨_,.finish room⟩
  | check tree loc _ ih =>
    obtain ⟨_,rest⟩ := ih ns
    exact ⟨_,.check tree loc rest⟩
  | bind x src tree bare loc _ ih =>
    obtain ⟨_,rest⟩ := ih (x.text :: ns)
    exact ⟨_,.bind x src tree (.inl bare) loc rest⟩
  | shift q _ ih =>
    obtain ⟨_,rest⟩ := ih ("x" :: ns)
    exact ⟨_,.shift q rest⟩

theorem PrefixIn.room {ns ns' pos u ss lo w} (a : PrefixIn pos u ns ns' ss lo w) : lo ≤ pos := by
  induction a with
  | finish room => exact room
  | check _ loc _ _ | bind _ _ _ _ loc _ _ =>
    obtain ⟨l,h,r⟩ := Mixed.within loc
    exact Nat.le_trans l (Nat.le_trans (Nat.le_of_lt h) r)
  | shift _ _ _ => omega

theorem Prefix.room {pos u ss lo w} (a : Prefix pos u ss lo w) : lo ≤ pos := by
  obtain ⟨_,shape⟩ := a.inScope []
  exact shape.room

theorem StatementsAt.toPrefix {pos g ss lo w} (a : StatementsAt pos g ss lo w) :
    Prefix pos (localResult pos) ss lo w := by
  induction a with
  | finish room => exact .finish room
  | check tree loc _ ih => exact .check tree loc ih
  | bind x src tree bare loc _ ih => exact .bind x src tree bare loc ih

theorem StatementsAt.room {pos g ss lo w} (shape : StatementsAt pos g ss lo w) : lo ≤ pos := by
  cases shape with
  | finish room => exact room
  | check _ loc _ | bind _ _ _ _ loc _ =>
    obtain ⟨l,h,r⟩ := Mixed.within loc
    exact Nat.le_trans l (Nat.le_trans (Nat.le_of_lt h) r)

theorem Statements.atReturn {g ss lo w} (a : Statements g ss lo w) :
    StatementsAt 168 g ss lo w := by
  induction a with
  | finish room => exact .finish room
  | check tree loc _ ih => exact .check tree loc ih
  | bind x src tree bare loc _ ih => exact .bind x src tree bare loc ih

/-- Preserve the existing let-only suffix syntax without assuming room
at an arbitrary empty Series. The preceding expression supplies it. -/
theorem Statements.of_series {ss lo w} (a : Series ss lo w) (room : lo ≤ 168) :
    Statements false ss lo w := by
  induction ss generalizing lo w with
  | nil =>
    simp only [Series] at a
    exact a.symm ▸ .finish room
  | cons _ _ ih =>
    obtain ⟨x,p,pat,stmt,e,u,flat,n,v,rfl,src,tree,bare,loc,rest,rfl⟩ := a
    exact .bind x src tree bare loc (ih rest (Mixed.within loc).2.2)

def Guarded (ss : List SStmt) (lo : Nat) (w : Writes) := Statements true ss lo w

theorem Guarded.test {lo stmt l r sp w n ss v} (tree : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨lo,168⟩ (.mk (.binary .lt l r) sp)) (rest : Series ss sp.hi v) :
    Guarded (.require (.mk (.binary .lt l r) sp) stmt :: ss) lo (w.thenWrite v) :=
  .check tree loc (Statements.of_series rest (Mixed.within loc).2.2)

theorem Guarded.bind {lo p pat stmt e w flat n ss v} (x : Ident) (src : x.text ≠ "self")
    (tree : Operand e w flat n) (bare : Unambiguous e) (loc : Syntax.Located ⟨lo,168⟩ e)
    (rest : Guarded ss e.sp.hi v) :
    Guarded (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss) lo (w.thenWrite v) :=
  Statements.bind x src tree bare loc rest

theorem Guarded.room {ss lo w} (a : Guarded ss lo w) : lo < 168 := by
  cases a with
  | check _ loc _ | bind _ _ _ _ loc _ =>
    have part := Mixed.within loc
    unfold Syntax.Inside at part
    dsimp at part
    omega

def anyAt (p : Span) (es : List SExpr) : SExpr := .mk (.any [] (.arms es)) p

/-- Direct choices can mix local reads, constants and lexical blocks.
The statement index covers both binding-only and guarded bottoms. -/
inductive Leaf : SExpr → Writes → Prop where
  | localRead (z : String) (pos : Nat) (ok : LocalName z) :
      Leaf (readName z pos) (nameResult z pos)
  | read (pos : Nat) : Leaf (readX pos) (localResult pos)
  | literal (pos : Nat) (n : Int) : Leaf (result pos n) ⟨returned pos,[]⟩
  | bind {lo pos e w flat n} (tree : Operand e w flat n) (bare : Unambiguous e)
      (loc : Syntax.Located ⟨lo,pos⟩ e) :
      Leaf (compute lo pos e) (w.thenWrite (localResult pos))
  | requireLt {lo pos l r sp w n} (test : Test "x" (.mk (.binary .lt l r) sp) w n)
      (loc : Syntax.Located ⟨lo,pos⟩ (.mk (.binary .lt l r) sp)) :
      Leaf (guardedRead lo pos (.mk (.binary .lt l r) sp)) (w.thenWrite (localResult pos))
  | sequence {lo pos hi g ss w} (shape : StatementsAt pos g ss lo w) (room : pos+10 < hi) :
      Leaf (blockAt ⟨lo,hi⟩ (ss,readX pos)) w
  | named {lo pos hi ss w} (z : String) (ok : LocalName z)
      (pre : Prefix pos (nameResult z pos) ss lo w) (room : nameEnd z pos < hi) :
      Leaf (blockAt ⟨lo,hi⟩ (ss,readName z pos)) w
  | levels (start : Nat) (qs : List Int) {g ss w}
      (shape : Statements g ss (start+4*qs.length) w) :
      Leaf (nestedAt start ss qs) (Levels.marks start w qs)

/-- Each child must fit strictly between its parent's endpoints.
Siblings may abut. Neither checker budgets nor a depth limit occur here. -/
inductive Direct : Nat → Nat → List SExpr → Writes → Prop where
  | nil (lo hi) : Direct lo hi [] ⟨[],[]⟩
  | cons {lo hi e u es w} (leaf : Leaf e u) (left : lo ≤ e.sp.lo) (right : e.sp.hi < hi)
      (rest : Direct e.sp.hi hi es w) : Direct lo hi (e::es) (u.thenWrite w)
  | fork {lo hi a as u es w} (p : Span) (inner : Direct (p.lo+1) p.hi (a::as) u)
      (left : lo ≤ p.lo) (right : p.hi < hi) (rest : Direct p.hi hi es w) :
      Direct lo hi (anyAt p (a::as)::es) (u.thenWrite w)
  | after {lo hi start stop ss a as u v es w} (p : Span)
      (inner : Direct (p.lo+1) p.hi (a::as) u) (pre : Prefix p.lo u ss start v)
      (left : lo ≤ start) (endpt : p.hi < stop) (right : stop < hi)
      (rest : Direct stop hi es w) :
      Direct lo hi (blockAt ⟨start,stop⟩ (ss,anyAt p (a::as)) :: es) (v.thenWrite w)

theorem Statements.room {g ss lo w} (shape : Statements g ss lo w) : lo ≤ 168 :=
  shape.atReturn.room

theorem Leaf.width {e w} (a : Leaf e w) : e.sp.lo + 10 ≤ e.sp.hi := by
  cases a with
  | read | literal => exact Nat.le_refl _
  | localRead z pos ok =>
    have := ok.1
    change pos + 10 ≤ nameEnd z pos
    unfold nameEnd
    omega
  | @named lo pos hi _ _ z _ pre room =>
    have := pre.room
    change lo + 10 ≤ hi
    unfold nameEnd at room
    omega
  | @bind lo pos _ _ _ _ _ _ loc | @requireLt lo pos _ _ _ _ _ _ loc =>
    obtain ⟨l,h,r⟩ := Mixed.within loc
    change lo + 10 ≤ pos + 11
    dsimp at l r
    omega
  | @sequence lo pos hi _ _ _ shape room =>
    have left := shape.room
    change lo + 10 ≤ hi
    omega
  | levels start qs shape =>
    have room := shape.room
    change start + 10 ≤ Levels.stop qs.length
    unfold Levels.stop
    omega

/-- Only children of a block see its new names. The remaining siblings
always take the same incoming list as the head. -/
inductive DirectIn : List String → Nat → Nat → List SExpr → Writes → Prop where
  | nil {ns} (lo hi) : DirectIn ns lo hi [] ⟨[],[]⟩
  | cons {ns lo hi e u es w} (leaf : Leaf e u) (left : lo ≤ e.sp.lo) (right : e.sp.hi < hi)
      (rest : DirectIn ns e.sp.hi hi es w) : DirectIn ns lo hi (e::es) (u.thenWrite w)
  | named {ns ns' lo hi start stop pos ss u es w} (z : String) (ok : LocalName z)
      (pre : PrefixIn pos (nameResult z pos) ns ns' ss start u)
      (left : lo ≤ start) (room : nameEnd z pos < stop) (right : stop < hi)
      (rest : DirectIn ns stop hi es w) :
      DirectIn ns lo hi (blockAt ⟨start,stop⟩ (ss,readName z pos) :: es) (u.thenWrite w)
  | fork {ns lo hi a as u es w} (p : Span) (inner : DirectIn ns (p.lo+1) p.hi (a::as) u)
      (left : lo ≤ p.lo) (right : p.hi < hi) (rest : DirectIn ns p.hi hi es w) :
      DirectIn ns lo hi (anyAt p (a::as)::es) (u.thenWrite w)
  | after {ns ns' lo hi start stop ss a as u v es w} (p : Span)
      (pre : PrefixIn p.lo u ns ns' ss start v) (inner : DirectIn ns' (p.lo+1) p.hi (a::as) u)
      (left : lo ≤ start) (endpt : p.hi < stop) (right : stop < hi)
      (rest : DirectIn ns stop hi es w) :
      DirectIn ns lo hi (blockAt ⟨start,stop⟩ (ss,anyAt p (a::as)) :: es) (v.thenWrite w)

theorem Direct.inScope {lo hi es w} (a : Direct lo hi es w) (ns : List String) :
    DirectIn ns lo hi es w := by
  induction a generalizing ns with
  | nil => exact .nil _ _
  | cons leaf left right _ ih => exact .cons leaf left right (ih ns)
  | fork p _ left right _ inner rest => exact .fork p (inner ns) left right (rest ns)
  | after p _ pre left room right _ inner rest =>
    obtain ⟨ns',shape⟩ := pre.inScope ns
    exact .after p shape (inner ns') left room right (rest ns)

theorem DirectIn.width {ns lo hi es w} (a : DirectIn ns lo hi es w) (ne : es ≠ []) : lo + 10 < hi := by
  induction a with
  | nil => contradiction
  | cons leaf left right => have := leaf.width; omega
  | fork p _ left right _ inner _ => have := inner (by simp); omega
  | named _ _ pre left room right _ _ =>
    have := pre.room
    unfold nameEnd at room
    omega
  | after p pre _ left endpt right _ inner _ =>
    have := inner (by simp)
    have := pre.room
    omega

theorem Direct.width {lo hi es w} (a : Direct lo hi es w) (ne : es ≠ []) : lo + 10 < hi := by
  exact (a.inScope []).width ne

inductive Arm : SExpr → Writes → Prop where
  | read (pos : Nat) : Arm (readX pos) (localResult pos)
  | literal (pos : Nat) (n : Int) : Arm (result pos n) ⟨returned pos,[]⟩
  | bind {lo pos e w flat n} (tree : Operand e w flat n) (bare : Unambiguous e)
      (loc : Syntax.Located ⟨lo,pos⟩ e) :
      Arm (compute lo pos e) (w.thenWrite (localResult pos))
  | nested (qs : List Int) {ss w} (shape : Series ss (143+4*qs.length) w) :
      Arm (blockAt ⟨143,Levels.stop qs.length⟩ (Levels.body 143 ss qs)) (Levels.marks 143 w qs)
  | placed (start : Nat) (qs : List Int) {ss w} (shape : Series ss (start+4*qs.length) w)
      (room : start+4*qs.length ≤ 168) :
      Arm (nestedAt start ss qs) (Levels.marks start w qs)
  | guarded (start : Nat) (qs : List Int) {ss w} (shape : Guarded ss (start+4*qs.length) w) :
      Arm (nestedAt start ss qs) (Levels.marks start w qs)
  | requireLt {lo pos l r sp w n} (test : Test "x" (.mk (.binary .lt l r) sp) w n)
      (loc : Syntax.Located ⟨lo,pos⟩ (.mk (.binary .lt l r) sp)) :
      Arm (guardedRead lo pos (.mk (.binary .lt l r) sp)) (w.thenWrite (localResult pos))
  | requireSeries {lo stmt l r sp w n ss v} (test : Test "x" (.mk (.binary .lt l r) sp) w n)
      (loc : Syntax.Located ⟨lo,168⟩ (.mk (.binary .lt l r) sp)) (rest : Series ss sp.hi v) :
      Arm (guardedSeries lo stmt (.mk (.binary .lt l r) sp) ss) (w.thenWrite v)
  | direct (p : Span) {a as w} (inner : Direct (p.lo+1) p.hi (a::as) w) :
      Arm (anyAt p (a::as)) w
  | after {start stop ss a as u v} (p : Span) (inner : Direct (p.lo+1) p.hi (a::as) u)
      (pre : Prefix p.lo u ss start v) (room : p.hi < stop) :
      Arm (blockAt ⟨start,stop⟩ (ss,anyAt p (a::as))) v
  | sequence {lo pos hi g ss w} (shape : StatementsAt pos g ss lo w) (room : pos+10 < hi) :
      Arm (blockAt ⟨lo,hi⟩ (ss,readX pos)) w
  | named {lo pos hi ss w} (z : String) (ok : LocalName z)
      (pre : Prefix pos (nameResult z pos) ss lo w) (room : nameEnd z pos < hi) :
      Arm (blockAt ⟨lo,hi⟩ (ss,readName z pos)) w
  | lexical {lo pos hi ss w ns} (z : String) (ok : LocalName z)
      (pre : PrefixIn pos (nameResult z pos) ["x"] ns ss lo w) (room : nameEnd z pos < hi) :
      Arm (blockAt ⟨lo,hi⟩ (ss,readName z pos)) w
  | localChoice (p : Span) {a as w} (inner : DirectIn ["x"] (p.lo+1) p.hi (a::as) w) :
      Arm (anyAt p (a::as)) w
  | prefixed {lo ss w} (shape : Guarded ss lo w) : Arm (blockAt ⟨lo,181⟩ (ss,useX)) w

/-- With a nonempty series, the first initializer is already located
before useX. Only an empty series needs a separate span check. -/
theorem Arm.series (start : Nat) (qs : List Int) {a ss w}
    (shape : Series (a::ss) (start+4*qs.length) w) :
    Arm (nestedAt start (a::ss) qs) (Levels.marks start w qs) := by
  refine .placed start qs shape ?_
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,p,_,l,h,r⟩,_⟩ := shape
  exact Nat.le_trans l (Nat.le_trans (Nat.le_of_lt h) r)

/-- The syntax order is also the order of visits. Later recordings are
prepended, while action outcomes remain in source order. -/
inductive Arms : Nat → List SExpr → Writes → Prop where
  | nil (lo) : Arms lo [] ⟨[],[]⟩
  | cons {lo e u es w} (arm : Arm e u) (placed : Syntax.Inside ⟨lo,230⟩ e.sp)
      (rest : Arms e.sp.hi es w) : Arms lo (e::es) (u.thenWrite w)

def Input (s : Schema) (e : SExpr) :=
  ∃ t, expr s true 15 [("x",.int),("self",.state)] true (some .state) e = some t ∧
    t.size.depth ≤ 11

/-- The child offset r is zero for the outer choice. In an inner
choice it includes the size of the parent. Keep the actual arity guard
separate from how many alternatives happen to fit in the byte range. -/
theorem choice_children {s env d p es t r}
    (run : expr s true (d+1) env true (some .state) (anyAt p es) = some t)
    (size : t.size.depth + r ≤ 12) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ ∀ e ∈ es, ∃ u,
      expr s true d env true (some .state) e = some u ∧ u.size.depth + r ≤ 11 := by
  unfold anyAt at run
  rw [expr] at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,guarded,sizes,branches,rfl⟩ := run
  unfold guard at guarded
  split at guarded <;> try contradiction
  rename_i ok
  simp at ok
  refine ⟨List.length_pos_iff.mpr ok.1,ok.2,?_⟩
  intro e mem
  obtain ⟨_,hit,small⟩ := sized_member branches e mem
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨t,check,_,_,rfl⟩ := hit
  refine ⟨t,check,?_⟩
  change (node sizes).depth + r ≤ 12 at size
  omega

section
variable {env : Env} {d j : Nat} {p : Span} {es : List SExpr} {s : Schema}

def InputIn (s : Schema) (env : Env) (j d : Nat) (e : SExpr) :=
  ∃ t, expr s true d env true (some .state) e = some t ∧ t.size.depth + j ≤ 11

theorem InputIn.children (input : InputIn s env j (d+1) (anyAt p es)) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ ∀ e ∈ es, InputIn s env (j+1) d e := by
  obtain ⟨_,run,size⟩ := input
  exact choice_children (r := j+1) run (by omega)

theorem InputIn.block {b} (input : InputIn s env j (d+1) (blockAt p b)) :
    ∃ t, Fragment.block s true (expr s true d) env true (some .state)
      (.mk b.1 b.2 p) = some t ∧ t.size.depth + j ≤ 10 := by
  obtain ⟨_,hit,size⟩ := input
  unfold blockAt at hit
  rw [expr] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
  obtain ⟨v,ok,rfl⟩ := hit
  have smaller := child_depth (x := v.size) (.head [])
  refine ⟨v,ok,?_⟩
  change (node [v.size]).depth + j ≤ 11 at size
  omega

end

theorem inputs {req : InputFile} {es src} (v : Valid (modelFor req es) req.key src) :
    src.layout.enums = [("E",["A","B"])] ∧ 1 ≤ es.length ∧ es.length ≤ 8 ∧
    ∀ e ∈ es, Input src.layout e := by
  obtain ⟨enums,_,run,depth⟩ := step_depth v
  simp only [block,lexicalLet,List.forIn_cons,List.forIn_nil,Option.mapM_none,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,⟨_,⟨_,name,_,rfl,a,init,_,_,rfl⟩,rest⟩,t,arms,rfl⟩ := run
  rw [show one (Witness.path "x" 122) = some "x" by rfl] at name
  cases name
  cases rest
  rw [(sum_input (Or.inl rfl) (l := firstSum) init).1] at arms
  have lower := child_depth (x := t.size) (.head [node [leaf,a.size]])
  change (node [t.size,node [leaf,a.size]]).depth + 3 ≤ 16 at depth
  exact ⟨enums,choice_children (p := ⟨142,230⟩) (es := es) (r := 0) arms (by omega)⟩

def InputAt (s : Schema) (j d : Nat) (e : SExpr) :=
  ∃ t, expr s true d [("x",.int),("self",.state)] true (some .state) e = some t ∧
    t.size.depth + j ≤ 11

theorem InputAt.block {d j p s b} (input : InputAt s j (d+1) (blockAt p b)) :
    ∃ t, Fragment.block s true (expr s true d) [("x",.int),("self",.state)] true (some .state)
      (.mk b.1 b.2 p) = some t ∧ t.size.depth + j ≤ 10 := by
  exact InputIn.block (j := j) (env := [("x",.int),("self",.state)]) input

theorem InputAt.initializer {s j d lo pos e} (a : InputAt s j (d+1) (compute lo pos e)) :
    ∃ t, expr s true d [("x",.int),("self",.state)] false none e = some t ∧
      t.size.depth + j ≤ 8 := by
  unfold compute at a
  obtain ⟨_,run,size⟩ := a.block
  simp only [Fragment.block,List.forIn_cons,List.forIn_nil,Option.mapM_none,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,⟨_,⟨_,_,_,rfl,t,init,_,_,rfl⟩,rest⟩,r,_,rfl⟩ := run
  cases rest
  have inner := child_depth (x := t.size) (.tail leaf (.head []))
  have outer := child_depth (x := node [leaf,t.size]) (.tail r.size (.head []))
  refine ⟨t,init,?_⟩
  change (node [r.size,node [leaf,t.size]]).depth + j ≤ 10 at size
  omega

theorem Input.block {s p b} (a : Input s (blockAt p b)) :
    ∃ t, Fragment.block s true (expr s true 14) [("x",.int),("self",.state)] true (some .state)
      (.mk b.1 b.2 p) = some t ∧ t.size.depth ≤ 10 := by
  exact InputAt.block (j := 0) a

theorem Input.initializer {s lo pos e} (a : Input s (compute lo pos e)) :
    ∃ t, expr s true 14 [("x",.int),("self",.state)] false none e = some t ∧
      t.size.depth ≤ 8 := by
  exact InputAt.initializer (j := 0) a

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
