import Pipeline.Surface.Tr.Preservation.ChoiceArm

/-!
# Experimental #249, ordered heterogeneous alternatives

Compose checker effects in visit order, retaining the enclosing scope
after each alternative. Translate every arm against the same pre-choice
environment using the final tables. Body.any handles ordered concatenation
and error accumulation, including repeated states.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail
open Mixed (write)

def visitArms (id : Nat) (es : List SExpr) : Check.M Unit := do
  for e in es do Check.stepBranchAt (99968+30) e (.def_ id)

structure CheckedList (lo : Nat) (es : List SExpr) (w : Writes) : Prop where
  fit : Fits ⟨lo,233⟩ w
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available ["x"] [] st →
    (visitArms id es).run st = .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    ∀ e ∈ es, Preservation.Body id "n" cx Δ 15 996 [] e

variable {lo : Nat} {es : List SExpr} {w : Writes} {s : Schema}

private theorem CheckedList.atRoot (a : CheckedList lo es w) :
    CheckedListAt 99968 15 996 lo 233 es w := ⟨a.fit,a.run,a.form⟩

theorem CheckedList.cons {e u} (first : Checked e u) (placed : Syntax.Inside ⟨lo,230⟩ e.sp)
    (rest : CheckedList e.sp.hi es w) : CheckedList lo (e::es) (u.thenWrite w) := by
  have part : Syntax.Inside ⟨lo,233⟩ e.sp :=
    ⟨placed.1,placed.2.1,Nat.le_trans placed.2.2 (by dsimp; decide)⟩
  have all := CheckedListAt.cons (u := u) ⟨first.fit,first.run,first.form⟩ part
    (Nat.lt_of_le_of_lt placed.2.2 (by dsimp; decide)) rest.atRoot
  exact ⟨all.fit,all.run,all.form⟩

theorem Arms.checked (shape : Arms lo es w) (enums : s.enums = [("E",["A","B"])])
    (field : s.fields.lookup "n" = some .int)
    (lower : 143 ≤ lo) (inputs : ∀ e ∈ es, Input s e) : CheckedList lo es w := by
  induction shape with
  | nil start =>
    have empty := CheckedListAt.nil (m := 99968) (d := 15) (k := 996) (lo := start) (hi := 233)
    exact ⟨empty.fit,empty.run,empty.form⟩
  | cons arm placed _ ih =>
    have inside := Syntax.Inside.trans (a := ⟨143,230⟩) (by
      unfold Syntax.Inside at placed ⊢
      dsimp at placed ⊢
      omega) placed
    exact CheckedList.cons (arm.checked enums field inside (inputs _ (.head _))) placed
      (ih (by unfold Syntax.Inside at placed; dsimp at placed; omega)
        (fun e mem => inputs e (.tail _ mem)))

open _root_.Surface.Check in
theorem CheckedList.choice {h id st} (all : CheckedList lo es w)
    (a : Recording.Slots s h id st w.types) (live : Nested.Available ["x"] [] st) :
    (stepAt (99968+31) (choiceOf es) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  exact all.atRoot.runChoice ⟨142,230⟩ a live

theorem CheckedList.trace (all : CheckedList 143 es w) :
    Trace [lexicalLet] (choiceOf es) (w.types ++ sumWrites) w.names := by
  have initial : Mixed.Range ⟨89,143⟩ sumWrites := by
    constructor <;> simp [sumWrites,flatWrites,Mixed.Distinct,List.pairwise_cons,
      Syntax.Inside,Span.mk.injEq]
  refine ⟨(Mixed.join .number initial all.fit.1 (by unfold Syntax.Inside; decide)
      (by unfold Syntax.Inside; decide) (by decide)).2,
    ⟨fun x mem => Syntax.Inside.trans (b := ⟨143,233⟩) (by unfold Syntax.Inside; decide)
      (all.fit.2.1 x mem),all.fit.2.2⟩,?_,?_⟩
  · intro s id st a
    exact Recording.outer_run (d := 99968) (fun slots live => all.choice slots live) a rfl
  · intro id st hits dispatch names
    obtain ⟨both,first⟩ := List.forall_mem_append.mp hits
    obtain ⟨_,sum⟩ := sum_form 12 988 (id := id) (first (⟨128,132⟩,.state)
      (by simp [sumWrites,flatWrites])) dispatch
    have empty : Visible [] (Capture.stepCx st) Γ := by simp [Visible]
    exact .bind (Witness.ident "x" 122) _ _ _ rfl (by decide)
      (by change "step.x" ≠ "self"; decide) sum
      (.any _ es (all.form (empty.push "x") rfl both dispatch names))

private theorem head_span {x : Option Span} {xs : List (Option Span)}
    {walk : List (Option Span) → Option Nat} {last}
    (hit : walk (x :: xs) = some last) (fail : walk (none :: xs) = none) :
    ∃ q, x = some q ∧ walk (some q :: xs) = some last := by
  cases x with
  | none => rw [fail] at hit; contradiction
  | some q => exact ⟨q,rfl,hit⟩

/-- Invert a successful nonempty suffix without having to repeat the
private visitor's handling of patterns, annotations and guards. -/
private theorem suffix_step {d p s ss e} (ok : Syntax.SuffixAt d p (s :: ss) e) :
    ∃ sp, p.lo ≤ sp.lo ∧ sp.lo < sp.hi ∧ Syntax.SuffixAt d ⟨sp.hi,p.hi⟩ ss e ∧
      (∀ v stmt, s = .require v stmt → stmt = sp ∧ Syntax.Located sp v) := by
  obtain ⟨q,last,hit,order,bound⟩ := ok
  rw [List.map_cons,List.cons_append] at order
  obtain ⟨sp,run,order⟩ := head_span order rfl
  conv at order => lhs; whnf
  split at order
  · contradiction
  rename_i check
  unfold guard at check
  split at check <;> try contradiction
  rename_i good
  simp at good
  refine ⟨sp,good.1,good.2,⟨q,last,hit,order,bound⟩,?_⟩
  rintro v stmt rfl
  conv at run => lhs; whnf
  split at run
  · contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨endpt,walk,_,check,eq⟩ := run
  cases eq
  unfold guard at check
  split at check <;> try contradiction
  rename_i le
  obtain ⟨q',visit,walk⟩ := head_span walk rfl
  exact ⟨rfl,Syntax.SuffixAt.nil (d := d) ⟨q',endpt,visit,walk,le⟩⟩

theorem suffix_inside {d p ss e} (ok : Syntax.SuffixAt d p ss e) : Syntax.Inside p e.sp := by
  induction ss generalizing p with
  | nil => exact Mixed.within ok.nil
  | cons s ss ih =>
    obtain ⟨_,start,len,rest,_⟩ := suffix_step ok
    obtain ⟨l,h,r⟩ := ih rest
    exact ⟨Nat.le_trans start (Nat.le_trans (Nat.le_of_lt len) l),h,r⟩

theorem suffix_end {d p ss e} (ok : Syntax.SuffixAt d p ss e) : e.sp.hi ≤ p.hi :=
  (suffix_inside ok).2.2

/-- The checker proof advances to the previous operand's end. The
syntax walk advances to the statement's end, which can be later. -/
def PrefixSites (lo pos : Nat) (ss : List SStmt) : Prop :=
  ∃ (d : Nat) (p : Span) (e : SExpr), lo ≤ p.lo ∧ e.sp.lo = pos ∧ Syntax.SuffixAt d p ss e

theorem prefix_sites {outer p ss e} (loc : Syntax.Located outer (blockAt p (ss,e))) :
    PrefixSites p.lo e.sp.lo ss := by
  obtain ⟨d,r,sub,_,body⟩ := loc.suffix
  exact ⟨d,r,e,sub.1,rfl,body⟩

theorem PrefixSites.room {lo pos ss} (sites : PrefixSites lo pos ss) : lo ≤ pos := by
  obtain ⟨_,_,_,lower,rfl,run⟩ := sites
  exact Nat.le_trans lower (suffix_inside run).1

private theorem operand_site {v p lo pos ss} (loc : Syntax.Located p v) (lower : lo ≤ p.lo)
    (rest : PrefixSites v.sp.hi pos ss) : Syntax.Located ⟨lo,pos⟩ v := by
  cases v with
  | mk k q =>
    obtain ⟨d,sp,visit,sub⟩ := loc.tight
    exact ⟨d,sp,visit,Syntax.Inside.trans (b := q)
      ⟨Nat.le_trans lower loc.span.1,loc.span.2.1,rest.room⟩ sub⟩

theorem PrefixSites.bind {lo pos a v sp ss}
    (sites : PrefixSites lo pos (.let_ a none v sp :: ss)) :
    Syntax.Located ⟨lo,pos⟩ v ∧ PrefixSites v.sp.hi pos ss := by
  obtain ⟨d,p,e,lower,rfl,run⟩ := sites
  cases v with
  | mk k q =>
    obtain ⟨loc,r,_,next,run⟩ := run.cons
    have rest : PrefixSites q.hi e.sp.lo ss := ⟨d,r,e,next,rfl,run⟩
    exact ⟨operand_site loc lower rest,rest⟩

theorem PrefixSites.check {lo pos v sp ss}
    (sites : PrefixSites lo pos (.require v sp :: ss)) :
    Syntax.Located ⟨lo,pos⟩ v ∧ PrefixSites v.sp.hi pos ss := by
  obtain ⟨d,p,e,lower,rfl,run⟩ := sites
  obtain ⟨s,start,_,run,guardLoc⟩ := suffix_step run
  obtain ⟨_,loc⟩ := guardLoc _ _ rfl
  have rest : PrefixSites v.sp.hi e.sp.lo ss :=
    ⟨d,⟨s.hi,p.hi⟩,e,(Mixed.within loc).2.2,rfl,run⟩
  exact ⟨operand_site loc (Nat.le_trans lower start) rest,rest⟩

theorem compute_loc {outer lo pos e} (loc : Syntax.Located outer (compute lo pos e)) :
    Syntax.Located ⟨lo,pos⟩ e :=
  (prefix_sites loc).bind.1

theorem guarded_loc {outer lo pos e} (loc : Syntax.Located outer (guardedRead lo pos e)) :
    Syntax.Located ⟨lo,pos⟩ e :=
  (prefix_sites loc).check.1

/-- Lexical requirements without placement arguments. A binding can
read only the incoming names. Its continuation sees the new name. -/
inductive PrefixShape (endWrites : Writes) :
    List String → List String → List SStmt → Writes → Prop where
  | finish {ns} : PrefixShape endWrites ns ns [] endWrites
  | check {ns ns' stmt l r sp w n ss v} (tree : Test "x" (.mk (.binary .lt l r) sp) w n)
      (rest : PrefixShape endWrites ns ns' ss v) :
      PrefixShape endWrites ns ns' (.require (.mk (.binary .lt l r) sp) stmt :: ss) (w.thenWrite v)
  | bind {ns ns' p pat stmt e w flat n ss v} (x : Ident) (src : x.text ≠ "self")
      (tree : Operand e w flat n) (bare : Initializer ns e)
      (rest : PrefixShape endWrites (x.text :: ns) ns' ss v) :
      PrefixShape endWrites ns ns' (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss) (w.thenWrite v)

theorem PrefixShape.place {u ns ns' ss pos} (shape : PrefixShape u ns ns' ss w)
    (sites : PrefixSites lo pos ss) : PrefixIn pos u ns ns' ss lo w := by
  induction shape generalizing lo with
  | finish => exact .finish sites.room
  | check tree _ ih =>
    obtain ⟨loc,tail⟩ := sites.check
    exact .check tree loc (ih tail)
  | bind x src tree bare _ ih =>
    obtain ⟨loc,tail⟩ := sites.bind
    exact .bind x src tree bare loc (ih tail)

/-- The block reserves a closing byte even after a nonempty prefix. -/
theorem block_room {outer p ss e} (loc : Syntax.Located outer (blockAt p (ss,e))) :
    e.sp.hi < p.hi := by
  obtain ⟨_,_,_,lt,body⟩ := loc.suffix
  exact Nat.lt_of_le_of_lt (suffix_end body) lt

/-- Each remaining sibling starts after the previous end. Equality
is allowed at a shared boundary, but the parent must close later. -/
def OrderedIn (p : Span) (lo : Nat) (es : List SExpr) : Prop :=
  (∀ e ∈ es, Syntax.Located p e ∧ lo ≤ e.sp.lo ∧ e.sp.hi < p.hi) ∧
  es.Pairwise (fun a b => a.sp.hi ≤ b.sp.lo)

theorem OrderedIn.cons {p e} (ranges : OrderedIn p lo (e::es)) :
    Syntax.Located p e ∧ Syntax.Inside ⟨lo,p.hi⟩ e.sp ∧ e.sp.hi < p.hi ∧
    OrderedIn p e.sp.hi es := by
  obtain ⟨loc,left,right⟩ := ranges.1 _ (.head _)
  obtain ⟨before,pairs⟩ := List.pairwise_cons.mp ranges.2
  refine ⟨loc,⟨left,(Mixed.within loc).2.1,Nat.le_of_lt right⟩,right,?_,pairs⟩
  intro x mem
  obtain ⟨hit,_,endpt⟩ := ranges.1 x (.tail _ mem)
  exact ⟨hit,before x mem,endpt⟩

/-- Project the strict child ranges from a successful syntax walk.
The visitor and its ordered-list helper are private to FragmentSyntax.
Reduce the outer bind and each nonempty step, keeping the visit itself
abstract until Mixed.within identifies the returned span. -/
theorem choice_ranges {outer p es} (loc : Syntax.Located outer (anyAt p es)) :
    OrderedIn p (p.lo+1) es := by
  obtain ⟨d,sp,hit,sub⟩ := loc
  cases d with
  | zero => contradiction
  | succ d =>
    unfold anyAt at hit
    conv at hit => lhs; whnf
    split at hit
    · contradiction
    rename_i last order
    have bound : last < p.hi := by
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
      obtain ⟨_,ok,_⟩ := hit
      unfold guard at ok
      split at ok <;> first | assumption | contradiction
    have lower : p.lo ≤ p.lo+1 := Nat.le_succ _
    generalize p.lo+1 = lo at order lower ⊢
    suffices lo ≤ last ∧ OrderedIn p lo es from this.2
    induction es generalizing lo with
    | nil =>
      change some lo = some last at order
      simp [Option.some.inj order,OrderedIn]
    | cons e es ih =>
      rw [List.map_cons] at order
      obtain ⟨q,visit,order⟩ := head_span order rfl
      conv at order => lhs; whnf
      split at order
      · contradiction
      rename_i ok
      unfold guard at ok
      split at ok <;> try contradiction
      rename_i checked
      simp at checked
      obtain ⟨stop,tail,pairs⟩ := ih q.hi order (by omega)
      have inside := Mixed.within (show Syntax.Located q e from
        ⟨d,q,visit,Nat.le_refl _,checked.2,Nat.le_refl _⟩)
      refine ⟨by omega,?_,List.pairwise_cons.mpr ⟨?_,pairs⟩⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨⟨d,q,visit,by unfold Syntax.Inside; omega⟩,
            Nat.le_trans checked.1 inside.1,by have := inside.2.2; omega⟩
        obtain ⟨loc,l,r⟩ := tail x later
        exact ⟨loc,by omega,r⟩
      · exact fun x mem => Nat.le_trans inside.2.2 (tail x mem).2.1

/-- The same walk that separates siblings supplies the tail endpoint
and the location needed to descend through another choice. -/
theorem OrderedIn.block {p b ss e} (ranges : OrderedIn p lo es)
    (mem : blockAt b (ss,e) ∈ es) : Syntax.Located b e ∧ e.sp.hi < b.hi := by
  have loc := (ranges.1 _ mem).1
  exact ⟨loc.tight.group,block_room loc⟩

theorem choice_placed {outer p es} (loc : Syntax.Located outer (anyAt p es)) :
    ∀ e ∈ es, Syntax.Located p e ∧ p.lo + 1 ≤ e.sp.lo ∧ e.sp.hi < p.hi :=
  (choice_ranges loc).1

theorem root_ranges {req : InputFile} {es src} (v : Valid (modelFor req es) req.key src) :
    OrderedIn ⟨142,230⟩ 143 es := by
  have placed := (header_ranges v.2.1 (f := sourceAt req (implementation [lexicalLet] (choiceOf es))) rfl).1
    (stepHeader [lexicalLet] (choiceOf es)) (.tail _ (.head _))
  exact choice_ranges (p := ⟨142,230⟩) (es := es)
    (placed.tail (stmts := [lexicalLet]) (b := ⟨112,233⟩) rfl)

theorem root_placed {req : InputFile} {es src} (v : Valid (modelFor req es) req.key src) :
    ∀ e ∈ es, Syntax.Located ⟨142,230⟩ e ∧ 143 ≤ e.sp.lo ∧ e.sp.hi < 230 :=
  (root_ranges v).1

/-- Sibling order is supplied by Arms. The final strict byte comes
from the source walk, since Arms by itself permits an end at 230. -/
theorem Arms.directIn (shape : Arms lo es w) (strict : ∀ e ∈ es, e.sp.hi < 230) :
    DirectIn ["x"] lo 230 es w := by
  induction shape with
  | nil => exact .nil _ _
  | cons arm inside _ ih =>
    exact arm.prepend inside.1 (strict _ (.head _)) (Nat.le_refl _)
      (ih (fun e h => strict e (.tail _ h)))

/-- The same scoped induction visits the outer and nested choices.
Only the final write range is widened for the enclosing step. -/
theorem DirectIn.atRoot (tree : DirectIn ["x"] 143 230 es w)
    (enums : s.enums = [("E",["A","B"])]) (field : s.fields.lookup "n" = some .int)
    (each : ∀ e ∈ es, Input s e) : CheckedList 143 es w := by
  have all := tree.scoped (j := 0) (d := 15) (m := 99968) (k := 996) enums field
    Aligned.start Earlier.start (by decide) (by decide) each
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨Sequential.widen all.fit (by unfold Syntax.Inside; decide),all.run,all.form⟩

theorem accepted {req : InputFile} {src} (shape : Arms 143 es w) (v : Valid (modelFor req es) req.key src) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ Resolved (name := req.key) (modelFor req es) src (w.types ++ sumWrites) w.names := by
  obtain ⟨enums,min,max,each⟩ := inputs v
  have field : src.layout.fields.lookup "n" = some .int := by
    rw [(Witness.select_methods (template v)).fields]
    rfl
  have tree := shape.directIn (fun e h => (root_placed v e h).2.2)
  exact ⟨min,max,(tree.atRoot enums field each).trace.resolved v⟩

/-- The nested grammar records syntax and lexical scope only. Range
comparisons between alternatives and their parent are reconstructed
from the enclosing choice. Block-internal room is still explicit. -/
inductive Branches : List String → List SExpr → Writes → Prop where
  | nil {ns} : Branches ns [] ⟨[],[]⟩
  | cons {ns e u es w} (leaf : Leaf e u) (rest : Branches ns es w) :
      Branches ns (e::es) (u.thenWrite w)
  | named {ns ns' start stop pos ss u es w} (z : String) (ok : LocalName z)
      (pre : PrefixIn pos (nameResult z pos) ns ns' ss start u)
      (room : nameEnd z pos < stop) (rest : Branches ns es w) :
      Branches ns (blockAt ⟨start,stop⟩ (ss,readName z pos) :: es) (u.thenWrite w)
  | fork {ns a as u es w} (p : Span) (inner : Branches ns (a::as) u)
      (rest : Branches ns es w) :
      Branches ns (anyAt p (a::as)::es) (u.thenWrite w)
  | after {ns ns' start stop ss a as u v es w} (p : Span)
      (pre : PrefixIn p.lo u ns ns' ss start v) (inner : Branches ns' (a::as) u)
      (endpt : p.hi < stop) (rest : Branches ns es w) :
      Branches ns (blockAt ⟨start,stop⟩ (ss,anyAt p (a::as)) :: es) (v.thenWrite w)

theorem Branches.place {ns p} (tree : Branches ns es w) (ranges : OrderedIn p lo es) :
    DirectIn ns lo p.hi es w := by
  induction tree generalizing p lo with
  | nil => exact .nil _ _
  | cons leaf _ tail =>
    obtain ⟨_,inside,right,rest⟩ := ranges.cons
    exact .cons leaf inside.1 right (tail rest)
  | named z ok pre room _ tail =>
    obtain ⟨_,inside,right,rest⟩ := ranges.cons
    exact .named z ok pre inside.1 room right (tail rest)
  | fork sp _ _ children tail =>
    obtain ⟨loc,inside,right,rest⟩ := ranges.cons
    exact .fork sp (children (choice_ranges loc)) inside.1 right (tail rest)
  | after sp pre _ endpt _ children tail =>
    obtain ⟨loc,inside,right,rest⟩ := ranges.cons
    exact .after sp pre (children (choice_ranges loc.group)) inside.1 endpt right (tail rest)

/-- Existing individual arms can be mixed with nested choices whose
sibling positions have yet to be checked. -/
inductive Alternatives : List SExpr → Writes → Prop where
  | nil : Alternatives [] ⟨[],[]⟩
  | cons {e u es w} (arm : Arm e u) (rest : Alternatives es w) :
      Alternatives (e::es) (u.thenWrite w)
  | choice {a as u es w} (p : Span) (inner : Branches ["x"] (a::as) u)
      (rest : Alternatives es w) :
      Alternatives (anyAt p (a::as)::es) (u.thenWrite w)

theorem Alternatives.place (shape : Alternatives es w) (ranges : OrderedIn ⟨142,230⟩ lo es) :
    Arms lo es w := by
  induction shape generalizing lo with
  | nil => exact .nil _
  | cons arm _ tail =>
    obtain ⟨_,inside,_,rest⟩ := ranges.cons
    exact .cons arm inside (tail rest)
  | choice p inner _ tail =>
    obtain ⟨loc,inside,_,rest⟩ := ranges.cons
    exact .cons (.localChoice p (inner.place (choice_ranges loc))) inside (tail rest)

theorem Alternatives.accepted {req : InputFile} {src} (shape : Alternatives es w) (v : Valid (modelFor req es) req.key src) :
    Arms 143 es w ∧ 1 ≤ es.length ∧ es.length ≤ 8 ∧
      Resolved (name := req.key) (modelFor req es) src (w.types ++ sumWrites) w.names := by
  have arms := shape.place (root_ranges v)
  exact ⟨arms,ChoiceList.accepted arms v⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
