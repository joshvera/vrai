import Pipeline.Surface.Tr.Preservation.Lexical

/-!
# Experimental #249, repeated action scopes

Each offset contributes one strict x = x + q and a choice. The first
alternative enters the next block, the second reads this level's x.
At the bottom the original Series may bind and shadow several names.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.Levels
open _root_.Surface LocalTail

def shift (lo : Nat) (q : Int) : SExpr :=
  .mk (.binary .add (Witness.ref "x" (lo+1)) (.mk (.int q) ⟨lo+2,lo+3⟩)) ⟨lo+1,lo+3⟩

def shadow (lo : Nat) (q : Int) : SStmt :=
  .let_ (.mk (.path (Witness.path "x" lo)) ⟨lo,lo+1⟩) none (shift lo q) ⟨lo,lo+3⟩

def shiftWrites (lo : Nat) : Writes :=
  ⟨[(⟨lo+1,lo+3⟩,.number),(⟨lo+2,lo+3⟩,.number),(⟨lo+1,lo+2⟩,.number)],
    [(⟨lo+1,lo+2⟩,"x")]⟩

-- Four positions per initializer before the final Series, sixteen per
-- enclosing sibling after useX. The empty list reuses the reviewed spans.
def stop (n : Nat) := 181 + 16*n
def site (n : Nat) := stop n + 4
def choiceAt (lo n : Nat) (inner : List SStmt × SExpr) (sp : Span) :=
  branchX inner.1 inner.2 ⟨lo,stop n⟩ (site n) sp

def arms (n : Nat) (w : Writes) : Writes :=
  ⟨returned (site n) ++ w.types,xNames (site n) ++ w.names⟩

def body (lo : Nat) (ss : List SStmt) : List Int → List SStmt × SExpr
  | [] => (ss,useX)
  | q :: qs =>
    ([shadow lo q],choiceAt (lo+4) qs.length (body (lo+4) ss qs) ⟨lo+3,site qs.length+11⟩)

def marks (lo : Nat) (w : Writes) : List Int → Writes
  | [] => w
  | _ :: qs => (shiftWrites lo).thenWrite (arms qs.length (marks (lo+4) w qs))

def tail (qs : List Int) (ss : List SStmt) :=
  choiceAt 143 qs.length (body 143 ss qs) ⟨142,230⟩

def modelFor (req : InputFile) (qs : List Int) (ss : List SStmt) := graphAt req [lexicalLet] (tail qs ss)
def model (qs : List Int) (ss : List SStmt) := modelFor .demo qs ss

def writes (qs : List Int) (w : Writes) :=
  arms qs.length (marks 143 w qs)

theorem base (ss : List SStmt) : model [] ss = lexicalGraph ss := rfl

open IntLet (inScope)
open Mixed (write)

/-- Checked block execution and the corresponding translation derivation
at the three remaining budgets. No assumptions about the child's output. -/
structure Layer (m d k : Nat) (b : List SStmt × SExpr) (w : Writes) : Prop where
  run : ∀ {s h id st} (p : Span), Recording.Slots s h id st w.types →
    Nested.Available ["x"] [] st →
    (Check.stepBlockAt (m+29) (.mk b.1 b.2 p) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    Preservation.Body id "n" cx Δ d k b.1 b.2

theorem shift_tree (lo : Nat) (q : Int) : ∃ flat, Operand (shift lo q) (shiftWrites lo) flat 2 := by
  let old : LocalRef := ⟨Witness.ident "x" (lo+1),⟨lo+1,lo+2⟩,⟨lo+1,lo+2⟩⟩
  exact ⟨_,.pair _ (.inl rfl) rfl (.use old) (.lit q ⟨lo+2,lo+3⟩)⟩

open _root_.Surface.Check in
theorem Layer.push {m d k lo n b w} (inner : Layer m (d+1) (k+6) b w)
    (q : Int) (room : lo+3 ≤ 233) (lower : 143 ≤ lo) :
    Layer (m+3) (d+3) (k+12)
      ([shadow lo q],choiceAt (lo+4) n b ⟨lo+3,site n+11⟩)
      ((shiftWrites lo).thenWrite (arms n w)) := by
  constructor
  · intro s h id st p a live
    obtain ⟨_,tree⟩ := shift_tree lo q
    obtain ⟨before,after⟩ := Recording.Slots.split (ps := (shiftWrites lo).types)
      (qs := (arms n w).types) a
    have first : (stepStmtAt (m+31) (shadow lo q)).run (inScope [] st) =
        .ok ((),inScope [("x",.int,.none)]
          (write id (headerKey h) st (shiftWrites lo).types (shiftWrites lo).names)) :=
      Recording.bind_local (Witness.ident "x" lo) _ _ _ [] (m+27) tree before
        (by intro u mem; obtain rfl := List.mem_singleton.mp mem; exact live "x" (.head _)) (by omega)
    have next := after.afterNames (shiftWrites lo).names
    rw [Mixed.commute] at next
    have last := Recording.branch_run (d := m) (ss := b.1) (e := b.2) (lo := site n)
      (sp := ⟨lo+3,site n+11⟩) (p := ⟨lo+4,stop n⟩) (ps := w.types) (xs := w.names)
      (fun slot vis => inner.run _ slot vis) (next.withFrame [("x",.int,.none)]) (by
        intro x mem
        obtain rfl := List.mem_singleton.mp mem
        rfl)
    rw [Recording.write_scope] at last
    simp only [Writes.thenWrite]
    rw [Mixed.write_append,stepBlockAt,arm_scope]
    unfold inScope at first last
    simp only [choiceAt,List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_pure,first,
      Recording.ok_bind,pure_bind,last]
    rfl
  · intro id cx Δ visible fn hits disp names
    simp only [Writes.thenWrite] at hits names
    obtain ⟨both,_⟩ := List.forall_mem_append.mp hits
    obtain ⟨outer,uses⟩ := List.forall_mem_append.mp names
    obtain ⟨bound,typed⟩ := visible "x" rfl
    have name : one (Witness.path "x" lo) = some "x" := by simp [one,Witness.path,Witness.ident,short]; rfl
    have dst : cx.name "x" ≠ "self" := by simp [Cx.name,fn]
    have left := disp ⟨lo+1,lo+2⟩ (by unfold Syntax.Inside; dsimp; omega)
    have right := disp ⟨lo+2,lo+3⟩ (by unfold Syntax.Inside; dsimp; omega)
    have pushed := (show Visible [] cx Δ from by simp [Visible]).push "x"
    refine .bind (Witness.ident "x" lo) _ _ _ name (by change "x" ≠ "self"; decide) dst
      (.op _ true (.read (Witness.ident "x" (lo+1)) (uses _ (.head _)) bound typed)
        (.lit q right) left right) ?_
    exact branch_form (ss := b.1) (e := b.2) (d := d) (k := k) (ps := w.types)
      (xs := w.names) (lo := site n) (p := ⟨lo+4,stop n⟩) (sp := ⟨lo+3,site n+11⟩)
      pushed both outer (fun h u => inner.form pushed fn h disp u)

private theorem combine {x y out : Span} {u v : Writes}
    (left : Fits x u) (right : Fits y v)
    (a : Syntax.Inside out x) (b : Syntax.Inside out y) (sep : x.hi ≤ y.lo) :
    Fits out (u.thenWrite v) :=
  ⟨(Mixed.join .number left.1 right.1 a b sep).2,(Mixed.local_join a b sep left.2 right.2).1⟩

theorem arms_fit {lo n w hi} (fit : Fits ⟨lo,stop n⟩ w) (l : lo ≤ 168)
    (r : site n + 10 ≤ hi) : Fits ⟨lo,hi⟩ (arms n w) := by
  have right : Fits ⟨site n,site n+10⟩ ⟨returned (site n),xNames (site n)⟩ := by
    constructor <;> constructor <;> simp [returned,xNames,Syntax.Inside,Mixed.Distinct,Span.mk.injEq]
  exact combine fit right (by simp [Syntax.Inside,site,stop] at *; omega)
    (by simp [Syntax.Inside,site,stop] at *; omega) (by simp [site])

theorem push_fit {lo n w} (fit : Fits ⟨lo+4,stop n⟩ w) (l : lo+4 ≤ 168) :
    Fits ⟨lo,stop (n+1)⟩ ((shiftWrites lo).thenWrite (arms n w)) := by
  have left : Fits ⟨lo,lo+4⟩ (shiftWrites lo) := by
    constructor <;> constructor <;> simp [shiftWrites,Syntax.Inside,Mixed.Distinct,Span.mk.injEq]
  have right := arms_fit (hi := site n + 10) fit l (by omega)
  exact combine left right (by simp [Syntax.Inside,stop]; omega)
    (by simp [Syntax.Inside,site,stop]; omega) (Nat.le_refl _)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.Levels
