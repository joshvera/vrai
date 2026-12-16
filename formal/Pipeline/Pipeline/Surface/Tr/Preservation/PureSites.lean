import Pipeline.Surface.Tr.Preservation.BlockAt
import Pipeline.Surface.Tr.Preservation.PureOperand

/-! # Experimental #249, placement of the initializer and all three returns

The outer choice still occupies [142,230). Each record uses the same
ten-byte template. Derive the space between successive returns from
the independent syntax walk, including the space available for the test.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open _root_.Surface ChoiceList LocalTail

def bindSite (x : Nat) (stmt : Span) (v : SExpr) : SStmt :=
  .let_ (.mk (.path (Witness.path "x" x)) ⟨x,x+1⟩) none v stmt

structure ActionSites where
  binder : Nat
  stmt : Span
  base : Span
  field : Nat
  projection : Span
  one : Span
  inner : Span
  offset : Span
  total : Span
  first : Nat
  arm : Span
  test : GuardSites
  restored : Nat
  last : Nat

namespace ActionSites

def original (g : GuardSites) : ActionSites :=
  ⟨122,⟨118,142⟩,⟨128,132⟩,133,⟨128,134⟩,⟨137,138⟩,⟨128,138⟩,⟨141,142⟩,
   ⟨128,142⟩,143,⟨153,197⟩,g,185,198⟩

variable (p : ActionSites)

def part : SExpr :=
  .mk (.binary .add (.mk (.field (.mk .selfValue p.base) (Witness.ident "n" p.field)) p.projection)
    (.mk (.int 1) p.one)) p.inner

def init (c : Int) : SExpr := .mk (.binary .add p.part (.mk (.int c) p.offset)) p.total

def binding (c : Int) := bindSite p.binder p.stmt (p.init c)

def arms (q b : Int) := [result p.first 1,
  blockAt p.arm ([.require (p.test.condition q b) p.test.req],readX p.restored),readX p.last]

def model (c q b : Int) (req : InputFile := .demo) :=
  graphAt req [p.binding c] (choiceOf (p.arms q b))

def flat : TypeWrites :=
  [(p.offset,.number),(p.one,.number),(p.projection,.number),(p.base,.state)]

def totals : TypeWrites := (p.total,.number) :: p.flat

def writes : Writes :=
  (⟨returned p.first,[]⟩ : Writes).thenWrite
    ((p.test.marks.thenWrite (localResult p.restored)).thenWrite (localResult p.last))

theorem shape (c : Int) : ArithOperand (p.init c) p.totals p.flat [] 4 :=
  .more _ (.inl rfl) rfl (.pair _ (.inl rfl) rfl (.field .receiver _ _ _) (.lit 1 _)) (.lit c _)

structure Placed (c q b : Int) : Prop where
  start : Syntax.Located ⟨89,142⟩ (p.init c)
  left : 143 ≤ p.first
  before : p.first + 10 ≤ p.arm.lo
  condition : Syntax.Located ⟨p.arm.lo,p.restored⟩ (p.test.condition q b)
  within : p.restored + 10 < p.arm.hi
  next : p.arm.hi ≤ p.last
  right : p.last + 10 < 230

variable {p} {c q b : Int}

theorem placed {req : InputFile} {src} (v : Valid (p.model c q b req) req.key src) : p.Placed c q b := by
  obtain ⟨_,sub,seq,_⟩ := BlockAt.placed (b := ⟨112,233⟩) (ss := [p.binding c])
    (e := choiceOf (p.arms q b)) (template v).2.1
  unfold binding bindSite init at seq
  obtain ⟨start,r,_,sep,tail⟩ := seq.cons
  have root := tail.nil
  have stop : p.total.hi ≤ 142 := Nat.le_trans sep root.span.1
  have contained := sub.trans start.span
  obtain ⟨d,u,visit,inside⟩ := start.tight
  have ranges := choice_ranges (p := ⟨142,230⟩) (es := p.arms q b) root
  obtain ⟨_,first,_,mid⟩ := ranges.cons
  obtain ⟨loc,arm,_,endAt⟩ := mid.cons
  obtain ⟨_,last,strict,_⟩ := endAt.cons
  have test := (prefix_sites (p := p.arm) (ss := [.require (p.test.condition q b) p.test.req])
    (e := readX p.restored) loc).check.1
  refine ⟨⟨d,u,visit,Nat.le_trans contained.1 inside.1,inside.2.1,?_⟩,first.1,arm.1,test,block_room loc,last.1,strict⟩
  exact Nat.le_trans inside.2.2 stop

theorem Placed.room (a : p.Placed c q b) : Syntax.Inside ⟨89,233⟩ ⟨p.arm.lo,p.restored⟩ := by
  have lo := a.left
  have mid := a.before
  have bound := a.within
  have next := a.next
  have hi := a.right
  have test := Mixed.within a.condition
  simp only [Syntax.Inside] at test ⊢
  omega

theorem Placed.ranges (a : p.Placed c q b) :
    Fits ⟨89,233⟩ ⟨p.writes.types ++ p.totals,p.writes.names⟩ := by
  have start : Fits ⟨89,142⟩ ⟨p.totals,[]⟩ :=
    Sequential.widen ⟨(Mixed.operand_positions (p.shape c) a.start).1,by simp [Mixed.LocalRange]⟩
      a.start.span
  have first : Fits ⟨p.first,p.first+10⟩ ⟨returned p.first,[]⟩ :=
    ⟨(localResult_fit p.first).1,by simp [Mixed.LocalRange]⟩
  have lo := a.left
  have mid := a.before
  have bound := a.within
  have next := a.next
  have hi := a.right
  have room := a.room
  simp only [Syntax.Inside] at room
  have combine := (p.test.fits a.condition).concat (localResult_fit p.restored) (outer := p.arm)
    (by simp only [Syntax.Inside]; omega) (by simp only [Syntax.Inside]; omega) (Nat.le_refl _)
  have both := combine.concat (localResult_fit p.last) (outer := ⟨p.arm.lo,230⟩)
    (by simp only [Syntax.Inside]; omega) (by simp only [Syntax.Inside]; omega) next
  have all := first.concat both (outer := ⟨143,230⟩)
    (by simp only [Syntax.Inside]; omega) (by simp only [Syntax.Inside]; omega) mid
  exact start.concat all (outer := ⟨89,233⟩)
    (by unfold Syntax.Inside; decide) (by unfold Syntax.Inside; decide) (by decide)

end ActionSites
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
