import Pipeline.Surface.Tr.Preservation.PureRecord

/-! # Experimental #249, separate all returns using the source walk -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open _root_.Surface ChoiceList LocalTail

structure Returns where
  first : RecordSite
  literal : Span
  middle : RecordSite
  restored : Nat
  last : RecordSite
  sibling : Nat

namespace Returns

def standard (p : ActionSites) : Returns :=
  ⟨.standard p.first,⟨p.first+7,p.first+8⟩,.standard p.restored,p.restored+7,
    .standard p.last,p.last+7⟩

variable (r : Returns) (p : ActionSites)

def arms (q b : Int) := [r.first.literal p.first r.literal,
  blockAt p.arm ([.require (p.test.condition q b) p.test.req],r.middle.read p.restored r.restored),
  r.last.read p.last r.sibling]

def model (c q b : Int) := graph [p.binding c] (choiceOf (r.arms p q b))

def writes : Writes :=
  (⟨r.first.types p.first r.literal,[]⟩ : Writes).thenWrite
    ((p.test.marks.thenWrite (r.middle.localWrites p.restored r.restored)).thenWrite
      (r.last.localWrites p.last r.sibling))

structure Placed (c q b : Int) : Prop where
  start : Syntax.Located ⟨89,142⟩ (p.init c)
  left : 143 ≤ p.first
  first : r.first.Room p.first r.literal
  before : r.first.hi ≤ p.arm.lo
  condition : Syntax.Located ⟨p.arm.lo,p.restored⟩ (p.test.condition q b)
  middle : r.middle.Room p.restored ⟨r.restored,r.restored+1⟩
  within : r.middle.hi < p.arm.hi
  next : p.arm.hi ≤ p.last
  last : r.last.Room p.last ⟨r.sibling,r.sibling+1⟩
  right : r.last.hi < 230

variable {r p} {c q b : Int}

theorem fixed (a : p.Placed c q b) : (standard p).Placed p c q b :=
  ⟨a.start,a.left,RecordSite.standard_room _,a.before,a.condition,
    RecordSite.standard_room _,a.within,a.next,RecordSite.standard_room _,a.right⟩

theorem placed {src} (v : Valid (r.model p c q b) "demo" src) : r.Placed p c q b := by
  obtain ⟨_,sub,seq,_⟩ := BlockAt.placed (b := ⟨112,233⟩) (ss := [p.binding c])
    (e := choiceOf (r.arms p q b)) v.2.1
  unfold ActionSites.binding bindSite ActionSites.init at seq
  obtain ⟨start,region,_,sep,tail⟩ := seq.cons
  have root := tail.nil
  have stop : p.total.hi ≤ 142 := Nat.le_trans sep root.span.1
  have contained := sub.trans start.span
  obtain ⟨d,u,visit,inside⟩ := start.tight
  have ranges := choice_ranges (p := ⟨142,230⟩) (es := r.arms p q b) root
  obtain ⟨one,first,_,mid⟩ := ranges.cons
  obtain ⟨loc,arm,_,endAt⟩ := mid.cons
  obtain ⟨three,last,strict,_⟩ := endAt.cons
  have test := (prefix_sites (p := p.arm) (ss := [.require (p.test.condition q b) p.test.req])
    (e := r.middle.read p.restored r.restored) loc).check.1
  refine ⟨⟨d,u,visit,Nat.le_trans contained.1 inside.1,inside.2.1,?_⟩,first.1,
    RecordSite.room one,arm.1,test,RecordSite.room loc.tight.group,block_room loc,last.1,
    RecordSite.room three,strict⟩
  exact Nat.le_trans inside.2.2 stop

theorem Placed.room (a : r.Placed p c q b) : Syntax.Inside ⟨89,233⟩ ⟨p.arm.lo,p.restored⟩ := by
  have w₁ := a.first.width
  have w₂ := a.middle.width
  have w₃ := a.last.width
  have lo := a.left
  have mid := a.before
  have bound := a.within
  have next := a.next
  have hi := a.right
  have test := Mixed.within a.condition
  simp only [Syntax.Inside] at test ⊢
  omega

theorem Placed.ranges (a : r.Placed p c q b) :
    Fits ⟨89,233⟩ ⟨(r.writes p).types ++ p.totals,(r.writes p).names⟩ := by
  have start : Fits ⟨89,142⟩ ⟨p.totals,[]⟩ :=
    Sequential.widen ⟨(Mixed.operand_positions (p.shape c) a.start).1,by simp [Mixed.LocalRange]⟩
      a.start.span
  have first : Fits ⟨p.first,r.first.hi⟩ ⟨r.first.types p.first r.literal,[]⟩ :=
    ⟨a.first.range,by simp [Mixed.LocalRange]⟩
  have w₁ := a.first.width
  have w₂ := a.middle.width
  have w₃ := a.last.width
  have lo := a.left
  have mid := a.before
  have bound := a.within
  have next := a.next
  have hi := a.right
  have room := a.room
  simp only [Syntax.Inside] at room
  have combine := (p.test.fits a.condition).concat a.middle.local_fit (outer := p.arm)
    (by simp only [Syntax.Inside]; omega) (by simp only [Syntax.Inside]; omega) (Nat.le_refl _)
  have both := combine.concat a.last.local_fit (outer := ⟨p.arm.lo,230⟩)
    (by simp only [Syntax.Inside]; omega) (by simp only [Syntax.Inside]; omega) next
  have all := first.concat both (outer := ⟨143,230⟩)
    (by simp only [Syntax.Inside]; omega) (by simp only [Syntax.Inside]; omega) mid
  exact start.concat all (outer := ⟨89,233⟩)
    (by unfold Syntax.Inside; decide) (by unfold Syntax.Inside; decide) (by decide)

end Returns
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
