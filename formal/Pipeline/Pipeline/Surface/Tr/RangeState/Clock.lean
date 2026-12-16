import Pipeline.Surface.Tr.RangeState.Model

/-! The two direct models in specs/hour_clock.spock. Reconstruct their
declarations in place, keeping the other methods and the live model. -/

namespace Pipeline.Surface.Tr.RangeState.Clock
open _root_.Surface TypedTLA

def bounds : Bounds := ⟨"State","hr",1,12,⟨375,376⟩,⟨379,381⟩⟩

def init : InitSites :=
  ⟨⟨440,442⟩,⟨446,447⟩,⟨450,452⟩,⟨446,452⟩,⟨440,452⟩,⟨467,472⟩,
   ⟨475,477⟩,⟨467,479⟩,⟨453,489⟩,⟨436,489⟩⟩

def next : Tick :=
  ⟨⟨538,543⟩,⟨546,548⟩,⟨538,595⟩,⟨⟨553,557⟩,⟨558,560⟩,⟨553,560⟩⟩,⟨564,566⟩,⟨553,566⟩,
   ⟨⟨569,573⟩,⟨574,576⟩,⟨569,576⟩⟩,⟨579,580⟩,⟨569,580⟩,⟨567,582⟩,⟨590,591⟩,⟨588,593⟩,⟨550,593⟩⟩

def prop : Property :=
  ⟨⟨ident "hc_nxt2" ⟨866,873⟩,⟨896,900⟩,⟨901,944⟩,⟨863,944⟩⟩,⟨874,878⟩,
   ⟨880,884⟩,⟨886,891⟩,⟨880,891⟩,
   ⟨"next",⟨⟨911,915⟩,⟨916,918⟩,⟨911,918⟩⟩,⟨⟨922,926⟩,⟨927,929⟩,⟨922,929⟩⟩,
    ⟨932,934⟩,⟨922,934⟩,⟨937,938⟩,⟨922,938⟩,⟨911,938⟩⟩,
   ⟨⟨1588,1593⟩,⟨1595,1602⟩,⟨1588,1602⟩,⟨1569,1584⟩,⟨1569,1604⟩⟩,⟨1587,1603⟩⟩

def hc : Plan :=
  ⟨bounds,⟨ident "init" ⟨410,414⟩,⟨420,425⟩,⟨426,495⟩,⟨403,495⟩⟩,init,
   ⟨ident "next" ⟨508,512⟩,⟨522,527⟩,⟨528,601⟩,⟨501,601⟩⟩,⟨513,517⟩,next,
   ⟨⟨1406,1411⟩,⟨1413,1417⟩,⟨1406,1417⟩,⟨1399,1403⟩,⟨1399,1418⟩⟩,
   ⟨⟨1430,1435⟩,⟨1437,1441⟩,⟨1430,1441⟩,⟨1423,1427⟩,⟨1423,1442⟩⟩,none⟩

def hc2 : Plan :=
  { hc with
    edge := some prop,
    firstRef := ⟨⟨1528,1533⟩,⟨1535,1539⟩,⟨1528,1539⟩,⟨1521,1525⟩,⟨1521,1540⟩⟩,
    nextRef := ⟨⟨1552,1557⟩,⟨1559,1563⟩,⟨1552,1563⟩,⟨1545,1549⟩,⟨1545,1564⟩⟩ }

structure Rest where
  other : SFn
  methods : List SFn
  live : ModelItem
  lowered : List (String × Option String)

def methods (r : Rest) : ImplItem :=
  { ty := ident "State" ⟨391,396⟩, typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [], span := ⟨386,1382⟩,
    items := hc.initFn :: hc.nextFn :: r.other :: prop.fn bounds :: r.methods }

def file (r : Rest) : SourceFile :=
  ⟨"specs/hour_clock.spock",some "hour_clock",⟨[
    .struct (hc.schema ⟨359,364⟩ ⟨371,373⟩ ⟨375,381⟩ ⟨371,381⟩ ⟨352,384⟩),
    .impl (methods r),
    .model ⟨ident "hc" ⟨1390,1392⟩,none,hc.entries,⟨1384,1444⟩⟩,
    .model ⟨ident "hc2" ⟨1511,1514⟩,none,hc2.entries,⟨1505,1606⟩⟩,
    .model r.live]⟩⟩

def graph (r : Rest) : _root_.Surface.Graph :=
  ⟨(file r).path,"specs",["hc","hc2","live"],r.lowered,[file r]⟩

variable {r : Rest} {st : Check.St}

theorem admitHc (run : Check.checkModel (graph r) "hc" true = .ok st) (tables : Tables hc st 0) :
    ∃ t, Exact (graph r) "hc" st hc t := by
  refine complete ?_ run tables
  refine ⟨.head _,file r,rfl,⟨⟨1390,1392⟩,⟨1384,1444⟩,.tail _ (.tail _ (.head _))⟩,
    ⟨⟨359,364⟩,⟨371,373⟩,⟨375,381⟩,⟨371,381⟩,⟨352,384⟩,.head _⟩,
    methods r,.tail _ (.head _),rfl,.head _,.tail _ (.head _),?_⟩
  intro e h
  cases h

theorem admitHc2 (run : Check.checkModel (graph r) "hc2" true = .ok st) (tables : Tables hc2 st 0) :
    ∃ t, Exact (graph r) "hc2" st hc2 t := by
  refine complete ?_ run tables
  refine ⟨.tail _ (.head _),file r,rfl,
    ⟨⟨1511,1514⟩,⟨1505,1606⟩,.tail _ (.tail _ (.tail _ (.head _)))⟩,
    ⟨⟨359,364⟩,⟨371,373⟩,⟨375,381⟩,⟨371,381⟩,⟨352,384⟩,.head _⟩,
    methods r,.tail _ (.head _),rfl,.head _,.tail _ (.head _),?_⟩
  intro e h
  change some prop = some e at h
  cases h
  exact .tail _ (.tail _ (.tail _ (.head _)))

/-- Keep the property name, change just the final addend from 1 to 2. -/
theorem rejectPlusTwo {t : TFull} (changed : t.model.M.stepProps =
    [.eq (.var "next") (.add (.mod (.var "self") (.intLit 12)) (.intLit 2))]) :
    ¬Kept hc2 t := by
  apply rejectChanged
  rw [changed]
  change _ ≠ [TypedTLA.Expr.eq (.var "next") (.add (.mod (.var "self") (.intLit 12)) (.intLit 1))]
  simp

end Pipeline.Surface.Tr.RangeState.Clock
