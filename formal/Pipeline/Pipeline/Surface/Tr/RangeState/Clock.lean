import Pipeline.Surface.Tr.RangeState.Model

/-! The two direct models in specs/hour_clock.spock. Reconstruct their
declarations in place, keeping the other methods and the live model. -/

namespace Pipeline.Surface.Tr.RangeState.Clock
open _root_.Surface TypedTLA

def bounds : Bounds := ⟨"State","hr",1,12,⟨375,376⟩,⟨379,381⟩⟩

def init : InitSites :=
  ⟨⟨440,442⟩,⟨446,447⟩,⟨450,452⟩,⟨446,452⟩,⟨440,452⟩,⟨455,460⟩,
   ⟨463,465⟩,⟨455,467⟩,⟨453,469⟩,⟨436,469⟩⟩

def next : Tick :=
  ⟨⟨518,523⟩,⟨526,528⟩,⟨518,575⟩,⟨⟨533,537⟩,⟨538,540⟩,⟨533,540⟩⟩,⟨544,546⟩,⟨533,546⟩,
   ⟨⟨549,553⟩,⟨554,556⟩,⟨549,556⟩⟩,⟨559,560⟩,⟨549,560⟩,⟨547,562⟩,⟨570,571⟩,⟨568,573⟩,⟨530,573⟩⟩

def prop : Property :=
  ⟨⟨ident "hc_nxt2" ⟨846,853⟩,⟨876,880⟩,⟨881,924⟩,⟨843,924⟩⟩,⟨854,858⟩,
   ⟨860,864⟩,⟨866,871⟩,⟨860,871⟩,
   ⟨"next",⟨⟨891,895⟩,⟨896,898⟩,⟨891,898⟩⟩,⟨⟨902,906⟩,⟨907,909⟩,⟨902,909⟩⟩,
    ⟨912,914⟩,⟨902,914⟩,⟨917,918⟩,⟨902,918⟩,⟨891,918⟩⟩,
   ⟨⟨1536,1541⟩,⟨1543,1550⟩,⟨1536,1550⟩,⟨1517,1532⟩,⟨1517,1552⟩⟩,⟨1535,1551⟩⟩

def hc : Plan :=
  ⟨bounds,⟨ident "init" ⟨410,414⟩,⟨420,425⟩,⟨426,475⟩,⟨403,475⟩⟩,init,
   ⟨ident "next" ⟨488,492⟩,⟨502,507⟩,⟨508,581⟩,⟨481,581⟩⟩,⟨493,497⟩,next,
   ⟨⟨1354,1359⟩,⟨1361,1365⟩,⟨1354,1365⟩,⟨1347,1351⟩,⟨1347,1366⟩⟩,
   ⟨⟨1378,1383⟩,⟨1385,1389⟩,⟨1378,1389⟩,⟨1371,1375⟩,⟨1371,1390⟩⟩,none⟩

def hc2 : Plan :=
  { hc with
    edge := some prop,
    firstRef := ⟨⟨1476,1481⟩,⟨1483,1487⟩,⟨1476,1487⟩,⟨1469,1473⟩,⟨1469,1488⟩⟩,
    nextRef := ⟨⟨1500,1505⟩,⟨1507,1511⟩,⟨1500,1511⟩,⟨1493,1497⟩,⟨1493,1512⟩⟩ }

structure Rest where
  other : SFn
  methods : List SFn
  live : ModelItem
  lowered : List (String × Option String)

def methods (r : Rest) : ImplItem :=
  { ty := ident "State" ⟨391,396⟩, typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [], span := ⟨386,1330⟩,
    items := hc.initFn :: hc.nextFn :: r.other :: prop.fn bounds :: r.methods }

def file (r : Rest) : SourceFile :=
  ⟨"specs/hour_clock.spock",some "hour_clock",⟨[
    .struct (hc.schema ⟨359,364⟩ ⟨371,373⟩ ⟨375,381⟩ ⟨371,381⟩ ⟨352,384⟩),
    .impl (methods r),
    .model ⟨ident "hc" ⟨1338,1340⟩,none,hc.entries,⟨1332,1392⟩⟩,
    .model ⟨ident "hc2" ⟨1459,1462⟩,none,hc2.entries,⟨1453,1554⟩⟩,
    .model r.live]⟩⟩

def graph (r : Rest) : _root_.Surface.Graph :=
  ⟨(file r).path,"specs",["hc","hc2","live"],r.lowered,[file r]⟩

variable {r : Rest} {st : Check.St}

theorem admitHc (run : Check.checkModel (graph r) "hc" true = .ok st) (tables : Tables hc st 0) :
    ∃ t, Exact (graph r) "hc" st hc t := by
  refine complete ?_ run tables
  refine ⟨.head _,file r,rfl,⟨⟨1338,1340⟩,⟨1332,1392⟩,.tail _ (.tail _ (.head _))⟩,
    ⟨⟨359,364⟩,⟨371,373⟩,⟨375,381⟩,⟨371,381⟩,⟨352,384⟩,.head _⟩,
    methods r,.tail _ (.head _),rfl,.head _,.tail _ (.head _),?_⟩
  intro e h
  cases h

theorem admitHc2 (run : Check.checkModel (graph r) "hc2" true = .ok st) (tables : Tables hc2 st 0) :
    ∃ t, Exact (graph r) "hc2" st hc2 t := by
  refine complete ?_ run tables
  refine ⟨.tail _ (.head _),file r,rfl,
    ⟨⟨1459,1462⟩,⟨1453,1554⟩,.tail _ (.tail _ (.tail _ (.head _)))⟩,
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
