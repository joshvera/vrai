import Pipeline.Surface.Tr.RangeState.Clock

/-! F0019 / #248. The remaining hour_clock model in the same parser graph.
Keep both closures and the helper, including their source positions. -/

namespace Pipeline.Surface.Tr.LiveClock
open _root_.Surface TypedTLA RangeState RangeState.Clock
open Fragment.Preservation.Domains (Interval)

def plan : Plan :=
  { hc with
    firstRef := ⟨⟨1680,1685⟩,⟨1687,1691⟩,⟨1680,1691⟩,⟨1673,1677⟩,⟨1673,1692⟩⟩
    nextRef := ⟨⟨1704,1709⟩,⟨1711,1715⟩,⟨1704,1715⟩,⟨1697,1701⟩,⟨1697,1716⟩⟩ }

def varRef (x : String) (s : Span) : SExpr := .mk (.path (path x s)) s
def unaryCall (op : String) (s outer : Span) (arg : SExpr) : SExpr :=
  .mk (.call (varRef op s) [.mk none arg]) outer
def braced (s : Span) (e : SExpr) : SExpr := .mk (.block (.mk [] e s)) s

def helperRhs : Tick :=
  { Clock.next with
    test := ⟨⟨733,737⟩,⟨738,740⟩,⟨733,740⟩⟩, limit := ⟨744,746⟩, cond := ⟨733,746⟩
    value := ⟨⟨749,753⟩,⟨754,756⟩,⟨749,756⟩⟩, one := ⟨759,760⟩, add := ⟨749,760⟩
    yes := ⟨747,762⟩, reset := ⟨770,771⟩, no := ⟨768,773⟩, ite := ⟨730,773⟩ }

def lhs : Site := ⟨⟨719,723⟩,⟨724,726⟩,⟨719,726⟩⟩
def helperBody := bin .eq (lhs.after bounds "next") (helperRhs.body bounds) ⟨719,773⟩
def helper : SFn :=
  ⟨false,.fn,ident "hc_nxt" ⟨675,681⟩,some ⟨.move,⟨682,686⟩⟩,
   [.mk (ident "next" ⟨688,692⟩) (named "State" ⟨694,699⟩) ⟨688,699⟩],
   named "Bool" ⟨704,708⟩,.mk [] helperBody ⟨709,779⟩,⟨672,779⟩,[]⟩

def recv := varRef "s" ⟨1124,1125⟩
def arg := varRef "next" ⟨1133,1137⟩
def invoke : SExpr :=
  .mk (.method recv (ident "hc_nxt" ⟨1126,1132⟩) [.mk none arg]) ⟨1124,1138⟩
def later : Site := ⟨⟨1142,1146⟩,⟨1147,1149⟩,⟨1142,1149⟩⟩
def earlier : Site := ⟨⟨1153,1154⟩,⟨1155,1157⟩,⟨1153,1157⟩⟩
def changed := bin .ne (later.after bounds "next") (earlier.after bounds "s") ⟨1142,1157⟩
def stepBody := braced ⟨1122,1159⟩ (bin .and invoke changed ⟨1124,1157⟩)
def stepFormula := unaryCall "always" ⟨1078,1084⟩ ⟨1078,1161⟩
  (unaryCall "eventually" ⟨1085,1095⟩ ⟨1085,1160⟩ (.mk (.closure
    [.mk (ident "s" ⟨1099,1100⟩) (named "State" ⟨1102,1107⟩) ⟨1099,1107⟩,
     .mk (ident "next" ⟨1109,1113⟩) (named "State" ⟨1115,1120⟩) ⟨1109,1120⟩]
      stepBody) ⟨1096,1159⟩))
def alwaysTick : SFn :=
  ⟨false,.fn,ident "always_tick" ⟨1042,1053⟩,none,[],named "Temporal" ⟨1059,1067⟩,
   .mk [] stepFormula ⟨1068,1167⟩,⟨1039,1167⟩,[]⟩

def hours : Interval :=
  ⟨ident "n" ⟨1292,1293⟩,⟨1292,1293⟩,⟨1292,1293⟩,.lit 1 ⟨1297,1298⟩,.lit 12 ⟨1301,1303⟩,
   true,⟨1297,1303⟩,⟨1292,1303⟩⟩
def hour : Site := ⟨⟨1351,1352⟩,⟨1353,1355⟩,⟨1351,1355⟩⟩
def atHour := bin .eq (hour.after bounds "s") (varRef "n" ⟨1359,1360⟩) ⟨1351,1360⟩
def stateBody := braced ⟨1349,1362⟩ atHour
def stateFormula := unaryCall "always" ⟨1318,1324⟩ ⟨1318,1364⟩
  (unaryCall "eventually" ⟨1325,1335⟩ ⟨1325,1363⟩ (.mk (.closure
    [.mk (ident "s" ⟨1339,1340⟩) (named "State" ⟨1342,1347⟩) ⟨1339,1347⟩]
      stateBody) ⟨1336,1362⟩))
def quantified (i : Interval) : SExpr :=
  .mk (.quant .all [i.binder] (.mk [] stateFormula ⟨1304,1374⟩)) ⟨1288,1374⟩
def allTimes : SFn :=
  ⟨false,.fn,ident "all_times" ⟨1254,1263⟩,none,[],named "Temporal" ⟨1269,1277⟩,
   .mk [] (quantified hours) ⟨1278,1380⟩,⟨1251,1380⟩,[]⟩

def fairRef : Ref := ⟨⟨1745,1750⟩,⟨1752,1756⟩,⟨1745,1756⟩,⟨1721,1729⟩,⟨1721,1759⟩⟩
def fairList (op : String) : SExpr :=
  .mk (.seq [unaryCall op ⟨1733,1744⟩ ⟨1733,1757⟩ (fairRef.expr bounds plan.nextFn)]) ⟨1732,1758⟩
def tickRef : Ref := ⟨⟨1787,1792⟩,⟨1794,1805⟩,⟨1787,1805⟩,⟨1764,1774⟩,⟨1764,1839⟩⟩
def timesRef : Ref := { tickRef with owner := ⟨1815,1820⟩, member := ⟨1822,1831⟩, ref := ⟨1815,1831⟩ }
def requests : SExpr :=
  .mk (.seq [tickRef.expr bounds alwaysTick,timesRef.expr bounds allTimes]) ⟨1777,1838⟩
def entries (op : String) : List _root_.Surface.ModelEntry := plan.entries ++
  [.set (ident "fairness" fairRef.key) (fairList op) fairRef.entry,
   .set (ident "properties" tickRef.key) requests tickRef.entry]

def source (lowered : List (String × Option String)) : _root_.Surface.Graph :=
  graph ⟨helper,[alwaysTick,allTimes],
    ⟨ident "live" ⟨1662,1666⟩,none,entries "weakly_fair",⟨1656,1841⟩⟩,lowered⟩

end Pipeline.Surface.Tr.LiveClock
