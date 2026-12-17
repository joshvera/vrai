import Pipeline.Surface.Tr.Whole.Paired.Tables
import Pipeline.Surface.Tr.Whole.Lock.Source

/-! Peterson's methods and helpers in unit 0, Lock in unit 1. Reuse the
Lock source declarations. The two similarly named Pc types have distinct
constructor sets and distinct type IDs. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Paired
open _root_.Surface TypedTLA
open Witness (ident path ty)

namespace Peterson
def src_other : SFn :=
  ⟨false,.fn,ident "other" 385,none,[.mk (ident "p" 391) (ty "Int" 394) ⟨391,397⟩],ty "Int" 402,
    .mk []
      (.mk (.if_ (.mk (.binary .eq (varAtSite "p" 415) (.mk (.int 1) ⟨420,421⟩)) ⟨415,421⟩) (.mk []
      (.mk (.int 2) ⟨424,425⟩) ⟨422,427⟩) (some (.mk (.block (.mk []
      (.mk (.int 1) ⟨435,436⟩) ⟨433,438⟩)) ⟨433,438⟩))) ⟨412,438⟩) ⟨406,440⟩,⟨382,440⟩,[]⟩

def src_init : SFn :=
  ⟨false,.action,ident "init" 466,none,[],ty "State" 476,
    .mk []
      (.mk (.struct ⟨[ident "State" 492],⟨492,497⟩⟩ []
        [(ident "pc" 500,some (.mk (.mapOf (varAtSite "p" 506) (varAtSite "A0" 511) [.mk (.mk
          (.path ⟨[ident "p" 518],⟨518,519⟩⟩) ⟨518,519⟩) (.type (ty "Proc" 521)) ⟨518,525⟩])
          ⟨504,527⟩)),
         (ident "c" 529,some (.mk (.mapOf (varAtSite "p" 534) (.mk (.bool false) ⟨539,544⟩) [.mk
          (.mk (.path ⟨[ident "p" 549],⟨549,550⟩⟩) ⟨549,550⟩) (.type (ty "Proc" 552)) ⟨549,556⟩])
          ⟨532,558⟩)),
         (ident "turn" 560,some (.mk (.int 1) ⟨566,567⟩))] none) ⟨492,569⟩) ⟨482,575⟩,⟨459,575⟩,[]⟩

def src_step : SFn :=
  ⟨false,.action,ident "step" 588,Witness.receiver 593,[.mk (ident "p" 599) (ty "Proc" 602)
          ⟨599,606⟩],ty "State" 611,
    .mk []
      (.mk (.match_ (.mk (.index (.mk (.field (selfAt 633) (ident "pc" 638)) ⟨633,640⟩) (varAtSite
          "p" 641)) ⟨633,643⟩)
        [.mk (.mk (.path ⟨[ident "A0" 658],⟨658,660⟩⟩) ⟨658,660⟩) (.mk (.struct ⟨[ident "Self"
          664],⟨664,668⟩⟩ []
        [(ident "pc" 679,some (.mk (.method (.mk (.field (selfAt 683) (ident "pc" 688)) ⟨683,690⟩)
          (ident "update" 691) [.mk none (varAtSite "p" 698),.mk none (varAtSite "A1" 701)])
          ⟨683,704⟩))] (some (selfAt 673))) ⟨664,706⟩) ⟨658,706⟩,
         .mk (.mk (.path ⟨[ident "A1" 720],⟨720,722⟩⟩) ⟨720,722⟩) (.mk (.struct ⟨[ident "Self"
          726],⟨726,730⟩⟩ []
        [(ident "c" 741,some (.mk (.method (.mk (.field (selfAt 744) (ident "c" 749)) ⟨744,750⟩)
          (ident "update" 751) [.mk none (varAtSite "p" 758),.mk none (.mk (.bool true)
          ⟨761,765⟩)]) ⟨744,766⟩)),
         (ident "pc" 768,some (.mk (.method (.mk (.field (selfAt 772) (ident "pc" 777)) ⟨772,779⟩)
          (ident "update" 780) [.mk none (varAtSite "p" 787),.mk none (varAtSite "A2" 790)])
          ⟨772,793⟩))] (some (selfAt 735))) ⟨726,795⟩) ⟨720,795⟩,
         .mk (.mk (.path ⟨[ident "A2" 809],⟨809,811⟩⟩) ⟨809,811⟩) (.mk (.struct ⟨[ident "Self"
          815],⟨815,819⟩⟩ []
        [(ident "turn" 830,some (.mk (.call (varAtSite "other" 836) [.mk none (varAtSite "p"
          842)]) ⟨836,844⟩)),
         (ident "pc" 846,some (.mk (.method (.mk (.field (selfAt 850) (ident "pc" 855)) ⟨850,857⟩)
          (ident "update" 858) [.mk none (varAtSite "p" 865),.mk none (varAtSite "A3" 868)])
          ⟨850,871⟩))] (some (selfAt 824))) ⟨815,873⟩) ⟨809,873⟩,
         .mk (.mk (.path ⟨[ident "A3" 887],⟨887,889⟩⟩) ⟨887,889⟩) (.mk (.block (.mk [.require (.mk
          (.binary .or (.mk (.unary .not (.mk (.index (.mk (.field (selfAt 920) (ident "c" 925))
          ⟨920,926⟩) (.mk (.call (varAtSite "other" 927) [.mk none (varAtSite "p" 933)])
          ⟨927,935⟩)) ⟨920,936⟩)) ⟨919,936⟩) (.mk (.binary .eq (.mk (.field (selfAt 940) (ident
          "turn" 945)) ⟨940,949⟩) (varAtSite "p" 953)) ⟨940,954⟩)) ⟨919,954⟩) ⟨911,955⟩]
      (.mk (.struct ⟨[ident "Self" 972],⟨972,976⟩⟩ []
        [(ident "pc" 987,some (.mk (.method (.mk (.field (selfAt 991) (ident "pc" 996)) ⟨991,998⟩)
          (ident "update" 999) [.mk none (varAtSite "p" 1006),.mk none (varAtSite "Cs" 1009)])
          ⟨991,1012⟩))] (some (selfAt 981))) ⟨972,1014⟩) ⟨893,1028⟩)) ⟨893,1028⟩) ⟨887,1028⟩,
         .mk (.mk (.path ⟨[ident "Cs" 1041],⟨1041,1043⟩⟩) ⟨1041,1043⟩) (.mk (.struct ⟨[ident
          "Self" 1047],⟨1047,1051⟩⟩ []
        [(ident "pc" 1062,some (.mk (.method (.mk (.field (selfAt 1066) (ident "pc" 1071))
          ⟨1066,1073⟩) (ident "update" 1074) [.mk none (varAtSite "p" 1081),.mk none (varAtSite
          "A4" 1084)]) ⟨1066,1087⟩))] (some (selfAt 1056))) ⟨1047,1089⟩) ⟨1041,1089⟩,
         .mk (.mk (.path ⟨[ident "A4" 1103],⟨1103,1105⟩⟩) ⟨1103,1105⟩) (.mk (.struct ⟨[ident
          "Self" 1109],⟨1109,1113⟩⟩ []
        [(ident "c" 1124,some (.mk (.method (.mk (.field (selfAt 1127) (ident "c" 1132))
          ⟨1127,1133⟩) (ident "update" 1134) [.mk none (varAtSite "p" 1141),.mk none (.mk (.bool
          false) ⟨1144,1149⟩)]) ⟨1127,1150⟩)),
         (ident "pc" 1152,some (.mk (.method (.mk (.field (selfAt 1156) (ident "pc" 1161))
          ⟨1156,1163⟩) (ident "update" 1164) [.mk none (varAtSite "p" 1171),.mk none (varAtSite
          "A0" 1174)]) ⟨1156,1177⟩))] (some (selfAt 1118))) ⟨1109,1179⟩) ⟨1103,1179⟩]) ⟨627,1190⟩)
          ⟨617,1196⟩,⟨581,1196⟩,[]⟩

def src_next : SFn :=
  ⟨false,.action,ident "next" 1209,Witness.receiver 1214,[],ty "State" 1223,
    .mk []
      (.mk (.any [.mk (.mk (.path ⟨[ident "p" 1243],⟨1243,1244⟩⟩) ⟨1243,1244⟩) (.type (ty "Proc"
          1246)) ⟨1243,1250⟩] (.block (.mk []
      (.mk (.method (selfAt 1253) (ident "step" 1258) [.mk none (varAtSite "p" 1263)])
          ⟨1253,1265⟩) ⟨1251,1267⟩))) ⟨1239,1267⟩) ⟨1229,1273⟩,⟨1202,1273⟩,[]⟩

def src_lock_cs : SFn :=
  ⟨false,.fn,ident "lock_cs" 1282,Witness.receiver 1290,[.mk (ident "p" 1296) (ty "Proc" 1299)
          ⟨1296,1303⟩],ty "Bool" 1308,
    .mk []
      (.mk (.binary .in_ (.mk (.index (.mk (.field (selfAt 1323) (ident "pc" 1328)) ⟨1323,1330⟩)
          (varAtSite "p" 1331)) ⟨1323,1333⟩) (.mk (.set [(varAtSite "Cs" 1338),(varAtSite "A4"
          1342)]) ⟨1337,1345⟩)) ⟨1323,1345⟩) ⟨1313,1351⟩,⟨1279,1351⟩,[]⟩

def src_inv : SFn :=
  ⟨false,.fn,ident "inv" 1360,Witness.receiver 1364,[],ty "Bool" 1373,
    .mk []
      (.mk (.binary .and (.mk (.binary .and (.mk (.quant .all [.mk (.mk (.path ⟨[ident "p"
          1392],⟨1392,1393⟩⟩) ⟨1392,1393⟩) (.type (ty "Proc" 1395)) ⟨1392,1399⟩] (.mk []
      (.mk (.binary .eq (.mk (.index (.mk (.field (selfAt 1402) (ident "c" 1407)) ⟨1402,1408⟩)
          (varAtSite "p" 1409)) ⟨1402,1411⟩) (.mk (.binary .in_ (.mk (.index (.mk (.field (selfAt
          1416) (ident "pc" 1421)) ⟨1416,1423⟩) (varAtSite "p" 1424)) ⟨1416,1426⟩) (.mk (.set
          [(varAtSite "A2" 1431),(varAtSite "A3" 1435),(varAtSite "Cs" 1439),(varAtSite "A4"
          1443)]) ⟨1430,1446⟩)) ⟨1415,1447⟩)) ⟨1402,1447⟩) ⟨1400,1449⟩)) ⟨1388,1449⟩) (.mk (.quant
          .all [.mk (.mk (.path ⟨[ident "p" 1469],⟨1469,1470⟩⟩) ⟨1469,1470⟩) (.type (ty "Proc"
          1472)) ⟨1469,1476⟩] (.mk []
      (.mk (.binary .implies (.mk (.method (selfAt 1495) (ident "lock_cs" 1500) [.mk none
          (varAtSite "p" 1508)]) ⟨1495,1510⟩) (.mk (.binary .or (.mk (.binary .eq (.mk (.field
          (selfAt 1516) (ident "turn" 1521)) ⟨1516,1525⟩) (varAtSite "p" 1529)) ⟨1516,1530⟩) (.mk
          (.binary .in_ (.mk (.index (.mk (.field (selfAt 1534) (ident "pc" 1539)) ⟨1534,1541⟩)
          (.mk (.call (varAtSite "other" 1542) [.mk none (varAtSite "p" 1548)]) ⟨1542,1550⟩))
          ⟨1534,1551⟩) (.mk (.set [(varAtSite "A0" 1556),(varAtSite "A1" 1560),(varAtSite "A2"
          1564)]) ⟨1555,1567⟩)) ⟨1534,1567⟩)) ⟨1515,1568⟩)) ⟨1495,1568⟩) ⟨1477,1582⟩))
          ⟨1465,1582⟩)) ⟨1388,1582⟩) (.mk (.quant .all [.mk (.mk (.path ⟨[ident "i"
          1602],⟨1602,1603⟩⟩) ⟨1602,1603⟩) (.type (ty "Proc" 1605)) ⟨1602,1609⟩,.mk (.mk (.path
          ⟨[ident "j" 1611],⟨1611,1612⟩⟩) ⟨1611,1612⟩) (.type (ty "Proc" 1614)) ⟨1611,1618⟩] (.mk []
      (.mk (.binary .implies (.mk (.binary .ne (varAtSite "i" 1621) (varAtSite "j" 1626))
          ⟨1621,1627⟩) (.mk (.unary .not (.mk (.binary .and (.mk (.method (selfAt 1634) (ident
          "lock_cs" 1639) [.mk none (varAtSite "i" 1647)]) ⟨1634,1649⟩) (.mk (.method (selfAt
          1653) (ident "lock_cs" 1658) [.mk none (varAtSite "j" 1666)]) ⟨1653,1668⟩))
          ⟨1633,1669⟩)) ⟨1632,1669⟩)) ⟨1621,1669⟩) ⟨1619,1671⟩)) ⟨1598,1671⟩)) ⟨1388,1671⟩)
          ⟨1378,1677⟩,⟨1357,1677⟩,[]⟩

def src_as_lock : SFn :=
  ⟨false,.fn,ident "as_lock" 1811,Witness.receiver 1819,[],.mk (.path ⟨[ident "lock" 1828,ident
          "State" 1834],⟨1828,1839⟩⟩ []) ⟨1828,1839⟩,
    .mk [.let_ (.mk (.path ⟨[ident "taken" 1854],⟨1854,1859⟩⟩) ⟨1854,1859⟩) none (.mk (.quant
          .exists_ [.mk (.mk (.path ⟨[ident "p" 1869],⟨1869,1870⟩⟩) ⟨1869,1870⟩) (.type (ty "Proc"
          1872)) ⟨1869,1876⟩] (.mk []
      (.mk (.method (selfAt 1879) (ident "lock_cs" 1884) [.mk none (varAtSite "p" 1892)])
          ⟨1879,1894⟩) ⟨1877,1896⟩)) ⟨1862,1896⟩) ⟨1850,1897⟩]
      (.mk (.struct ⟨[ident "lock" 1906,ident "State" 1912],⟨1906,1917⟩⟩ []
        [(ident "pc" 1932,some (.mk (.mapOf (varAtSite "p" 1938) (.mk (.call (varAtSite
          "as_lock_pc" 1943) [.mk none (.mk (.index (.mk (.field (selfAt 1954) (ident "pc" 1959))
          ⟨1954,1961⟩) (varAtSite "p" 1962)) ⟨1954,1964⟩)]) ⟨1943,1965⟩) [.mk (.mk (.path ⟨[ident
          "p" 1970],⟨1970,1971⟩⟩) ⟨1970,1971⟩) (.type (ty "Proc" 1973)) ⟨1970,1977⟩]) ⟨1936,1979⟩)),
         (ident "lock" 1993,some (.mk (.if_ (varAtSite "taken" 2002) (.mk []
      (.mk (.int 0) ⟨2010,2011⟩) ⟨2008,2013⟩) (some (.mk (.block (.mk []
      (.mk (.int 1) ⟨2021,2022⟩) ⟨2019,2024⟩)) ⟨2019,2024⟩))) ⟨1999,2024⟩))] none) ⟨1906,2035⟩)
          ⟨1840,2041⟩,⟨1808,2041⟩,[]⟩

def src_as_lock_pc : SFn :=
  ⟨false,.fn,ident "as_lock_pc" 2104,none,[.mk (ident "pc" 2115) (ty "Pc" 2119) ⟨2115,2121⟩],.mk
          (.path ⟨[ident "lock" 2126,ident "Pc" 2132],⟨2126,2134⟩⟩ []) ⟨2126,2134⟩,
    .mk []
      (.mk (.match_ (varAtSite "pc" 2147)
        [.mk (.mk (.path ⟨[ident "A0" 2160],⟨2160,2162⟩⟩) ⟨2160,2162⟩) (varAtSite "L0" 2166)
          ⟨2160,2168⟩,
         .mk (.mk (.or [.mk (.path ⟨[ident "A1" 2178],⟨2178,2180⟩⟩) ⟨2178,2180⟩,.mk (.path ⟨[ident
          "A2" 2183],⟨2183,2185⟩⟩) ⟨2183,2185⟩,.mk (.path ⟨[ident "A3" 2188],⟨2188,2190⟩⟩)
          ⟨2188,2190⟩]) ⟨2178,2190⟩) (varAtSite "L1" 2194) ⟨2178,2196⟩,
         .mk (.mk (.path ⟨[ident "Cs" 2206],⟨2206,2208⟩⟩) ⟨2206,2208⟩) (varAtSite "Cs" 2212)
          ⟨2206,2214⟩,
         .mk (.mk (.path ⟨[ident "A4" 2224],⟨2224,2226⟩⟩) ⟨2224,2226⟩) (varAtSite "L2" 2230)
          ⟨2224,2232⟩]) ⟨2141,2239⟩) ⟨2135,2241⟩,⟨2101,2241⟩,[]⟩


def rows : Rows where
  types := #[⟨"Pc",.variant [⟨"A0",[]⟩,⟨"A1",[]⟩,⟨"A2",[]⟩,⟨"A3",[]⟩,⟨"Cs",[]⟩,⟨"A4",[]⟩]⟩,
    ⟨"State",.struct [⟨"pc",.map indexTy (.def_ 0)⟩,⟨"c",.map indexTy .bool⟩,⟨"turn",indexTy⟩]⟩,
    ⟨"lock::Pc",.variant [⟨"L0",[]⟩,⟨"L1",[]⟩,⟨"Cs",[]⟩,⟨"L2",[]⟩]⟩,
    ⟨"lock::State",.struct [⟨"pc",.map indexTy (.def_ 2)⟩,⟨"lock",bitTy⟩]⟩]
  bounds := [("1",.mk (.int 1) ⟨252,253⟩,0,false),("2",.mk (.int 2) ⟨256,257⟩,0,false),
    ("0",.mk (.int 0) ⟨379,380⟩,1,false)]
  functions := [("State::init",src_init,0),("State::next",src_next,0),
    ("State::step",src_step,0),("State::inv",src_inv,0),("State::lock_cs",src_lock_cs,0),
    ("State::as_lock",src_as_lock,0),("as_lock_pc",src_as_lock_pc,0),("other",src_other,0),
    ("lock::State::init",Records.Lock.initial,1),("lock::State::next",Records.Lock.later,1),
    ("lock::State::step",Records.Lock.step Records.Lock.free,1),
    ("lock::State::lock_inv",Records.Lock.invMethod,1),("lock::State::lock_cs",Records.Lock.helper,1)]
  signatures :=
    [("State::as_lock",.fn [.def_ 1] (.def_ 3)), ("State::init",.action [] (.def_ 1)),
     ("State::inv",.fn [.def_ 1] .bool), ("State::lock_cs",.fn [.def_ 1,indexTy] .bool),
     ("State::next",.action [.def_ 1] (.def_ 1)), ("State::step",.action [.def_ 1,indexTy] (.def_ 1)),
     ("as_lock_pc",.fn [.def_ 0] (.def_ 2)), ("lock::State::init",.action [] (.def_ 3)),
     ("lock::State::lock_cs",.fn [.def_ 3,indexTy] .bool),
     ("lock::State::lock_inv",.fn [.def_ 3] .bool), ("lock::State::next",.action [.def_ 3] (.def_ 3)),
     ("lock::State::step",.action [.def_ 3,indexTy] (.def_ 3)),
     ("other",.fn [.int] .int)]
  terms :=
    [((0,252,253),.int), ((0,256,257),.int), ((0,412,438),.int), ((0,415,416),.int),
     ((0,415,421),.bool), ((0,420,421),.int), ((0,424,425),.int),
     ((0,435,436),.int), ((0,492,569),.def_ 1), ((0,504,527),.map indexTy (.def_ 0)),
     ((0,511,513),.def_ 0), ((0,532,558),.map indexTy .bool), ((0,539,544),.bool),
     ((0,566,567),.int), ((0,633,637),.def_ 1), ((0,633,640),.map indexTy (.def_ 0)),
     ((0,633,643),.def_ 0), ((0,641,642),indexTy), ((0,664,706),.def_ 1),
     ((0,673,677),.def_ 1), ((0,683,687),.def_ 1), ((0,683,690),.map indexTy (.def_ 0)),
     ((0,683,704),.map indexTy (.def_ 0)), ((0,698,699),indexTy),
     ((0,701,703),.def_ 0), ((0,726,795),.def_ 1), ((0,735,739),.def_ 1),
     ((0,744,748),.def_ 1), ((0,744,750),.map indexTy .bool),
     ((0,744,766),.map indexTy .bool), ((0,758,759),indexTy), ((0,761,765),.bool),
     ((0,772,776),.def_ 1), ((0,772,779),.map indexTy (.def_ 0)),
     ((0,772,793),.map indexTy (.def_ 0)), ((0,787,788),indexTy),
     ((0,790,792),.def_ 0), ((0,815,873),.def_ 1), ((0,824,828),.def_ 1),
     ((0,836,844),.int), ((0,842,843),indexTy), ((0,850,854),.def_ 1),
     ((0,850,857),.map indexTy (.def_ 0)), ((0,850,871),.map indexTy (.def_ 0)),
     ((0,865,866),indexTy), ((0,868,870),.def_ 0), ((0,919,936),.bool),
     ((0,919,954),.bool), ((0,920,924),.def_ 1), ((0,920,926),.map indexTy .bool),
     ((0,920,936),.bool), ((0,927,935),.int), ((0,933,934),indexTy),
     ((0,940,944),.def_ 1), ((0,940,949),indexTy), ((0,940,954),.bool),
     ((0,953,954),indexTy), ((0,972,1014),.def_ 1), ((0,981,985),.def_ 1),
     ((0,991,995),.def_ 1), ((0,991,998),.map indexTy (.def_ 0)),
     ((0,991,1012),.map indexTy (.def_ 0)), ((0,1006,1007),indexTy),
     ((0,1009,1011),.def_ 0), ((0,1047,1089),.def_ 1), ((0,1056,1060),.def_ 1),
     ((0,1066,1070),.def_ 1), ((0,1066,1073),.map indexTy (.def_ 0)),
     ((0,1066,1087),.map indexTy (.def_ 0)), ((0,1081,1082),indexTy),
     ((0,1084,1086),.def_ 0), ((0,1109,1179),.def_ 1), ((0,1118,1122),.def_ 1),
     ((0,1127,1131),.def_ 1), ((0,1127,1133),.map indexTy .bool),
     ((0,1127,1150),.map indexTy .bool), ((0,1141,1142),indexTy),
     ((0,1144,1149),.bool), ((0,1156,1160),.def_ 1), ((0,1156,1163),.map indexTy (.def_ 0)),
     ((0,1156,1177),.map indexTy (.def_ 0)), ((0,1171,1172),indexTy),
     ((0,1174,1176),.def_ 0), ((0,1253,1257),.def_ 1), ((0,1263,1264),indexTy),
     ((0,1323,1327),.def_ 1), ((0,1323,1330),.map indexTy (.def_ 0)),
     ((0,1323,1333),.def_ 0), ((0,1323,1345),.bool), ((0,1331,1332),indexTy),
     ((0,1337,1345),.set (.def_ 0)), ((0,1338,1340),.def_ 0),
     ((0,1342,1344),.def_ 0), ((0,1388,1449),.bool), ((0,1388,1671),.bool),
     ((0,1402,1406),.def_ 1), ((0,1402,1408),.map indexTy .bool),
     ((0,1402,1411),.bool), ((0,1402,1447),.bool), ((0,1409,1410),indexTy),
     ((0,1415,1447),.bool), ((0,1416,1420),.def_ 1), ((0,1416,1423),.map indexTy (.def_ 0)),
     ((0,1416,1426),.def_ 0), ((0,1424,1425),indexTy),
     ((0,1430,1446),.set (.def_ 0)), ((0,1431,1433),.def_ 0),
     ((0,1435,1437),.def_ 0), ((0,1439,1441),.def_ 0), ((0,1443,1445),.def_ 0),
     ((0,1465,1582),.bool), ((0,1495,1499),.def_ 1), ((0,1495,1510),.bool),
     ((0,1495,1568),.bool), ((0,1508,1509),indexTy), ((0,1515,1568),.bool),
     ((0,1516,1520),.def_ 1), ((0,1516,1525),indexTy), ((0,1516,1530),.bool),
     ((0,1529,1530),indexTy), ((0,1534,1538),.def_ 1),
     ((0,1534,1541),.map indexTy (.def_ 0)), ((0,1534,1551),.def_ 0),
     ((0,1534,1567),.bool), ((0,1542,1550),.int), ((0,1548,1549),indexTy),
     ((0,1555,1567),.set (.def_ 0)), ((0,1556,1558),.def_ 0),
     ((0,1560,1562),.def_ 0), ((0,1564,1566),.def_ 0), ((0,1598,1671),.bool),
     ((0,1621,1622),indexTy), ((0,1621,1627),.bool), ((0,1621,1669),.bool),
     ((0,1626,1627),indexTy), ((0,1632,1669),.bool), ((0,1633,1669),.bool),
     ((0,1634,1638),.def_ 1), ((0,1634,1649),.bool), ((0,1647,1648),indexTy),
     ((0,1653,1657),.def_ 1), ((0,1653,1668),.bool), ((0,1666,1667),indexTy),
     ((0,1862,1896),.bool), ((0,1879,1883),.def_ 1), ((0,1879,1894),.bool),
     ((0,1892,1893),indexTy), ((0,1906,2035),.def_ 3),
     ((0,1936,1979),.map indexTy (.def_ 2)), ((0,1943,1965),.def_ 2),
     ((0,1954,1958),.def_ 1), ((0,1954,1961),.map indexTy (.def_ 0)),
     ((0,1954,1964),.def_ 0), ((0,1962,1963),indexTy), ((0,1999,2024),.int),
     ((0,2002,2007),.bool), ((0,2010,2011),.int), ((0,2021,2022),.int),
     ((0,2141,2239),.def_ 2), ((0,2147,2149),.def_ 0), ((0,2166,2168),.def_ 2),
     ((0,2194,2196),.def_ 2), ((0,2212,2214),.def_ 2), ((0,2230,2232),.def_ 2),
     ((1,292,293),.int), ((1,296,297),.int), ((1,379,380),.int), ((1,383,384),.int),
     ((1,439,485),.def_ 3), ((1,451,474),.map indexTy (.def_ 2)),
     ((1,458,460),.def_ 2), ((1,482,483),.int), ((1,549,553),.def_ 3),
     ((1,549,556),.map indexTy (.def_ 2)), ((1,549,559),.def_ 2),
     ((1,557,558),indexTy), ((1,580,622),.def_ 3), ((1,589,593),.def_ 3),
     ((1,599,603),.def_ 3), ((1,599,606),.map indexTy (.def_ 2)),
     ((1,599,620),.map indexTy (.def_ 2)), ((1,614,615),indexTy),
     ((1,617,619),.def_ 2), ((1,668,672),.def_ 3), ((1,668,677),bitTy),
     ((1,668,682),.bool), ((1,681,682),.int), ((1,700,751),.def_ 3),
     ((1,709,713),.def_ 3), ((1,721,722),.int), ((1,728,732),.def_ 3),
     ((1,728,735),.map indexTy (.def_ 2)), ((1,728,749),.map indexTy (.def_ 2)),
     ((1,743,744),indexTy), ((1,746,748),.def_ 2), ((1,784,826),.def_ 3),
     ((1,793,797),.def_ 3), ((1,803,807),.def_ 3), ((1,803,810),.map indexTy (.def_ 2)),
     ((1,803,824),.map indexTy (.def_ 2)), ((1,818,819),indexTy),
     ((1,821,823),.def_ 2), ((1,846,897),.def_ 3), ((1,855,859),.def_ 3),
     ((1,867,868),.int), ((1,874,878),.def_ 3), ((1,874,881),.map indexTy (.def_ 2)),
     ((1,874,895),.map indexTy (.def_ 2)), ((1,889,890),indexTy),
     ((1,892,894),.def_ 2), ((1,971,975),.def_ 3), ((1,981,982),indexTy),
     ((1,1041,1045),.def_ 3), ((1,1041,1048),.map indexTy (.def_ 2)),
     ((1,1041,1051),.def_ 2), ((1,1041,1063),.bool), ((1,1049,1050),indexTy),
     ((1,1055,1063),.set (.def_ 2)), ((1,1056,1058),.def_ 2),
     ((1,1060,1062),.def_ 2), ((1,1176,1249),.bool), ((1,1176,1320),.bool),
     ((1,1199,1200),indexTy), ((1,1199,1205),.bool), ((1,1199,1247),.bool),
     ((1,1204,1205),indexTy), ((1,1210,1247),.bool), ((1,1211,1247),.bool),
     ((1,1212,1216),.def_ 3), ((1,1212,1227),.bool), ((1,1225,1226),indexTy),
     ((1,1231,1235),.def_ 3), ((1,1231,1246),.bool), ((1,1244,1245),indexTy),
     ((1,1265,1320),.bool), ((1,1266,1300),.bool), ((1,1283,1287),.def_ 3),
     ((1,1283,1298),.bool), ((1,1296,1297),indexTy), ((1,1305,1309),.def_ 3),
     ((1,1305,1314),bitTy), ((1,1305,1319),.bool), ((1,1318,1319),.int)]
  patterns :=
    [((0,518,519),indexTy), ((0,549,550),indexTy), ((0,1243,1244),indexTy),
     ((0,1392,1393),indexTy), ((0,1469,1470),indexTy), ((0,1602,1603),indexTy),
     ((0,1611,1612),indexTy), ((0,1869,1870),indexTy), ((0,1970,1971),indexTy),
     ((1,465,466),indexTy), ((1,961,962),indexTy), ((1,1180,1181),indexTy),
     ((1,1189,1190),indexTy), ((1,1273,1274),indexTy)]
  names :=
    [((0,415,416),.local_ "p"), ((0,511,513),.ctor (.def_ 0) 0),
     ((0,641,642),.local_ "p"), ((0,698,699),.local_ "p"),
     ((0,701,703),.ctor (.def_ 0) 1), ((0,758,759),.local_ "p"),
     ((0,787,788),.local_ "p"), ((0,790,792),.ctor (.def_ 0) 2),
     ((0,836,841),.fn "other"), ((0,842,843),.local_ "p"),
     ((0,865,866),.local_ "p"), ((0,868,870),.ctor (.def_ 0) 3),
     ((0,927,932),.fn "other"), ((0,933,934),.local_ "p"),
     ((0,953,954),.local_ "p"), ((0,1006,1007),.local_ "p"),
     ((0,1009,1011),.ctor (.def_ 0) 4), ((0,1081,1082),.local_ "p"),
     ((0,1084,1086),.ctor (.def_ 0) 5), ((0,1141,1142),.local_ "p"),
     ((0,1171,1172),.local_ "p"), ((0,1174,1176),.ctor (.def_ 0) 0),
     ((0,1258,1262),.fn "State::step"), ((0,1263,1264),.local_ "p"),
     ((0,1331,1332),.local_ "p"), ((0,1338,1340),.ctor (.def_ 0) 4),
     ((0,1342,1344),.ctor (.def_ 0) 5), ((0,1409,1410),.local_ "p"),
     ((0,1424,1425),.local_ "p"), ((0,1431,1433),.ctor (.def_ 0) 2),
     ((0,1435,1437),.ctor (.def_ 0) 3), ((0,1439,1441),.ctor (.def_ 0) 4),
     ((0,1443,1445),.ctor (.def_ 0) 5), ((0,1500,1507),.fn "State::lock_cs"),
     ((0,1508,1509),.local_ "p"), ((0,1529,1530),.local_ "p"),
     ((0,1542,1547),.fn "other"), ((0,1548,1549),.local_ "p"),
     ((0,1556,1558),.ctor (.def_ 0) 0), ((0,1560,1562),.ctor (.def_ 0) 1),
     ((0,1564,1566),.ctor (.def_ 0) 2), ((0,1621,1622),.local_ "i"),
     ((0,1626,1627),.local_ "j"), ((0,1639,1646),.fn "State::lock_cs"),
     ((0,1647,1648),.local_ "i"), ((0,1658,1665),.fn "State::lock_cs"),
     ((0,1666,1667),.local_ "j"), ((0,1884,1891),.fn "State::lock_cs"),
     ((0,1892,1893),.local_ "p"), ((0,1943,1953),.fn "as_lock_pc"),
     ((0,1962,1963),.local_ "p"), ((0,2002,2007),.local_ "taken"),
     ((0,2147,2149),.local_ "pc"), ((0,2166,2168),.ctor (.def_ 2) 0),
     ((0,2194,2196),.ctor (.def_ 2) 1), ((0,2212,2214),.ctor (.def_ 2) 2),
     ((0,2230,2232),.ctor (.def_ 2) 3), ((0,2304,2315),.fn "State::init"),
     ((0,2328,2339),.fn "State::next"), ((0,2397,2407),.fn "State::inv"),
     ((1,458,460),.ctor (.def_ 2) 0), ((1,557,558),.local_ "p"),
     ((1,614,615),.local_ "p"), ((1,617,619),.ctor (.def_ 2) 1),
     ((1,743,744),.local_ "p"), ((1,746,748),.ctor (.def_ 2) 2),
     ((1,818,819),.local_ "p"), ((1,821,823),.ctor (.def_ 2) 3),
     ((1,889,890),.local_ "p"), ((1,892,894),.ctor (.def_ 2) 0),
     ((1,976,980),.fn "lock::State::step"), ((1,981,982),.local_ "p"),
     ((1,1049,1050),.local_ "p"), ((1,1056,1058),.ctor (.def_ 2) 2),
     ((1,1060,1062),.ctor (.def_ 2) 3), ((1,1199,1200),.local_ "i"),
     ((1,1204,1205),.local_ "j"), ((1,1217,1224),.fn "lock::State::lock_cs"),
     ((1,1225,1226),.local_ "i"), ((1,1236,1243),.fn "lock::State::lock_cs"),
     ((1,1244,1245),.local_ "j"), ((1,1288,1295),.fn "lock::State::lock_cs"),
     ((1,1296,1297),.local_ "p"), ((1,1392,1403),.fn "lock::State::init"),
     ((1,1416,1427),.fn "lock::State::next")]

end Peterson

end Pipeline.Surface.Tr.Fragment.Whole.Paired
