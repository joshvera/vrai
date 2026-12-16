import Pipeline.Surface.Tr.Whole.Paired.Tables
import Pipeline.Surface.Tr.Whole.Records.ThreadActions

/-! increment_racy and the imported increment_abstract bodies. Coordinates
are parser byte spans. Unit 1 uses type IDs 2 and 3, even when a constructor
also occurs in unit 0. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Paired
open _root_.Surface TypedTLA
open Witness (ident path ty)

namespace Racy
def src_init : SFn :=
  ⟨false,.action,ident "init" 609,none,[],ty "State" 619,
    .mk []
      (.mk (.struct ⟨[ident "State" 635],⟨635,640⟩⟩ []
        [(ident "pc" 643,some (.mk (.mapOf (varAtSite "t" 649) (varAtSite "Start" 654) [.mk (.mk
          (.path ⟨[ident "t" 664],⟨664,665⟩⟩) ⟨664,665⟩) (.type (ty "Thread" 667)) ⟨664,673⟩])
          ⟨647,675⟩)),
         (ident "counter" 677,some (.mk (.int 0) ⟨686,687⟩)),
         (ident "tmp" 689,some (.mk (.mapOf (varAtSite "t" 696) (.mk (.int 0) ⟨701,702⟩) [.mk (.mk
          (.path ⟨[ident "t" 707],⟨707,708⟩⟩) ⟨707,708⟩) (.type (ty "Thread" 710)) ⟨707,716⟩])
          ⟨694,718⟩))] none) ⟨635,720⟩) ⟨625,726⟩,⟨602,726⟩,[]⟩

def src_get_counter : SFn :=
  ⟨false,.action,ident "get_counter" 764,Witness.receiver 776,[.mk (ident "t" 782) (ty "Thread"
          785) ⟨782,791⟩],ty "State" 796,
    .mk [.require (.mk (.binary .eq (.mk (.index (.mk (.field (selfAt 820) (ident "pc" 825))
          ⟨820,827⟩) (varAtSite "t" 828)) ⟨820,830⟩) (varAtSite "Start" 834)) ⟨820,839⟩) ⟨812,840⟩]
      (.mk (.struct ⟨[ident "Self" 849],⟨849,853⟩⟩ []
        [(ident "pc" 864,some (.mk (.method (.mk (.field (selfAt 868) (ident "pc" 873)) ⟨868,875⟩)
          (ident "update" 876) [.mk none (varAtSite "t" 883),.mk none (varAtSite "Inc" 886)])
          ⟨868,890⟩)),
         (ident "tmp" 892,some (.mk (.method (.mk (.field (selfAt 897) (ident "tmp" 902))
          ⟨897,905⟩) (ident "update" 906) [.mk none (varAtSite "t" 913),.mk none (.mk (.field
          (selfAt 916) (ident "counter" 921)) ⟨916,928⟩)]) ⟨897,929⟩))] (some (selfAt 858)))
          ⟨849,931⟩) ⟨802,937⟩,⟨757,937⟩,[]⟩

def src_inc_counter : SFn :=
  ⟨false,.action,ident "inc_counter" 993,Witness.receiver 1005,[.mk (ident "t" 1011) (ty "Thread"
          1014) ⟨1011,1020⟩],ty "State" 1025,
    .mk [.require (.mk (.binary .eq (.mk (.index (.mk (.field (selfAt 1049) (ident "pc" 1054))
          ⟨1049,1056⟩) (varAtSite "t" 1057)) ⟨1049,1059⟩) (varAtSite "Inc" 1063)) ⟨1049,1066⟩)
          ⟨1041,1067⟩]
      (.mk (.struct ⟨[ident "Self" 1076],⟨1076,1080⟩⟩ []
        [(ident "pc" 1091,some (.mk (.method (.mk (.field (selfAt 1095) (ident "pc" 1100))
          ⟨1095,1102⟩) (ident "update" 1103) [.mk none (varAtSite "t" 1110),.mk none (varAtSite
          "Done" 1113)]) ⟨1095,1118⟩)),
         (ident "counter" 1120,some (.mk (.binary .add (.mk (.index (.mk (.field (selfAt 1129)
          (ident "tmp" 1134)) ⟨1129,1137⟩) (varAtSite "t" 1138)) ⟨1129,1140⟩) (.mk (.int 1)
          ⟨1143,1144⟩)) ⟨1129,1144⟩))] (some (selfAt 1085))) ⟨1076,1146⟩) ⟨1031,1152⟩,⟨986,1152⟩,[]⟩

def src_next : SFn :=
  ⟨false,.action,ident "next" 1165,Witness.receiver 1170,[],ty "State" 1179,
    .mk []
      (.mk (.any [.mk (.mk (.path ⟨[ident "t" 1199],⟨1199,1200⟩⟩) ⟨1199,1200⟩) (.type (ty "Thread"
          1202)) ⟨1199,1208⟩] (.block (.mk []
      (.mk (.any [] (.arms [(.mk (.method (selfAt 1229) (ident "get_counter" 1234) [.mk none
          (varAtSite "t" 1246)]) ⟨1229,1248⟩),(.mk (.method (selfAt 1250) (ident "inc_counter"
          1255) [.mk none (varAtSite "t" 1267)]) ⟨1250,1269⟩)])) ⟨1223,1271⟩) ⟨1209,1281⟩)))
          ⟨1195,1281⟩) ⟨1185,1287⟩,⟨1158,1287⟩,[]⟩

def src_as_abstract : SFn :=
  ⟨false,.fn,ident "as_abstract" 1380,Witness.receiver 1392,[],.mk (.path ⟨[ident
          "increment_abstract" 1401,ident "State" 1421],⟨1401,1426⟩⟩ []) ⟨1401,1426⟩,
    .mk []
      (.mk (.struct ⟨[ident "increment_abstract" 1437,ident "State" 1457],⟨1437,1462⟩⟩ []
        [(ident "pc" 1477,some (.mk (.mapOf (varAtSite "t" 1483) (.mk (.call (varAtSite
          "as_abstract_pc" 1488) [.mk none (.mk (.index (.mk (.field (selfAt 1503) (ident "pc"
          1508)) ⟨1503,1510⟩) (varAtSite "t" 1511)) ⟨1503,1513⟩)]) ⟨1488,1514⟩) [.mk (.mk (.path
          ⟨[ident "t" 1519],⟨1519,1520⟩⟩) ⟨1519,1520⟩) (.type (ty "Thread" 1522)) ⟨1519,1528⟩])
          ⟨1481,1530⟩)),
         (ident "counter" 1544,some (.mk (.field (selfAt 1553) (ident "counter" 1558))
          ⟨1553,1565⟩))] none) ⟨1437,1576⟩) ⟨1427,1582⟩,⟨1377,1582⟩,[]⟩

def src_as_abstract_pc : SFn :=
  ⟨false,.fn,ident "as_abstract_pc" 1589,none,[.mk (ident "pc" 1604) (ty "Pc" 1608)
          ⟨1604,1610⟩],.mk (.path ⟨[ident "increment_abstract" 1615,ident "Pc" 1635],⟨1615,1637⟩⟩
          []) ⟨1615,1637⟩,
    .mk []
      (.mk (.match_ (varAtSite "pc" 1650)
        [.mk (.mk (.or [.mk (.path ⟨[ident "Start" 1663],⟨1663,1668⟩⟩) ⟨1663,1668⟩,.mk (.path
          ⟨[ident "Inc" 1671],⟨1671,1674⟩⟩) ⟨1671,1674⟩]) ⟨1663,1674⟩) (.mk (.path ⟨[ident
          "increment_abstract" 1678,ident "Pc" 1698,ident "Start" 1702],⟨1678,1707⟩⟩) ⟨1678,1707⟩)
          ⟨1663,1707⟩,
         .mk (.mk (.path ⟨[ident "Done" 1717],⟨1717,1721⟩⟩) ⟨1717,1721⟩) (.mk (.path ⟨[ident
          "increment_abstract" 1725,ident "Pc" 1745,ident "Done" 1749],⟨1725,1753⟩⟩) ⟨1725,1753⟩)
          ⟨1717,1753⟩]) ⟨1644,1760⟩) ⟨1638,1762⟩,⟨1586,1762⟩,[]⟩


def rows : Rows where
  types := #[⟨"Pc",.variant [⟨"Start",[]⟩,⟨"Inc",[]⟩,⟨"Done",[]⟩]⟩,
    ⟨"State",.struct [⟨"pc",.map indexTy (.def_ 0)⟩,⟨"counter",.int⟩,⟨"tmp",.map indexTy .int⟩]⟩,
    ⟨"increment_abstract::Pc",.variant [⟨"Start",[]⟩,⟨"Done",[]⟩]⟩,
    ⟨"increment_abstract::State",.struct [⟨"pc",.map indexTy (.def_ 2)⟩,⟨"counter",.int⟩]⟩]
  bounds := [("1",.mk (.int 1) ⟨427,428⟩,0,false),("2",.mk (.int 2) ⟨431,432⟩,0,false)]
  functions := [("State::init",src_init,0),("State::next",src_next,0),
    ("State::get_counter",src_get_counter,0),("State::inc_counter",src_inc_counter,0),
    ("State::as_abstract",src_as_abstract,0),("as_abstract_pc",src_as_abstract_pc,0),
    ("increment_abstract::State::init",Records.Threads.first,1),
    ("increment_abstract::State::next",Records.Threads.later,1)]
  signatures :=
    [("State::as_abstract",.fn [.def_ 1] (.def_ 3)), ("State::get_counter",.action [.def_ 1,indexTy] (.def_ 1)),
     ("State::inc_counter",.action [.def_ 1,indexTy] (.def_ 1)),
     ("State::init",.action [] (.def_ 1)), ("State::next",.action [.def_ 1] (.def_ 1)),
     ("as_abstract_pc",.fn [.def_ 0] (.def_ 2)), ("increment_abstract::State::init",.action [] (.def_ 3)),
     ("increment_abstract::State::next",.action [.def_ 3] (.def_ 3))]
  terms :=
    [((0,427,428),.int), ((0,431,432),.int), ((0,635,720),.def_ 1),
     ((0,647,675),.map indexTy (.def_ 0)), ((0,654,659),.def_ 0),
     ((0,686,687),.int), ((0,694,718),.map indexTy .int), ((0,701,702),.int),
     ((0,820,824),.def_ 1), ((0,820,827),.map indexTy (.def_ 0)),
     ((0,820,830),.def_ 0), ((0,820,839),.bool), ((0,828,829),indexTy),
     ((0,834,839),.def_ 0), ((0,849,931),.def_ 1), ((0,858,862),.def_ 1),
     ((0,868,872),.def_ 1), ((0,868,875),.map indexTy (.def_ 0)),
     ((0,868,890),.map indexTy (.def_ 0)), ((0,883,884),indexTy),
     ((0,886,889),.def_ 0), ((0,897,901),.def_ 1), ((0,897,905),.map indexTy .int),
     ((0,897,929),.map indexTy .int), ((0,913,914),indexTy), ((0,916,920),.def_ 1),
     ((0,916,928),.int), ((0,1049,1053),.def_ 1), ((0,1049,1056),.map indexTy (.def_ 0)),
     ((0,1049,1059),.def_ 0), ((0,1049,1066),.bool), ((0,1057,1058),indexTy),
     ((0,1063,1066),.def_ 0), ((0,1076,1146),.def_ 1), ((0,1085,1089),.def_ 1),
     ((0,1095,1099),.def_ 1), ((0,1095,1102),.map indexTy (.def_ 0)),
     ((0,1095,1118),.map indexTy (.def_ 0)), ((0,1110,1111),indexTy),
     ((0,1113,1117),.def_ 0), ((0,1129,1133),.def_ 1),
     ((0,1129,1137),.map indexTy .int), ((0,1129,1140),.int), ((0,1129,1144),.int),
     ((0,1138,1139),indexTy), ((0,1143,1144),.int), ((0,1229,1233),.def_ 1),
     ((0,1246,1247),indexTy), ((0,1250,1254),.def_ 1), ((0,1267,1268),indexTy),
     ((0,1437,1576),.def_ 3), ((0,1481,1530),.map indexTy (.def_ 2)),
     ((0,1488,1514),.def_ 2), ((0,1503,1507),.def_ 1),
     ((0,1503,1510),.map indexTy (.def_ 0)), ((0,1503,1513),.def_ 0),
     ((0,1511,1512),indexTy), ((0,1553,1557),.def_ 1), ((0,1553,1565),.int),
     ((0,1644,1760),.def_ 2), ((0,1650,1652),.def_ 0), ((0,1678,1707),.def_ 2),
     ((0,1725,1753),.def_ 2), ((1,246,247),.int), ((1,250,251),.int),
     ((1,391,445),.def_ 3), ((1,403,431),.map indexTy (.def_ 2)),
     ((1,410,415),.def_ 2), ((1,442,443),.int), ((1,530,534),.def_ 3),
     ((1,530,537),.map indexTy (.def_ 2)), ((1,530,540),.def_ 2),
     ((1,530,549),.bool), ((1,538,539),indexTy), ((1,544,549),.def_ 2),
     ((1,563,634),.def_ 3), ((1,572,576),.def_ 3), ((1,582,586),.def_ 3),
     ((1,582,589),.map indexTy (.def_ 2)), ((1,582,605),.map indexTy (.def_ 2)),
     ((1,597,598),indexTy), ((1,600,604),.def_ 2), ((1,616,620),.def_ 3),
     ((1,616,628),.int), ((1,616,632),.int), ((1,631,632),.int)]
  patterns :=
    [((0,664,665),indexTy), ((0,707,708),indexTy), ((0,1199,1200),indexTy),
     ((0,1519,1520),indexTy), ((1,420,421),indexTy), ((1,498,499),indexTy)]
  names :=
    [((0,654,659),.ctor (.def_ 0) 0), ((0,828,829),.local_ "t"),
     ((0,834,839),.ctor (.def_ 0) 0), ((0,883,884),.local_ "t"),
     ((0,886,889),.ctor (.def_ 0) 1), ((0,913,914),.local_ "t"),
     ((0,1057,1058),.local_ "t"), ((0,1063,1066),.ctor (.def_ 0) 1),
     ((0,1110,1111),.local_ "t"), ((0,1113,1117),.ctor (.def_ 0) 2),
     ((0,1138,1139),.local_ "t"), ((0,1234,1245),.fn "State::get_counter"),
     ((0,1246,1247),.local_ "t"), ((0,1255,1266),.fn "State::inc_counter"),
     ((0,1267,1268),.local_ "t"), ((0,1488,1502),.fn "as_abstract_pc"),
     ((0,1511,1512),.local_ "t"), ((0,1650,1652),.local_ "pc"),
     ((0,1678,1707),.ctor (.def_ 2) 0), ((0,1725,1753),.ctor (.def_ 2) 1),
     ((0,1787,1798),.fn "State::init"), ((0,1811,1822),.fn "State::next"),
     ((1,410,415),.ctor (.def_ 2) 0), ((1,538,539),.local_ "t"),
     ((1,544,549),.ctor (.def_ 2) 0), ((1,597,598),.local_ "t"),
     ((1,600,604),.ctor (.def_ 2) 1), ((1,677,688),.fn "increment_abstract::State::init"),
     ((1,701,712),.fn "increment_abstract::State::next")]

end Racy

end Pipeline.Surface.Tr.Fragment.Whole.Paired
