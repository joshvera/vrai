import Pipeline.Surface.Tr.Whole2.Batch
import Pipeline.Surface.Tr.RangeState.Range
import Pipeline.Surface.Tr.Preservation.ModelAssembly
import Pipeline.Surface.Tr.FragmentWitness

/-! F0019, #248. Source syntax of three finite-data protocols. The sites are
UTF-8 byte offsets in the 0.18 sources. Helpers below build surface syntax,
including the original shorthand fields, spreads and choice scopes. -/

namespace Pipeline.Surface.Tr.ThreeData
open _root_.Surface TypedTLA
open Fragment.Witness (ident path ref ty receiver)

inductive Protocol | alternating | wire | channel
  deriving BEq, Repr

def bits (i : Nat) : _root_.Surface.TypeExpr :=
  .mk (.range (RangeState.lit 0 ⟨i,i+1⟩) (RangeState.lit 1 ⟨i+4,i+5⟩) true) ⟨i,i+5⟩

def dataB (x : String) (i j : Nat) : SBinder :=
  .mk (.mk (.path (path x i)) (ident x i).span) (.type (ty "Data" j)) ⟨i,j+4⟩
def bitB (x : String) (i j : Nat) : SBinder :=
  .mk (.mk (.path (path x i)) (ident x i).span) (.in_
    (.mk (.range (.mk (.int 0) ⟨j,j+1⟩) (.mk (.int 1) ⟨j+4,j+5⟩) true) ⟨j,j+5⟩)) ⟨i,j+5⟩


def selfAt (i : Nat) : SExpr := .mk .selfValue ⟨i,i+4⟩

def get (e : SExpr) (x : String) (i j : Nat) : SExpr :=
  .mk (.field e (ident x i)) ⟨e.sp.lo,j⟩

def binary (op : _root_.Surface.BinaryOp) (a b : SExpr) : SExpr :=
  .mk (.binary op a b) ⟨a.sp.lo,b.sp.hi⟩

def build (x : String) (i j : Nat) (fields : List (Ident × Option SExpr)) (base : Option SExpr) : SExpr :=
  .mk (.struct (path x i) [] fields base) ⟨i,j⟩

def draw (xs : List SBinder) (i j k : Nat) (e : SExpr) : SExpr :=
  .mk (.any xs (.block (.mk [] e ⟨j,k⟩))) ⟨i,k⟩

def invoke (i : Nat) (x : String) (j : Nat) (args : List SArg) : SExpr :=
  .mk (.method (selfAt i) (ident x (i+5)) args) ⟨i,j⟩

def method (name : String) (i : Nat) (recv : Option SelfParam) (args : List _root_.Surface.Param)
    (ret body last : Nat) (ss : List SStmt) (e : SExpr) : SFn :=
  { isSpec := false, kind := .action, name := ident name i, selfParam := recv, params := args,
    ret := ty "State" ret, body := .mk ss e ⟨body,last⟩, span := ⟨i-7,last⟩ }

def qualified (x : String) (i j : Nat) : SExpr :=
  .mk (.path ⟨[ident "State" i,ident x (i+7)],⟨i,j⟩⟩) ⟨i,j⟩

def request (x : String) (i j k : Nat) : _root_.Surface.ModelEntry :=
  .set (ident x i) (qualified x j k) ⟨i,k+1⟩

def weak (x : String) (i j : Nat) : SExpr :=
  .mk (.call (ref "weakly_fair" i) [.mk none (qualified x (i+12) (j-1))]) ⟨i,j⟩

def fairness : SExpr :=
  .mk (.seq [weak "c_rcv_msg" 1362 1391, weak "c_rcv_ack" 1393 1422]) ⟨1361,1423⟩

structure Source where
  file : String
  declarations : List _root_.Surface.Item
  implName : Nat
  implEnd : Nat
  start : SFn
  helpers : List SFn
  step : SFn
  spec : Option SpecItem
  model : ModelItem

def Source.graph (s : Source) : _root_.Surface.Graph :=
  let entry := "specs/" ++ s.file ++ ".spock"
  let impl : ImplItem := {
    typeParams := [], traitPath := none, traitArgs := [], tyArgs := [],
    ty := ident "State" s.implName, items := s.start :: s.helpers ++ [s.step],
    span := ⟨s.implName-5,s.implEnd⟩ }
  let items := s.declarations ++ [.impl impl] ++ s.spec.toList.map .spec ++ [.model s.model]
  ⟨entry,"specs",[s.model.name.text],[(s.model.name.text,none)],[⟨entry,some s.file,⟨items⟩⟩]⟩

namespace AB

def start : SFn :=
  method "init" 467 none [] 477 483 621
    []
    (draw [bitB "s_bit" 497 506, dataB "sent" 513 519, dataB "rcvd" 525 531] 493 536 615
      (build "State" 550 605
      [(ident "s_bit" 558,none),
       (ident "s_ack" 565,some (ref "s_bit" 572)),
       (ident "r_bit" 579,some (ref "s_bit" 586)),
       (ident "sent" 593,none),
       (ident "rcvd" 599,none)] none))

def c_snd_new_value : SFn :=
  method "c_snd_new_value" 634 (receiver 650) [.mk (ident "d" 656) (ty "Data" 659) ⟨656,663⟩] 668 674 779
    [.require (binary .eq (get (selfAt 692) "s_ack" 697 702) (get (selfAt 706) "s_bit" 711 716)) ⟨684,717⟩]
    (build "Self" 726 773
      [(ident "sent" 741,some (ref "d" 747)),
       (ident "s_bit" 750,some (binary .sub (RangeState.lit 1 ⟨757,758⟩) (get (selfAt 761) "s_bit" 766 771)))] (some (selfAt 735)))

def c_rcv_msg : SFn :=
  method "c_rcv_msg" 792 (receiver 802) [] 811 817 926
    [.require (binary .ne (get (selfAt 835) "r_bit" 840 845) (get (selfAt 849) "s_bit" 854 859)) ⟨827,860⟩]
    (build "Self" 869 920
      [(ident "r_bit" 884,some (get (selfAt 891) "s_bit" 896 901)),
       (ident "rcvd" 903,some (get (selfAt 909) "sent" 914 918))] (some (selfAt 878)))

def c_rcv_ack : SFn :=
  method "c_rcv_ack" 939 (receiver 949) [] 958 964 1056
    [.require (binary .ne (get (selfAt 982) "r_bit" 987 992) (get (selfAt 996) "s_ack" 1001 1006)) ⟨974,1007⟩]
    (build "Self" 1016 1050
      [(ident "s_ack" 1031,some (get (selfAt 1038) "r_bit" 1043 1048))] (some (selfAt 1025)))

def step : SFn :=
  method "next" 1069 (receiver 1074) [] 1083 1089 1233
    []
    (.mk (.any [] (.arms [draw [dataB "d" 1121 1124] 1117 1129 1156
      (invoke 1131 "c_snd_new_value" 1154 [.mk none (ref "d" 1152)]),
     invoke 1170 "c_rcv_msg" 1186 [],
     invoke 1200 "c_rcv_ack" 1216 []])) ⟨1099,1227⟩)

def main : SpecItem :=
  ⟨ident "main" 1291,[request "init" 1302 1309 1320,
    request "next" 1326 1333 1344,
    .set (ident "fairness" 1350) fairness ⟨1350,1424⟩],⟨1286,1426⟩⟩

def source : Source :=
  ⟨"ab_correctness",
   [.type ⟨ident "Data" 319,[],.atoms,⟨314,324⟩⟩,
    .type ⟨ident "Bit" 331,[],.alias (bits 337),⟨326,343⟩⟩,
    .struct ⟨ident "State" 352,[],
      [⟨ident "s_bit" 364,ty "Bit" 371,⟨364,374⟩⟩,
       ⟨ident "s_ack" 380,ty "Bit" 387,⟨380,390⟩⟩,
       ⟨ident "r_bit" 396,ty "Bit" 403,⟨396,406⟩⟩,
       ⟨ident "sent" 412,ty "Data" 418,⟨412,422⟩⟩,
       ⟨ident "rcvd" 428,ty "Data" 434,⟨428,438⟩⟩],[],⟨345,441⟩⟩],
   448,1235,start,[c_snd_new_value,c_rcv_msg,c_rcv_ack],step,some main,
   ⟨ident "two_data" 1434,none,
    [.atoms (ident "Data" 1454) [ident "d1" 1462,ident "d2" 1466] ⟨1449,1470⟩,
     .spec (path "main" 1482) ⟨1475,1487⟩],⟨1428,1489⟩⟩⟩

end AB

namespace Wire

def start : SFn :=
  method "init" 452 none [] 462 468 544
    []
    (draw [dataB "val" 482 487, bitB "rdy" 493 500] 478 506 538
      (build "State" 508 536
      [(ident "val" 516,none),
       (ident "rdy" 521,none),
       (ident "ack" 526,some (ref "rdy" 531))] none))

def send : SFn :=
  method "send" 557 (receiver 562) [] 571 577 688
    [.require (binary .eq (get (selfAt 595) "rdy" 600 603) (get (selfAt 607) "ack" 612 615)) ⟨587,616⟩]
    (draw [dataB "val" 629 634] 625 639 682
      (build "Self" 641 680
      [(ident "val" 656,none),
       (ident "rdy" 661,some (binary .sub (RangeState.lit 1 ⟨666,667⟩) (get (selfAt 670) "rdy" 675 678)))] (some (selfAt 650))))

def rcv : SFn :=
  method "rcv" 701 (receiver 705) [] 714 720 808
    [.require (binary .ne (get (selfAt 738) "rdy" 743 746) (get (selfAt 750) "ack" 755 758)) ⟨730,759⟩]
    (build "Self" 768 802
      [(ident "ack" 783,some (binary .sub (RangeState.lit 1 ⟨788,789⟩) (get (selfAt 792) "ack" 797 800)))] (some (selfAt 777)))

def step : SFn :=
  method "next" 821 (receiver 826) [] 835 841 888
    []
    (.mk (.any [] (.arms [invoke 857 "send" 868 [],
     invoke 870 "rcv" 880 []])) ⟨851,882⟩)

def source : Source :=
  ⟨"asynch_interface",
   [.type ⟨ident "Data" 356,[],.atoms,⟨351,361⟩⟩,
    .struct ⟨ident "State" 370,[],
      [⟨ident "val" 382,ty "Data" 387,⟨382,391⟩⟩,
       ⟨ident "rdy" 397,bits 402,⟨397,407⟩⟩,
       ⟨ident "ack" 413,bits 418,⟨413,423⟩⟩],[],⟨363,426⟩⟩],
   433,890,start,[send,rcv],step,none,
   ⟨ident "three_data" 898,none,
    [.atoms (ident "Data" 920) [ident "d1" 928,ident "d2" 932,ident "d3" 936] ⟨915,940⟩,
     request "init" 945 952 963,
     request "next" 969 976 987],⟨892,990⟩⟩⟩

end Wire

namespace Channel

def start : SFn :=
  method "init" 423 none [] 433 439 530
    []
    (draw [dataB "val" 453 458, bitB "rdy" 464 471] 449 477 524
      (build "State" 479 522
      [(ident "chan" 487,some (build "Chan" 493 520
      [(ident "val" 500,none),
       (ident "rdy" 505,none),
       (ident "ack" 510,some (ref "rdy" 515))] none))] none))

def send : SFn :=
  method "send" 543 (receiver 548) [.mk (ident "d" 554) (ty "Data" 557) ⟨554,561⟩] 566 572 711
    [.require (binary .eq (get (get (selfAt 590) "chan" 595 599) "rdy" 600 603) (get (get (selfAt 607) "chan" 612 616) "ack" 617 620)) ⟨582,621⟩]
    (build "Self" 630 705
      [(ident "chan" 645,some (build "Chan" 651 703
      [(ident "val" 671,some (ref "d" 676)),
       (ident "rdy" 679,some (binary .sub (RangeState.lit 1 ⟨684,685⟩) (get (get (selfAt 688) "chan" 693 697) "rdy" 698 701)))] (some (get (selfAt 660) "chan" 665 669))))] (some (selfAt 639)))

def rcv : SFn :=
  method "rcv" 724 (receiver 728) [] 737 743 874
    [.require (binary .ne (get (get (selfAt 761) "chan" 766 770) "rdy" 771 774) (get (get (selfAt 778) "chan" 783 787) "ack" 788 791)) ⟨753,792⟩]
    (build "Self" 801 868
      [(ident "chan" 816,some (build "Chan" 822 866
      [(ident "ack" 842,some (binary .sub (RangeState.lit 1 ⟨847,848⟩) (get (get (selfAt 851) "chan" 856 860) "ack" 861 864)))] (some (get (selfAt 831) "chan" 836 840))))] (some (selfAt 810)))

def step : SFn :=
  method "next" 887 (receiver 892) [] 901 907 1004
    []
    (.mk (.any [] (.arms [draw [dataB "d" 939 942] 935 947 963
      (invoke 949 "send" 961 [.mk none (ref "d" 959)]),
     invoke 977 "rcv" 987 []])) ⟨917,998⟩)

def source : Source :=
  ⟨"channel",
   [.type ⟨ident "Data" 294,[],.atoms,⟨289,299⟩⟩,
    .struct ⟨ident "Chan" 308,[],
      [⟨ident "val" 319,ty "Data" 324,⟨319,328⟩⟩,
       ⟨ident "rdy" 334,bits 339,⟨334,344⟩⟩,
       ⟨ident "ack" 350,bits 355,⟨350,360⟩⟩],[],⟨301,363⟩⟩,
    .struct ⟨ident "State" 372,[],
      [⟨ident "chan" 384,ty "Chan" 390,⟨384,394⟩⟩],[],⟨365,397⟩⟩],
   404,1006,start,[send,rcv],step,none,
   ⟨ident "three_data" 1014,none,
    [.atoms (ident "Data" 1036) [ident "d1" 1044,ident "d2" 1048,ident "d3" 1052] ⟨1031,1056⟩,
     request "init" 1061 1068 1079,
     request "next" 1085 1092 1103],⟨1008,1106⟩⟩⟩

end Channel

def Protocol.source : Protocol → Source
  | .alternating => AB.source
  | .wire => Wire.source
  | .channel => Channel.source

end Pipeline.Surface.Tr.ThreeData
