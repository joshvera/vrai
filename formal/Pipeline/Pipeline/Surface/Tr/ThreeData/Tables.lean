import Pipeline.Surface.Tr.ThreeData.Target

namespace Pipeline.Surface.Tr.ThreeData
open _root_.Surface TypedTLA
open Fragment.Witness (ident path ref ty receiver)

open Fragment.Preservation.Extension

/-! Finite recording footprint. Only checker data are inputs, including
the original resolution sites in the spec and the two direct models. -/

def Protocol.id : Protocol → Nat
  | .channel => 2
  | _ => 1

def Protocol.atoms : Protocol → List String
  | .alternating => ["d1","d2"]
  | _ => ["d1","d2","d3"]

def Protocol.fields : Protocol → List Check.Field
  | .alternating => [⟨"s_bit",.range "0" "1"⟩,⟨"s_ack",.range "0" "1"⟩,
      ⟨"r_bit",.range "0" "1"⟩,⟨"sent",.def_ 0⟩,⟨"rcvd",.def_ 0⟩]
  | _ => [⟨"val",.def_ 0⟩,⟨"rdy",.range "0" "1"⟩,⟨"ack",.range "0" "1"⟩]

def Protocol.owner : Protocol → String
  | .channel => "Chan"
  | _ => "State"

def Protocol.tySites : Protocol → List (Nat × Nat × Check.Ty)
  | .alternating =>
    [(337,338,.int),(341,342,.int),(506,511,.set (.int)),(506,507,.int),(510,511,.int),
     (550,605,.def_ 1),(572,577,.int),(586,591,.int),(692,702,.range "0" "1"),(692,696,.def_ 1),
     (692,716,.bool),(706,710,.def_ 1),(706,716,.range "0" "1"),(726,773,.def_ 1),
     (735,739,.def_ 1),(747,748,.def_ 0),(757,771,.int),(757,758,.int),(761,765,.def_ 1),
     (761,771,.range "0" "1"),(835,839,.def_ 1),(835,859,.bool),(835,845,.range "0" "1"),
     (849,859,.range "0" "1"),(849,853,.def_ 1),(869,920,.def_ 1),(878,882,.def_ 1),
     (891,901,.range "0" "1"),(891,895,.def_ 1),(909,913,.def_ 1),(909,918,.def_ 0),
     (982,986,.def_ 1),(982,992,.range "0" "1"),(982,1006,.bool),(996,1000,.def_ 1),
     (996,1006,.range "0" "1"),(1016,1050,.def_ 1),(1025,1029,.def_ 1),(1038,1042,.def_ 1),
     (1038,1048,.range "0" "1"),(1131,1135,.def_ 1),(1152,1153,.def_ 0),(1170,1174,.def_ 1),
     (1200,1204,.def_ 1)]
  | .wire =>
    [(402,403,.int),(406,407,.int),(418,419,.int),(422,423,.int),(500,505,.set (.int)),
     (500,501,.int),(504,505,.int),(508,536,.def_ 1),(531,534,.int),(595,603,.range "0" "1"),
     (595,615,.bool),(595,599,.def_ 1),(607,611,.def_ 1),(607,615,.range "0" "1"),
     (641,680,.def_ 1),(650,654,.def_ 1),(666,667,.int),(666,678,.int),(670,674,.def_ 1),
     (670,678,.range "0" "1"),(738,746,.range "0" "1"),(738,742,.def_ 1),(738,758,.bool),
     (750,754,.def_ 1),(750,758,.range "0" "1"),(768,802,.def_ 1),(777,781,.def_ 1),
     (788,800,.int),(788,789,.int),(792,800,.range "0" "1"),(792,796,.def_ 1),(857,861,.def_ 1),
     (870,874,.def_ 1)]
  | .channel =>
    [(339,340,.int),(343,344,.int),(355,356,.int),(359,360,.int),(471,472,.int),
     (471,476,.set (.int)),(475,476,.int),(479,522,.def_ 2),(493,520,.def_ 1),(515,518,.int),
     (590,599,.def_ 1),(590,603,.range "0" "1"),(590,594,.def_ 2),(590,620,.bool),
     (607,611,.def_ 2),(607,616,.def_ 1),(607,620,.range "0" "1"),(630,705,.def_ 2),
     (639,643,.def_ 2),(651,703,.def_ 1),(660,669,.def_ 1),(660,664,.def_ 2),(676,677,.def_ 0),
     (684,701,.int),(684,685,.int),(688,697,.def_ 1),(688,701,.range "0" "1"),(688,692,.def_ 2),
     (761,774,.range "0" "1"),(761,770,.def_ 1),(761,791,.bool),(761,765,.def_ 2),
     (778,782,.def_ 2),(778,791,.range "0" "1"),(778,787,.def_ 1),(801,868,.def_ 2),
     (810,814,.def_ 2),(822,866,.def_ 1),(831,835,.def_ 2),(831,840,.def_ 1),(847,848,.int),
     (847,864,.int),(851,864,.range "0" "1"),(851,855,.def_ 2),(851,860,.def_ 1),
     (949,953,.def_ 2),(959,960,.def_ 0),(977,981,.def_ 2)]

def Protocol.patSites : Protocol → List (Nat × Nat × Check.Ty)
  | .alternating =>
    [(497,502,.int),(513,517,.def_ 0),(525,529,.def_ 0),(1121,1122,.def_ 0)]
  | .wire =>
    [(482,485,.def_ 0),(493,496,.int),(629,632,.def_ 0)]
  | .channel =>
    [(453,456,.def_ 0),(464,467,.int),(939,940,.def_ 0)]

def Protocol.resSites : Protocol → List (Nat × Nat × Check.Res)
  | .alternating =>
    [(558,563,.local_ "s_bit"),(572,577,.local_ "s_bit"),(586,591,.local_ "s_bit"),
     (593,597,.local_ "sent"),(599,603,.local_ "rcvd"),(747,748,.local_ "d"),
     (1136,1151,.fn "State::c_snd_new_value"),(1152,1153,.local_ "d"),
     (1175,1184,.fn "State::c_rcv_msg"),(1205,1214,.fn "State::c_rcv_ack"),
     (1309,1320,.fn "State::init"),(1333,1344,.fn "State::next"),
     (1374,1390,.fn "State::c_rcv_msg"),(1405,1421,.fn "State::c_rcv_ack")]
  | .wire =>
    [(516,519,.local_ "val"),(521,524,.local_ "rdy"),(531,534,.local_ "rdy"),
     (656,659,.local_ "val"),(862,866,.fn "State::send"),(875,878,.fn "State::rcv"),
     (952,963,.fn "State::init"),(976,987,.fn "State::next")]
  | .channel =>
    [(500,503,.local_ "val"),(505,508,.local_ "rdy"),(515,518,.local_ "rdy"),
     (676,677,.local_ "d"),(954,958,.fn "State::send"),(959,960,.local_ "d"),
     (982,985,.fn "State::rcv"),(1068,1079,.fn "State::init"),(1092,1103,.fn "State::next")]

def Hits {α} (m : Std.HashMap (Nat × Nat × Nat) α) : List (Nat × Nat × α) → Prop
  | [] => True
  | (i,j,x)::xs => m.get? (0,i,j) = some x ∧ Hits m xs

def Helpers (st : Check.St) (id : Nat) : List SFn → Prop
  | [] => True
  | f::fs =>
    let k := "State::" ++ f.name.text
    st.fnDefs.get? k = some (f,0) ∧
    st.callables.get? k = some (.action (.def_ id :: f.params.map fun _ => .def_ 0) (.def_ id)) ∧
    Helpers st id fs

structure Tables (p : Protocol) (st : Check.St) : Prop where
  entries : st.model.entries = p.source.model.entries
  effects : st.effects = []
  ops : st.fxOps = []
  clear : st.opaqueTys = []
  bases : st.atomBases = []
  state : st.stateTy = some (.def_ p.id)
  data : st.types[0]? = some ⟨"Data",.atoms p.atoms⟩
  record : st.types[1]? = some ⟨p.owner,.struct p.fields⟩
  unit : st.typeUnits[1]? = some 0
  outer : p = .channel →
    st.types[2]? = some ⟨"State",.struct [⟨"chan",.def_ 1⟩]⟩ ∧ st.typeUnits[2]? = some 0
  lo : st.boundExprs.get? "0" = some (RangeState.lit 0 p.bounds.lower,0,false)
  hi : st.boundExprs.get? "1" = some (RangeState.lit 1 p.bounds.upper,0,false)
  mono : st.monoTy = ∅
  patterns : st.monoPat = ∅
  resolutions : st.monoRes = ∅
  wants : st.monoWant = ∅
  want : st.wantAt = ∅
  types : Hits st.tyAt p.tySites
  binders : Hits st.patTy p.patSites
  refs : Hits st.resAt p.resSites
  first : st.fnDefs.get? "State::init" = some (p.source.start,0)
  later : st.fnDefs.get? "State::next" = some (p.source.step,0)
  calls : Helpers st p.id p.source.helpers
  lookup : p = .alternating → ∃ final,
    (Check.findSpec (path "main" 1482)).run { st with cur := 0 } =
    .ok ((AB.main,0),final)

end Pipeline.Surface.Tr.ThreeData
