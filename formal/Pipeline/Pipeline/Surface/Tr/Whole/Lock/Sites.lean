import Pipeline.Surface.Tr.Whole.Lock.Source

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)

/-! The fixture walks these same source sites. A missing method resolution
cannot fall through to a built-in. Only update has no function binding. -/
abbrev Rows (α : Type) := List ((Nat × Nat) × α)
def types : Rows Check.Ty :=
  [((439,485),.def_ 1),((451,474),MapField),((482,483),.int),
   ((549,553),.def_ 1),((549,559),.def_ 0),((580,622),.def_ 1),
   ((599,603),.def_ 1),((599,606),MapField),
   ((668,672),.def_ 1),((668,677),Bit),((681,682),.int),
   ((700,751),.def_ 1),((721,722),.int),((728,732),.def_ 1),((728,735),MapField),
   ((784,826),.def_ 1),((803,807),.def_ 1),((803,810),MapField),
   ((846,897),.def_ 1),((867,868),.int),((874,878),.def_ 1),((874,881),MapField),
   ((1041,1045),.def_ 1),((1041,1051),.def_ 0),((1055,1063),.set (.def_ 0)),
   ((1176,1249),.bool),((1199,1200),Proc),((1199,1205),.bool),((1204,1205),Proc),
   ((1210,1247),.bool),((1212,1216),.def_ 1),((1212,1227),.bool),
   ((1231,1235),.def_ 1),((1231,1246),.bool),((1265,1320),.bool),((1266,1300),.bool),
   ((1283,1287),.def_ 1),((1305,1309),.def_ 1),((1305,1314),Bit),
   ((1305,1319),.bool),((1318,1319),.int)]

def resolutions : Rows (Option Check.Res) :=
  [((458,460),some (.ctor (.def_ 0) 0)),((557,558),some (.local_ "p")),
   ((607,613),none),((614,615),some (.local_ "p")),((617,619),some (.ctor (.def_ 0) 1)),
   ((736,742),none),((743,744),some (.local_ "p")),((746,748),some (.ctor (.def_ 0) 2)),
   ((811,817),none),((818,819),some (.local_ "p")),((821,823),some (.ctor (.def_ 0) 3)),
   ((882,888),none),((889,890),some (.local_ "p")),((892,894),some (.ctor (.def_ 0) 0)),
   ((976,980),some (.fn "State::step")),((981,982),some (.local_ "p")),
   ((1049,1050),some (.local_ "p")),((1056,1058),some (.ctor (.def_ 0) 2)),
   ((1060,1062),some (.ctor (.def_ 0) 3)),((1199,1200),some (.local_ "i")),
   ((1204,1205),some (.local_ "j")),((1217,1224),some (.fn "State::lock_cs")),
   ((1225,1226),some (.local_ "i")),((1236,1243),some (.fn "State::lock_cs")),
   ((1244,1245),some (.local_ "j")),((1288,1295),some (.fn "State::lock_cs")),
   ((1296,1297),some (.local_ "p"))]

def patterns := [465,961,1180,1189,1273]

structure Sites (st : Check.St) : Prop extends Tables st where
  monoRes : st.monoRes = {}
  monoPat : st.monoPat = {}
  ty : ∀ i j t, types.lookup (i,j) = some t → st.tyAt.get? (0,i,j) = some t
  res : ∀ i j r, resolutions.lookup (i,j) = some r → st.resAt.get? (0,i,j) = r
  pat : ∀ i ∈ patterns, st.patTy.get? (0,i,i+1) = some Proc
  stepDef : st.fnDefs.get? "State::step" = some (step free,0)
  stepSig : st.callables.get? "State::step" = some (.action [.def_ 1,Proc] (.def_ 1))
  noOp : st.fxOps.lookup "State::step" = none
  helperDef : st.fnDefs.get? "State::lock_cs" = some (helper,0)
  helperSig : st.callables.get? "State::lock_cs" = some (.fn [.def_ 1,Proc] .bool)

variable {cx : Cx} {st : Check.St} {k : Nat} {Δ : TyEnv}

theorem Sites.read (h : Sites cx.st) {i j t} (site : types.lookup (i,j) = some t) :
    cx.tyAtRec 0 ⟨i,j⟩ = some t := by
  simp [Cx.tyAtRec,h.mono,show cx.st.tyAt[(0,i,j)]? = _ from h.ty i j t site]

theorem Sites.lookup (h : Sites cx.st) {i j r} (site : resolutions.lookup (i,j) = some r) :
    cx.resAtRec 0 ⟨i,j⟩ = r := by
  simp [Cx.resAtRec,h.monoRes,show cx.st.resAt[(0,i,j)]? = _ from h.res i j r site]

theorem Sites.binderDom (h : Sites cx.st) {x} (pat : x ∈ patterns) (unit : cx.unit = 0) :
    Tr.binderDom (k+6) .empty Δ cx ⟨x,x+1⟩ (.type (Witness.ty "Proc" (x+3))) =
      .ok (⟨.set .int,domain⟩,Proc,true) := by
  have hit : cx.patTyRec 0 ⟨x,x+1⟩ = some Proc := by
    simp [Cx.patTyRec,h.monoPat,show cx.st.patTy[(0,x,x+1)]? = _ from h.pat x pat]
  rw [Tr.binderDom,unit,hit]
  simp only [typeDom,tyDom,Tables.bound (cx := cx) (k := k) (Δ := Δ) h.toTables h.lo h.lower,
    Tables.bound (cx := cx) (k := k) (Δ := Δ) h.toTables h.hi h.upper]
  rfl

theorem Sites.record (h : Sites cx.st) {i j} (site : types.lookup (i,j) = some (.def_ 1))
    (unit : cx.unit = 0) : Families.Records.Layout cx ⟨i,j⟩ 1 "State" fields [MapTy,.int] := by
  refine ⟨h.plain.want _,by rw [Cx.checkTy,unit,h.read site]; rfl,?_,h.slot,h.row⟩
  rw [Cx.lay,h.lay]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
