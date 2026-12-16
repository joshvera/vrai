import Pipeline.Surface.Tr.ThreeData.Tables

namespace Pipeline.Surface.Tr.ThreeData
open _root_.Surface TypedTLA
open Fragment.Witness (ident path ref ty receiver)

open Fragment.Preservation.Extension

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {p : Protocol} {st : Check.St}

private theorem emptyHit {α β : Type} [BEq α] [Hashable α] (k : α) :
    (∅ : Std.HashMap α β).get? k = none := by simp

theorem Tables.domain (h : Tables p st) (cx : Cx) (eq : cx.st = st) (Γ : TyEnv) (k : Nat) :
    typeDom (k+2) .empty Γ cx (.def_ 0) = .ok ⟨.set .atom,
      setLit .atom (match p with
        | .alternating => [Tm.atomLit 0,Tm.atomLit 1]
        | _ => [Tm.atomLit 0,Tm.atomLit 1,Tm.atomLit 2])⟩ := by
  rw [typeDom]
  simp only [eq,h.data]
  change tyDom (k+1) .empty Γ cx (.def_ 0) = _
  rw [tyDom]
  simp only [eq,h.data,h.bases]
  cases p <;> rfl

-- Normalize the three concrete tuple layouts at dependent arguments.
private theorem chanAt (fuel : Nat) (Γ : TyEnv) (cx : Cx) (e : SExpr) :
    trAt fuel .empty Γ cx (Front.tupTy [.atom,.int,.int]) e =
      trAt fuel .empty Γ cx (.pair .atom (.pair .int .int)) e := rfl

private theorem selfVar (S : Ty) :
    Tm.var (Φ := .empty) (Γ := Pipeline.Model.selfTy S) "self" =
      .ok ⟨S,⟨.var "self",.var rfl⟩⟩ := rfl

private theorem selfUnderDraw (S : Ty) :
    Tm.var (Φ := .empty) (Γ := (Pipeline.Model.selfTy S).extend "next.d" .atom) "self" =
      .ok ⟨S,⟨.var "self",.var rfl⟩⟩ := rfl

private theorem abAt (fuel : Nat) (Γ : TyEnv) (cx : Cx) (e : SExpr) :
    trAt fuel .empty Γ cx (Front.tupTy [.int,.int,.int,.atom,.atom]) e =
      trAt fuel .empty Γ cx (.pair .int (.pair .int (.pair .int (.pair .atom .atom)))) e := rfl

private theorem outerAt (fuel : Nat) (Γ : TyEnv) (cx : Cx) (e : SExpr) :
    trAt fuel .empty Γ cx (Front.tupTy [Front.tupTy [.atom,.int,.int]]) e =
      trAt fuel .empty Γ cx (.pair .atom (.pair .int .int)) e := rfl

private theorem selfInChannel (S : Ty) :
    Tm.var (Φ := .empty) (Γ := ((Pipeline.Model.selfTy S).extend "next.d" .atom).extend "State::send.d" .atom) "self" =
      .ok ⟨S,⟨.var "self",.var rfl⟩⟩ := rfl

private theorem selfInAB (S : Ty) :
    Tm.var (Φ := .empty) (Γ := ((Pipeline.Model.selfTy S).extend "next.d" .atom).extend "State::c_snd_new_value.d" .atom) "self" =
      .ok ⟨S,⟨.var "self",.var rfl⟩⟩ := rfl

private theorem selfInWire (S : Ty) :
    Tm.var (Φ := .empty) (Γ := (Pipeline.Model.selfTy S).extend "State::send.val" .atom) "self" =
      .ok ⟨S,⟨.var "self",.var rfl⟩⟩ := rfl

private theorem unwrap {Γ} (x : Tm .empty Γ (.pair .atom (.pair .int .int))) :
    Tm.field [Front.tupTy [.atom,.int,.int]] 0 x =
      .ok ⟨.pair .atom (.pair .int .int),x⟩ := rfl

-- Expose just the finite lookups at the source sites. In particular the
-- outer record slot exists only for the wrapped channel.
local macro "read_sites " h:ident : tactic =>
  `(tactic| (
    have dom := Tables.domain $h
    rcases ($h) with ⟨_,_,_,_,_,state,data,record,_,outer,lo,hi,_,_,_,_,_,ts,ps,rs,_,_,cs,_⟩
    simp only [Protocol.id,Protocol.tySites,Protocol.patSites,Protocol.resSites,Hits,
      Protocol.source,AB.source,Wire.source,Channel.source,Helpers,AB.c_snd_new_value,
      AB.c_rcv_msg,AB.c_rcv_ack,Wire.send,Wire.rcv,Channel.send,Channel.rcv,method,ident,
      String.reduceAppend,Protocol.atoms,Protocol.fields,Protocol.owner,Protocol.bounds,Protocol.lower,
      Protocol.state,true_implies, List.map_cons,List.map_nil] at ts ps rs cs state data record lo hi ⊢
    try obtain ⟨wrapper,wu⟩ := outer rfl
    revert ts ps rs cs
    simp only [and_imp]
    intros))

-- Reduce the action translator with those lookups. Only the typed witness
-- is inferred. Its erased action must match the independent target by rfl.
local macro "reduce_action" : tactic =>
  `(tactic| (
    simp only [
      *,emptyHit,Steps.act,AB.start,Wire.start,Channel.start,method,build,draw,
      Front.lay,Front.layAll,List.map_cons,List.map_nil,show "d".utf8ByteSize = 1 from rfl,
      show "s_bit".utf8ByteSize = 5 from rfl,show "sent".utf8ByteSize = 4 from rfl,
      show "rcvd".utf8ByteSize = 4 from rfl,show (Check.Ty.def_ 1 == .nat) = false from rfl,trA,
      trAny,dataB,bitB,mapsBinder,binderDom,Cx.patTyRec,Option.orElse,path,ident,Nat.reduceAdd,
      Pattern.sp,show "val".utf8ByteSize = 3 from rfl,show "rdy".utf8ByteSize = 3 from rfl,
      OrElse.orElse,bindPat,setElem,STm.at,Tm.at?,Cx.bind,Cx.bindVar,wrapLetsA,dite_true,Tm.cast,
      Cx.freshScope,Cx.live,Option.toList_some,List.nil_append,List.append_nil,
      List.cons_append,
      show ["self"].any (fun v => "State::send.".toList.isPrefixOf v.toList) = false from rfl,
      show ["next.d","self"].any
        (fun v => "State::send.".toList.isPrefixOf v.toList) = false from rfl,
      show ["next.d","self"].any
        (fun v => "State::c_snd_new_value.".toList.isPrefixOf v.toList) = false from rfl,
      Cx.name,Cx.wantAtRec,trAt,tr,bvAt,Cx.tyAtRec,trBlockA,Option.bind,Front.layDepth,Cx.checkTy,
      Cx.structFields,Cx.lay,List.mapM_cons,List.mapM_nil,trFields,List.zip_cons_cons,
      List.zip_nil_left,List.zipIdx_cons,List.zipIdx_nil,String.reduceAppend,List.find?,
      List.lookup_cons,trDest,trPath,Cx.res,Cx.resAtRec,ref,Bool.and_false,natDest,natNested,
      mentionsNat,show (Check.Ty.def_ 0 == .nat) = false from rfl,
      show (Check.Ty.range "0" "1" == .nat) = false from rfl,Expr.sp,Option.isSome,
      String.reduceBEq,Bool.false_eq_true,Bool.not_false,ite_true,ite_false,↓reduceIte,bind,
      Except.bind,pure,Except.pure,List.contains_nil,chanAt,AB.step,Wire.step,Channel.step,
      Cx.checkedState,receiver,invoke,selfAt,get,binary,RangeState.lit,List.isEmpty,
      Option.isNone_some,Cx.bindState,Bool.not_true,Bool.false_and,calledAction,List.lookup_nil,
      List.contains_cons,Bool.or_false,show "send".utf8ByteSize = 4 from rfl,
      show "rcv".utf8ByteSize = 3 from rfl,show "c_snd_new_value".utf8ByteSize = 15 from rfl,
      show "c_rcv_msg".utf8ByteSize = 9 from rfl,show "c_rcv_ack".utf8ByteSize = 9 from rfl,
      show (_root_.Surface.FnKind.action == .action) = true from rfl,inlineA,actionOf,bindParamsA,
      List.drop_succ_cons,List.drop_zero,show (Check.Ty.def_ 2 == .nat) = false from rfl,selfVar,
      selfUnderDraw,trBinary,readsHandler,List.findIdx?_cons,List.findIdx?_nil,Option.map,
      show (none <|> none : Option (Signedness × IntWidth)) = none from rfl,abAt,outerAt,
      selfInChannel,selfInAB,selfInWire,Tm.field,unwrap,fairness,weak,qualified,Nat.reduceSub,
      pathKey]
    refine ⟨_,rfl,?_⟩
    rfl))

-- Expose stepIn while the function body is still abstract. With a concrete
-- body, kernel conversion can unfold the translator's entire fuel recursion.
private theorem openInit (st : Check.St) (S : Ty) (f : SFn) (Γ : TyEnv) :
    stepActOf st S (f,0,"State::init") Γ false =
    (let .mk ss e _ := f.body
     let cx : Cx :=
       {st, unit := 0, fn := f.name.text, key := "State::init", stack := [f.name.text]}
     trBlockA 1000 .empty Γ cx _ (Alg.act .empty S) (Out.top S) ss e) := by
  rfl

private theorem openNext (st : Check.St) (S : Ty) (f : SFn) (Γ : TyEnv)
    (q : SelfParam) (eq : f.selfParam = some q) (no : st.effects = []) :
    stepActOf st S (f,0,"State::next") Γ true =
    (let .mk ss e _ := f.body
     let cx : Cx :=
       {st, unit := 0, fn := f.name.text, key := "State::next", stack := [f.name.text],
        self := some "self"}
     trBlockA 1000 .empty Γ cx _ (Alg.act .empty S) (Out.top S) ss e) := by
  simp only [stepActOf,stepIn,Cx.checkedState,no,eq,Cx.bindState,List.isEmpty,
    Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]
  rfl

theorem Tables.init (h : Tables p st) :
    ∃ a : Initial p.state, stepActOf st p.state (p.source.start,0,"State::init")
      (fun _ => none) false = .ok a ∧ a.a = p.initial := by
  rw [openInit]
  cases p <;> read_sites h <;> reduce_action

theorem Tables.step (h : Tables p st) :
    ∃ a : Step p.state, stepActOf st p.state (p.source.step,0,"State::next")
      (Pipeline.Model.selfTy p.state) true = .ok a ∧ a.a = p.next := by
  have receiver : ∃ q, p.source.step.selfParam = some q := by cases p <;> exact ⟨_,rfl⟩
  obtain ⟨q,eq⟩ := receiver
  rw [openNext _ _ _ _ q eq h.effects]
  cases p <;> read_sites h <;> reduce_action

theorem Tables.generated (h : Tables p st) :
    ∃ v : Pred p.state, typeOkOf st (.def_ p.id) p.state 0 = .ok (some v) ∧ v.e = p.invariant := by
  cases p <;> read_sites h
  all_goals
    simp only [typeOkOf]
    repeat' (rw [tyOk]; simp only [
      *,typeOkOf,List.contains_nil,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil,Cx.lay,
      Front.layDepth,Front.lay,Front.layAll,List.zipIdx_cons,List.zipIdx_nil,List.filterMap_cons,
      List.filterMap_nil,id_eq,andsO,trBound,RangeState.lit,natNested,mentionsNat,Nat.reduceAdd,
      show (0 != 0 : Bool) = false from rfl,bind,Except.bind,pure,Except.pure,Option.bind,
      ↓reduceIte,Bool.false_eq_true,Bool.and_false,emptyHit,trAt,tr,Cx.tyAtRec,Cx.wantAtRec,bvAt,
      OrElse.orElse,Option.orElse,STm.at,Tm.at?,Tm.cast])
    refine ⟨_,rfl,?_⟩
    rfl

theorem Tables.fair (h : Tables .alternating st) :
    ∃ fs, trFair Protocol.alternating.state 1000 (Pipeline.Model.selfTy Protocol.alternating.state)
      {st, unit := 0, fn := "fair", self := some "self"} fairness = .ok fs ∧
        fs.map (fun f => (f.strong,f.act.a)) = [(false,AB.message),(false,AB.acknowledge)] := by
  read_sites h
  simp only [trFair,fairness,weak,ref,path,qualified,ident,Nat.reduceSub,Nat.reduceAdd]
  repeat' (rw [trFairIn]; simp only [List.mapM_cons,List.mapM_nil,bind,Except.bind,pure,Except.pure])
  reduce_action

end Pipeline.Surface.Tr.ThreeData
