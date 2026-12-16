import Pipeline.Surface.Tr.Expr

/-! Differential fuel controls for #361. Supply resolved translator inputs, as in
PreservationTest. The same generator also runs against the pre-PR Expr module. -/

namespace Pipeline.Surface.Tr.MatchFuel
open TypedTLA
open Pipeline.Surface.Front (CTy)
open _root_.Surface (Pattern Arm)

private def path (x : String) : _root_.Surface.Path := ⟨[⟨x,⟨30,31⟩⟩],⟨30,31⟩⟩
private def varPat (x : String) : Pattern := .mk (.path (path x)) ⟨30,31⟩
private def wild : Pattern := .mk .wild ⟨21,22⟩
private def pos (name : String) (ps : List Pattern) : Pattern :=
  .mk (.positional (path name) ps) ⟨21,32⟩
private def named (fs : List (String × Option Pattern)) (rest := false) : Pattern :=
  .mk (.named (path "C") (fs.map fun (x,p) => (⟨x,⟨25,26⟩⟩,p)) rest) ⟨21,32⟩
private def either (a b : Pattern) : Pattern := .mk (.or [a,b]) ⟨21,32⟩

private structure Shape where
  label : String
  ty : CTy
  pats : List Pattern
  -- Where present, use the actual bound integer in this arm.
  readAt : Option Nat
  -- First accepted remaining fuel at 1943249e for each of four body modes,
  -- first as a let initializer, then as a step. 26 means no success through
  -- 25 (unsupported bit-vector pattern). Replaying this file with that Expr
  -- must give zero losses and zero additions, including at interior budgets.
  minimum : List Nat

private def shapes : List Shape :=
  let opt : CTy := .option .int
  let y := varPat "y"
  let nonePat := varPat "None"
  let somePat := pos "Some" [y]
  let a := varPat "A"
  let b := varPat "B"
  let pair := pos "C" [varPat "x",y]
  let fields := named [("x",none),("y",none)]
  let zero := Pattern.mk (.int 0) ⟨24,25⟩
  [⟨"wild",opt,[wild],none, [7,10,10,13,6,8,8,11]⟩,
   ⟨"path",.int,[y],some 0, [8,11,11,14,7,10,10,13]⟩,
   ⟨"bool",.bool,[.mk (.bool true) ⟨21,25⟩,wild],none, [8,10,11,14,7,9,10,13]⟩,
   ⟨"int",.int,[zero,wild],none, [8,10,11,14,7,9,10,13]⟩,
   ⟨"bitVec",.bv false 8,[.mk (.bitVec "0u8") ⟨21,24⟩,wild],none, [26,26,26,26,26,26,26,26]⟩,
   ⟨"tuple",.tuple [.int,.int],[.mk (.tuple [wild,y]) ⟨21,27⟩],some 0, [9,11,11,14,8,10,10,13]⟩,
   ⟨"nullary",opt,[nonePat,wild],none, [8,10,11,14,6,8,8,11]⟩,
   ⟨"ignored",opt,[pos "Some" [wild],wild],none, [9,10,11,14,6,8,8,11]⟩,
   ⟨"bound",opt,[somePat,wild],none, [9,10,11,14,7,9,8,13]⟩,
   ⟨"read",opt,[somePat,nonePat],some 0, [9,11,11,14,8,10,8,13]⟩,
   ⟨"reverse",opt,[nonePat,somePat],some 1, [10,10,12,15,8,8,11,14]⟩,
   ⟨"literal payload",opt,[pos "Some" [zero],wild],none, [9,10,11,14,8,9,10,13]⟩,
   ⟨"nested",.option opt,[pos "Some" [somePat],wild],some 0, [12,12,12,14,11,11,11,13]⟩,
   ⟨"mixed",opt,[pos "Some" [zero],somePat,nonePat],some 1, [10,10,12,15,9,9,11,14]⟩,
   ⟨"or",opt,[either nonePat (pos "Some" [wild])],none, [9,12,12,15,6,8,8,11]⟩,
   ⟨"tuple bound",.tuple [.int,.int],[.mk (.tuple [varPat "x",y]) ⟨21,27⟩],some 0, [9,11,11,14,8,10,10,13]⟩,
   ⟨"variant wild",.def_ 1,[wild],none, [7,10,10,13,6,8,8,11]⟩,
   ⟨"positional first",.def_ 1,[pos "C" [y,wild],a,b],some 0, [10,11,12,15,8,10,8,14]⟩,
   ⟨"or bound",.def_ 3,[either pair (pos "D" [varPat "x",y])],some 0, [12,13,13,16,9,12,12,15]⟩,
   ⟨"single ctor",.def_ 2,[pair],some 0, [10,11,11,14,9,10,10,13]⟩,
   ⟨"positional",.def_ 1,[pair,wild],some 0, [10,11,11,14,9,10,9,13]⟩,
   ⟨"positional last",.def_ 1,[a,b,pair],some 2, [12,12,13,16,9,9,12,15]⟩,
   ⟨"shorthand",.def_ 1,[fields,wild],some 0, [10,11,11,14,9,10,9,13]⟩,
   ⟨"renamed",.def_ 1,[named [("x",some y),("y",some wild)],wild],some 0, [10,11,11,14,8,10,8,13]⟩,
   ⟨"rest",.def_ 1,[named [("y",none)] true,wild],some 0, [9,11,11,14,8,10,8,13]⟩,
   ⟨"named literal",.def_ 1,[named [("x",some zero),("y",none)],wild],some 0, [10,11,11,14,9,10,10,13]⟩,
   ⟨"or then bind",.def_ 1,[either a b,fields],some 1, [13,13,14,17,9,9,12,15]⟩,
   ⟨"nested or",.def_ 1,[either a (either b (pos "C" [wild,wild]))],none, [10,13,13,16,6,8,8,11]⟩]

private def context (ty : CTy) : Cx :=
  let c : _root_.Surface.Check.Ctor := ⟨"C",[⟨"x",.int⟩,⟨"y",.int⟩]⟩
  let types : Array _root_.Surface.Check.TypeDef :=
    #[⟨"S",.struct [⟨"o",ty⟩]⟩, ⟨"V",.variant [⟨"A",[]⟩,⟨"B",[]⟩,c]⟩, ⟨"W",.variant [c]⟩,
      ⟨"U",.variant [c,{ c with name := "D" }]⟩]
  let st : _root_.Surface.Check.St := { units := #[], model := default, types }
  { st := { st with tyAt := st.tyAt.insert (0,8,40) .int |>.insert (0,14,20) ty
                      |>.insert (0,14,18) (.def_ 0)
                    resAt := st.resAt.insert (0,30,31) (.local_ "y") }
    unit := 0, fn := "f", self := some "self" }

private def one : SExpr := .mk (.int 1) ⟨35,36⟩

-- Modes 0 to 3 use plain bodies, add one to the first or last body, or add twice to all.
private def arms (s : Shape) (mode : Nat) : List Arm :=
  s.pats.zipIdx.map fun (p,i) =>
    let v : SExpr := if s.readAt == some i then .mk (.path (path "y")) ⟨30,31⟩ else one
    let add (x : SExpr) : SExpr := .mk (.binary .add x one) ⟨30,36⟩
    let body := if mode == 3 then add (add v)
      else if (mode == 1 && i == 0) || (mode == 2 && i+1 == s.pats.length) then add v else v
    .mk p body ⟨21,36⟩

private def accepts (s : Shape) (action : Bool) (mode k n : Nat) : Bool := Id.run do
  let cx := context s.ty
  let .ok state := cx.lay (.def_ 0) | return false
  let Δ := TyEnv.extend (fun _ => none) "self" state
  let o : SExpr := .mk (.field (.mk .selfValue ⟨14,18⟩) ⟨"o",⟨19,20⟩⟩) ⟨14,20⟩
  let e : SExpr := .mk (.match_ o (arms s mode)) ⟨8,40⟩
  let bind (x : String) (v : SExpr) : SStmt := .let_ (varPat x) none v ⟨0,41⟩
  let ss := (List.range n).map fun i => bind s!"a{i}" one
  if action then
    return (trBlockA k .empty Δ cx _ (Alg.act .empty .int) (Out.top .int) ss e).isOk
  return (trBlockA k .empty Δ cx _ (Alg.act .empty state) (Out.top state)
    (ss ++ [bind "result" e]) (.mk .selfValue ⟨42,46⟩)).isOk

-- Two fuel units per let. Vary the parity of the initial budget to cover
-- every remaining budget from 4 to 25 with zero to ten leading lets.
#eval show IO Unit from do
  let mut kept := 0
  let mut added := 0
  let mut lost := 0
  let mut total := 0
  for s in shapes do
    unless s.minimum.length == 8 do throw (IO.userError s!"missing baseline for {s.label}")
    for low in s.minimum, i in [:8] do
      let action := decide (i >= 4)
      let mode := i % 4
      for r in [4:26] do
        let k := 24 + r % 2
        let n := (25 - r) / 2
        let ok := accepts s action mode k n
        total := total + 1
        if r >= low then
          if ok then kept := kept + 1
          else
            if lost == 0 then
              IO.println s!"first loss: {s.label}, action={action}, mode={mode}, fuel={k}, lets={n}"
            lost := lost + 1
        else if ok then added := added + 1
  IO.println s!"match fuel: {total} cases, {kept} retained, {added} added, {lost} lost"
  unless kept > 0 && lost == 0 do throw (IO.userError "match fuel acceptance regressed")

end Pipeline.Surface.Tr.MatchFuel
