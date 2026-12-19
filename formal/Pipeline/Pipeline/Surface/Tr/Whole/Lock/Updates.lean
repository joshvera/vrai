import Pipeline.Surface.Tr.Whole.Lock.Initial

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)

/-! Four writes in the match. L0 and Cs inherit the lock, L1 and L2
write it explicitly before pc. Both use the same record update rule. -/

def caller (st : Check.St) := (nextRef.caller st).bind "p"
def own (st : Check.St) : Cx :=
  { st, unit := 0, key := "State::step", fn := "State::step", self := some "self",
    locals := [("p","State::step.p")], stack := ["State::step","State::next"], reserved := (caller st).live }

abbrev Choice := Env.extend "next.p" .int
abbrev Step := Choice.extend "State::step.p" .int
abbrev scrutinee := Pipeline.Surface.Tr.generated "s"
abbrev Branch := Step.extend scrutinee Pc
def base : Tm .empty Branch State := ⟨.var "self",.var rfl⟩
def pid : Tm .empty Branch .int := ⟨.var "State::step.p",.var rfl⟩
def updated (i : Nat) := Tm.mapUpdate (Tm.fst base) pid (phase i)
def value (i : Nat) (n : Option Int) :=
  Tm.pair (updated i) (match n with | none => Tm.snd base | some j => Tm.intLit j)
def unlocked := Tm.eq (Tm.snd base) (Tm.intLit 1)

variable {st : Check.St} {k : Nat}

theorem Sites.branch (h : Sites st) : Scope (own st) Branch := ⟨h,rfl,rfl,rfl⟩

structure Write (s x i : Nat) (v : String) (n : Option Int) : Prop where
  state : types.lookup (s,x+23) = some (.def_ 1)
  base : types.lookup (x,x+4) = some (.def_ 1)
  map : types.lookup (x,x+7) = some MapField
  builtin : resolutions.lookup (x+8,x+14) = some none
  localP : resolutions.lookup (x+15,x+15+1) = some (some (.local_ "p"))
  ctor : resolutions.lookup (x+18,x+18+2) = some (some (.ctor (.def_ 0) i))
  width : v.utf8ByteSize = 2
  index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3
  literal : n = none ∨ types.lookup (x-7,x-7+1) = some .int

variable {s x i : Nat} {v : String} {n : Option Int}

theorem Sites.update (h : Sites st) (w : Write s x i v n) :
    trDest (k+7) .empty Branch (own st) MapField MapTy (Lock.update x v) = .ok (updated i) := by
  have c := h.branch
  have ty : (own st).checkTy (pc x).sp = .ok MapField := by
    rw [Cx.checkTy,c.unit]; erw [c.sites.read w.map]; rfl
  have arg : trAt (k+3) .empty Branch (own st) Pc (tag v (x+18)) = .ok (Lock.phase i) := by
    rw [trAt.eq_def]
    change (do let a ← tr (k+2) .empty Branch (own st) (tag v (x+18)); a.at Pc "an expression") = _
    rw [c.sites.phase c.unit w.ctor w.width w.index]; rfl
  have p : trAt (k+3) .empty Branch (own st) .int (Lock.localVar "p" (x+15)) = .ok pid := by
    rw [trAt.eq_def]
    change (do let a ← tr (k+2) .empty Branch (own st) (Lock.localVar "p" (x+15)); a.at .int "an expression") = _
    rw [c.sites.localVar c.unit w.localP rfl (w := "State::step.p") rfl (Δ := Branch) rfl]; rfl
  have op : tr (k+5) .empty Branch (own st) (Lock.update x v) = .ok ⟨MapTy,updated i⟩ := by
    rw [Lock.update,tr,c.sites.plain.want]
    rw [trMethod] <;> try solve | simp [pc]
    simp only [ty,c.pc (k := k) w.base,Bind.bind,Except.bind]
    erw [c.sites.lookup w.builtin]
    change (do
      let key ← trAt (k+3) .empty Branch (own st) .int (Lock.localVar "p" (x+15))
      let val ← trAt (k+3) .empty Branch (own st) Pc (tag v (x+18))
      return (⟨MapTy,Tm.mapUpdate (Tm.fst base) key val⟩ : STm .empty Branch)) = _
    rw [p,arg]; rfl
  rw [trDest,c.sites.plain.want]
  change trAt (k+6) .empty Branch (own st) MapTy (Lock.update x v) = _
  rw [trAt.eq_def]
  change (do let a ← tr (k+5) .empty Branch (own st) (Lock.update x v); a.at MapTy "an expression") = _
  rw [op]; rfl

theorem Sites.write (h : Sites st) (w : Write s x i v n) :
    trA (k+10) .empty Branch (own st) _ (Alg.act .empty State) (Out.top State) (changeState s x v n) =
      .ok (Ta.ret (value i n)) := by
  have c := h.branch
  have layout := c.sites.record w.state c.unit
  have hit := h.update (k := k) w
  have read := c.atSelf (k := k+6) (s+9)
  have row : Families.Records.Row (k+7) (own st) (writes x v n) (ts := [MapTy,.int]) (some base)
      0 fields [MapTy,.int] [⟨MapTy,updated i⟩,⟨.int,match n with | none => Tm.snd base | some j => Tm.intLit j⟩] := by
    cases n with
    | none => exact .cons (.explicit (x := ident "pc" (x-4)) rfl hit) (.cons (.inherited rfl rfl rfl) .nil)
    | some j =>
      have lit := c.sites.bit (Δ := Branch) (k := k+4) j c.unit (w.literal.resolve_left (by simp))
      exact .cons (.explicit (x := ident "pc" (x-4)) rfl hit)
        (.cons (.explicit (x := ident "lock" (x-13)) rfl lit) .nil)
  have body := Families.Records.update layout read rfl row (path "Self" s) []
  rw [trA.eq_def]
  change (do let a ← tr (k+9) .empty Branch (own st) (changeState s x v n)
             (Out.top (Φ := .empty) State).k Branch a) = _
  erw [body]; cases n <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
