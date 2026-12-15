import Pipeline.Surface.Tr.Preservation.Actions

/-!
Experimental #248. Decide inhabitation of the existing preservation judgment
at the actual source and translator budgets. The payload is a proof, so the
executable checks only constructor tags, names, recorded reads and budgets.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Builder
open _root_.Surface TypedTLA

/-- Body lives in Prop. Lift it to the element universe of Option. -/
abbrev Checked (P : Prop) := Option (PLift P)

variable {P Q R : Prop}

private def test (P : Prop) [Decidable P] : Checked P :=
  if proof : P then some ⟨proof⟩ else none

private def both (x : Checked P) (y : Checked Q) (f : P → Q → R) : Checked R :=
  match x, y with
  | some a, some b => some ⟨f a.down b.down⟩
  | _, _ => none

private theorem test_ok (p : Prop) [Decidable p] : (test p).isSome = true ↔ p := by
  unfold test
  split <;> simp_all

private theorem both_ok (x : Checked P) (y : Checked Q) (f : P → Q → R) :
    (both x y f).isSome = true ↔ x.isSome = true ∧ y.isSome = true := by
  cases x <;> cases y <;> simp [both]

-- The checker types and resolutions have no structural DecidableEq.
private def slot (i : Nat) : (v : Option Check.Ty) → Checked (v = some (.def_ i))
  | some (.def_ j) => (test (j = i)).map fun h => ⟨by rw [h.down]⟩
  | _ => none

private def localName (x : String) : (v : Option Check.Res) → Checked (v = some (.local_ x))
  | some (.local_ y) => (test (y = x)).map fun h => ⟨by rw [h.down]⟩
  | _ => none

private def flagType : (v : E Check.Ty) → Checked (v = .ok .bool)
  | .ok .bool => some ⟨rfl⟩
  | _ => none

private def intType : (v : E Check.Ty) → Checked (v = .ok .int)
  | .ok .int => some ⟨rfl⟩
  | _ => none

private theorem flag_ok {v : E Check.Ty} (h : v = .ok .bool) :
    (flagType v).isSome = true := by
  subst v
  rfl

private theorem int_ok {v : E Check.Ty} (h : v = .ok .int) :
    (intType v).isSome = true := by
  subst v
  rfl

private theorem slot_ok {v i} (h : v = some (Check.Ty.def_ i)) :
    (slot i v).isSome = true := by
  subst v
  simp [slot,test]

private theorem local_ok {v x} (h : v = some (Check.Res.local_ x)) :
    (localName x v).isSome = true := by
  subst v
  simp [localName,test]

variable (id : Nat) (key : String) (cx : Cx) (Δ : TyEnv)

private theorem fallback (x y : Checked P) :
    (x <|> y).isSome = true ↔ x.isSome = true ∨ y.isSome = true := by
  cases x <;> simp

-- Only the initializer's actual sort can open the continuation. Eagerly
-- trying both extended contexts would duplicate work at each declaration.
private def followedBy (x : Checked P) (y : Unit → Checked Q) : Checked (P ∧ Q) :=
  x.bind fun h => (y ()).map fun g => ⟨h.down,g.down⟩

private theorem followedBy_ok (x : Checked P) (y : Unit → Checked Q) :
    (followedBy x y).isSome = true ↔ x.isSome = true ∧ (y ()).isSome = true := by
  cases x <;> simp [followedBy]

/-- Both results visit the same block spine. The selected sort of the
initializer determines the extended environment, never the tail sort. -/
def scalar (id : Nat) (key : String) (cx : Cx) (Δ : TyEnv) (flags : List String) :
    (ty : Ty) → (d k : Nat) → (e : SExpr) → Checked (∃ t, ScalarAt id key cx Δ flags ty d k e t)
  | ty, d+1, k+2, .mk (.block (.mk [] e inner)) sp =>
    (scalar id key cx Δ flags ty d k e).map fun h => ⟨h.down.elim fun _ g => ⟨_,.group sp inner g⟩⟩
  | ty, d+1, k+3, .mk (.block (.mk
          (.let_ (.mk (.path ⟨[x],p⟩) _) ann v _ :: ss) e inner)) outer =>
    (both (both (test (one ⟨[x],p⟩ = some x.text ∧ x.text ≠ "self" ∧
        ann.all (fun a => typeName a == some "Bool") = true))
        (flagType (noteAt .bool cx v.sp ann)) And.intro)
      (followedBy (scalar id key cx Δ flags .bool d k v) fun _ =>
        scalar id key (cx.bind x.text) (Δ.extend (cx.name x.text) .bool)
          (x.text :: flags) ty (d+1) (k+2) (.mk (.block (.mk ss e inner)) outer))
      fun h args => by
        obtain ⟨⟨_,init⟩,⟨_,rest⟩⟩ := args
        exact ⟨_,.bindFlag h.1.1 h.1.2.1 h.1.2.2 h.2 init rest⟩) <|>
    (both (both (test (one ⟨[x],p⟩ = some x.text ∧ x.text ≠ "self" ∧
        ann.all (fun a => typeName a == some "Int") = true))
        (intType (noteAt .int cx v.sp ann)) And.intro)
      (followedBy (scalar id key cx Δ flags .int d k v) fun _ =>
        scalar id key (cx.bind x.text) (Δ.extend (cx.name x.text) .int)
          (x.text :: flags) ty (d+1) (k+2) (.mk (.block (.mk ss e inner)) outer))
      fun h args => by
        obtain ⟨⟨_,init⟩,⟨_,rest⟩⟩ := args
        exact ⟨_,.bindInt h.1.1 h.1.2.1 h.1.2.2 h.2 init rest⟩)
  | .int, _+1, _+1, .mk (.int n) sp =>
    (test (bvAt cx sp = none)).map fun h => ⟨⟨_,.lit n h.down⟩⟩
  | .int, _+2, _+1, .mk (.unary .neg (.mk (.int n) _)) sp =>
    both (test (i64 n = true)) (test (bvAt cx sp = none))
      fun fits plain => ⟨_,.negative n fits plain⟩
  | .int, _+1, _+2, .mk (.path ⟨[x],p⟩) _ =>
    both (localName x.text (cx.resAtRec cx.unit p))
      (test (cx.locals.lookup x.text = some (cx.name x.text) ∧ Δ (cx.name x.text) = some .int))
      fun hit h => ⟨_,.read x hit h.1 h.2⟩
  | .int, _+2, _+3, .mk (.field (.mk .selfValue p) x) _ =>
    both (test (x.text = key ∧ Δ "self" = some .int)) (slot id (cx.tyAtRec cx.unit p))
      fun h hit => ⟨_,.field x h.1 h.2 hit⟩
  | .int, d+1, k+3, .mk (.binary .add l r) sp =>
    both (both (scalar id key cx Δ flags .int d k l) (scalar id key cx Δ flags .int d k r) And.intro)
      (test (bvAt cx l.sp = none ∧ bvAt cx r.sp = none)) fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.op sp true a b h.1 h.2⟩
  | .int, d+1, k+3, .mk (.binary .sub l r) sp =>
    both (both (scalar id key cx Δ flags .int d k l) (scalar id key cx Δ flags .int d k r) And.intro)
      (test (bvAt cx l.sp = none ∧ bvAt cx r.sp = none)) fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.op sp false a b h.1 h.2⟩
  | .bool, _+1, _+1, .mk (.bool b) sp => some ⟨⟨_,.flag sp b⟩⟩
  | .bool, d+1, k+3, .mk (.binary .lt l r) sp =>
    both (both (scalar id key cx Δ flags .int d k l) (scalar id key cx Δ flags .int d k r) And.intro)
      (test (bvAt cx l.sp = none ∧ bvAt cx r.sp = none)) fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.lt sp a b h.1 h.2⟩
  | .bool, d+1, k+3, .mk (.binary .and l r) sp =>
    both (both (scalar id key cx Δ flags .bool d k l) (scalar id key cx Δ flags .bool d k r) And.intro)
      (test (bvAt cx l.sp = none ∧ bvAt cx r.sp = none)) fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.conj sp a b h.1 h.2⟩
  | .bool, d+1, k+2, .mk (.unary .not e) sp =>
    (scalar id key cx Δ flags .bool d k e).map fun h => ⟨h.down.elim fun _ g => ⟨_,.neg sp g⟩⟩
  | .bool, d+1, k+3, .mk (.binary .eq l r) sp =>
    let plain := test (bvAt cx l.sp = none ∧ bvAt cx r.sp = none)
    (both (both (scalar id key cx Δ flags .bool d (k+1) l) (scalar id key cx Δ flags .bool d k r) And.intro) plain fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.equal sp a b h.1 h.2⟩) <|>
    (both (both (scalar id key cx Δ flags .int d (k+1) l) (scalar id key cx Δ flags .int d k r) And.intro) plain
      fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.intEq sp a b h.1 h.2⟩)
  | .bool, _+1, _+2, .mk (.path ⟨[x],p⟩) _ =>
    both (localName x.text (cx.resAtRec cx.unit p))
      (test (x.text ∈ flags ∧ cx.locals.lookup x.text = some (cx.name x.text) ∧
        Δ (cx.name x.text) = some .bool)) fun hit h => ⟨_,.flagRead x h.1 hit h.2.1 h.2.2⟩
  | _, _, _, _ => none

private def each {p : SExpr → Prop} (f : ∀ e, Checked (p e)) :
    (es : List SExpr) → Checked (∀ e ∈ es, p e)
  | [] => some ⟨by simp⟩
  | e :: es => both (f e) (each f es) fun head tail => List.forall_mem_cons.mpr ⟨head,tail⟩

/-- Alternatives share the same budget and environment. The recursive
call on a let continuation extends both environments after the initializer. -/
def build (i : Nat) (label : String) (c : Cx) (env : TyEnv) :
    (d k : Nat) → (ss : List SStmt) → (e : SExpr) → Checked (Body i label c env d k ss e)
  | d+1, k+6, [], .mk (.struct p [] [(x,some e)] none) sp =>
    both (both (test (x.text = label)) (slot i (c.tyAtRec c.unit sp)) And.intro)
      (scalar i label c env [] .int d k e) fun h n => n.elim fun _ num => .ret p x h.1 h.2 num
  | d, k+2, .require cond sp :: ss, e =>
    both (scalar i label c env [] .bool d k cond) (build i label c env d (k+1) ss e)
      fun h rest => h.elim fun _ g' => .require sp g' rest
  | d, k+3, .let_ (.mk (.path ⟨[x],p⟩) pat) none v sp :: ss, e =>
    both (both (test (one ⟨[x],p⟩ = some x.text ∧ x.text ≠ "self" ∧ c.name x.text ≠ "self"))
        (scalar i label c env [] .int d k v) And.intro)
      (build i label (c.bind x.text) (env.extend (c.name x.text) .int) d (k+1) ss e)
      fun h rest => h.2.elim fun _ num => .bind x p pat sp h.1.1 h.1.2.1 h.1.2.2 num rest
  | d+1, k+2, [], .mk (.block (.mk ss tail sp)) outer =>
    (build i label c env d k ss tail).map fun h => ⟨.block sp outer h.down⟩
  | d+1, k+3, [], .mk (.any [] (.arms es)) sp =>
    (each (p := Body i label c env d (k+1) []) (build i label c env d (k+1) []) es).map
      fun h => ⟨.any sp es h.down⟩
  | _, _, _, _ => none

variable {id key cx Δ} {d k : Nat} {ss : List SStmt} {e : SExpr}

theorem scalar_ok {flags ty t} (ok : ScalarAt id key cx Δ flags ty d k e t) :
    (scalar id key cx Δ flags ty d k e).isSome = true := by
  induction ok with
  | lit n plain => rw [scalar]; simp [test,plain]
  | negative n fits plain => rw [scalar,both_ok,test_ok,test_ok]; exact ⟨fits,plain⟩
  | read x hit bound typed =>
    rw [scalar,both_ok,test_ok]
    exact ⟨local_ok hit,bound,typed⟩
  | field x name typed hit =>
    rw [scalar,both_ok,test_ok]
    exact ⟨⟨name,typed⟩,slot_ok hit⟩
  | @op cx Δ flags d k x y _ _ sp add _ _ lhs rhs l r =>
    cases add with
    | false =>
      change (scalar id key cx Δ flags .int (d+1) (k+3) (.mk (.binary .sub x y) sp)).isSome = true
      rw [scalar,both_ok,both_ok,test_ok]
      exact ⟨⟨l,r⟩,lhs,rhs⟩
    | true =>
      change (scalar id key cx Δ flags .int (d+1) (k+3) (.mk (.binary .add x y) sp)).isSome = true
      rw [scalar,both_ok,both_ok,test_ok]
      exact ⟨⟨l,r⟩,lhs,rhs⟩
  | flag => rw [scalar]; rfl
  | flagRead _ live hit bound typed =>
    rw [scalar,both_ok,test_ok]
    exact ⟨local_ok hit,live,bound,typed⟩
  | bindFlag name fresh label note _ _ il ir =>
    rw [scalar,fallback]
    left
    rw [both_ok,both_ok,test_ok,followedBy_ok]
    exact ⟨⟨⟨name,fresh,label⟩,flag_ok note⟩,il,ir⟩
  | bindInt name fresh label note _ _ il ir =>
    rw [scalar,fallback]
    right
    rw [both_ok,both_ok,test_ok,followedBy_ok]
    exact ⟨⟨⟨name,fresh,label⟩,int_ok note⟩,il,ir⟩
  | group _ _ _ ih | neg _ _ ih => rw [scalar,Option.isSome_map]; exact ih
  | equal sp _ _ lhs rhs il ir =>
    rw [scalar,fallback]
    left
    rw [both_ok,both_ok,test_ok]
    exact ⟨⟨il,ir⟩,lhs,rhs⟩
  | intEq sp _ _ lhs rhs il ir =>
    rw [scalar,fallback]
    right
    rw [both_ok,both_ok,test_ok]
    exact ⟨⟨il,ir⟩,lhs,rhs⟩
  | lt sp _ _ lhs rhs il ir =>
    rw [scalar,both_ok,both_ok,test_ok]
    exact ⟨⟨il,ir⟩,lhs,rhs⟩

  | conj sp _ _ lhs rhs il ir =>
    rw [scalar,both_ok,both_ok,test_ok]
    exact ⟨⟨il,ir⟩,lhs,rhs⟩

private theorem each_ok {p : SExpr → Prop} {f : ∀ e, Checked (p e)} {es : List SExpr}
    (all : ∀ x ∈ es, (f x).isSome = true) : (each f es).isSome = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [each,both_ok]
    exact ⟨all e (.head _),ih (fun x hx => all x (.tail _ hx))⟩

theorem sound (ok : (build id key cx Δ d k ss e).isSome = true) :
    Body id key cx Δ d k ss e :=
  ((build id key cx Δ d k ss e).get ok).down

theorem complete (ok : Body id key cx Δ d k ss e) :
    (build id key cx Δ d k ss e).isSome = true := by
  induction ok with
  | ret p x label hit n =>
    rw [build,both_ok,both_ok,test_ok]
    exact ⟨⟨label,slot_ok hit⟩,scalar_ok n⟩
  | require sp g _ ih =>
    have ok := scalar_ok g
    rw [build,both_ok]
    exact ⟨ok,ih⟩
  | bind x p pat sp name src dst n _ ih =>
    rw [build,both_ok,both_ok,test_ok]
    exact ⟨⟨⟨name,src,dst⟩,scalar_ok n⟩,ih⟩
  | block sp outer _ ih => rw [build,Option.isSome_map]; exact ih
  | any sp es _ ih => rw [build,Option.isSome_map]; exact each_ok ih

theorem preserves {s} (ok : (build id key cx Δ d k ss e).isSome = true)
    (layout : Layout s id cx key) : Preserves s d k Δ cx key ss e :=
  (sound ok).preserves layout

end Pipeline.Surface.Tr.Fragment.Preservation.Builder
