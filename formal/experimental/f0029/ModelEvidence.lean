import ModelPiece

namespace F0029.Machine
open TypedTLA

abbrev Signatures := String → Option (Shape × Shape)

def Signatures.empty : Signatures := fun _ => none

def Signatures.bind (Φ : Signatures) (key : String) (arg result : Shape) : Signatures :=
  fun k => if k = key then some (arg,result) else Φ k

/-- Expression evidence is indexed by the exact resolved source term,
before lowering, and the full lexical context at this occurrence. -/
inductive ValueIn : Signatures → Context → Term → Shape → Type where
  | piece : Piece Γ s t → ValueIn Φ Γ (.piece s) t
  | widen : ValueIn Φ Γ a .nat → ValueIn Φ Γ (.widen a) .int
  | inl (u : Shape) : ValueIn Φ Γ a t → ValueIn Φ Γ (.inl u a) (.sum t u)
  | inr (t : Shape) : ValueIn Φ Γ a u → ValueIn Φ Γ (.inr t a) (.sum t u)
  | negate : ValueIn Φ Γ a .bool → ValueIn Φ Γ (.negate a) .bool
  | conj : ValueIn Φ Γ a .bool → ValueIn Φ Γ b .bool → ValueIn Φ Γ (.conj a b) .bool
  | disj : ValueIn Φ Γ a .bool → ValueIn Φ Γ b .bool → ValueIn Φ Γ (.disj a b) .bool
  | brand (key : String) : ValueIn Φ Γ e t → ValueIn Φ Γ (.brand key e) (.named key t)
  | ascribe (t : Shape) : ValueIn Φ Γ e t → ValueIn Φ Γ (.ascribe t e) t
  | union : ValueIn Φ Γ a (.set t) → ValueIn Φ Γ b (.set t) → ValueIn Φ Γ (.union a b) (.set t)
  | emptySet (t : Shape) : ValueIn Φ Γ (.emptySet t) (.set t)
  | singleton : ValueIn Φ Γ a t → ValueIn Φ Γ (.singleton a) (.set t)
  | insert : ValueIn Φ Γ a t → ValueIn Φ Γ b (.set t) → ValueIn Φ Γ (.insert a b) (.set t)
  | member : ValueIn Φ Γ a t → ValueIn Φ Γ b (.set t) → ValueIn Φ Γ (.member a b) .bool
  | join : ValueIn Φ Γ a t → ValueIn Φ Γ b u → ValueIn Φ Γ (.join a b) (.pair t u)
  | left : ValueIn Φ Γ a (.pair t u) → ValueIn Φ Γ (.left a) t
  | right : ValueIn Φ Γ a (.pair t u) → ValueIn Φ Γ (.right a) u
  | eq : ValueIn Φ Γ a t → ValueIn Φ Γ b t → ValueIn Φ Γ (.eq a b) .bool
  | implies : ValueIn Φ Γ a .bool → ValueIn Φ Γ b .bool → ValueIn Φ Γ (.implies a b) .bool
  | sub : ValueIn Φ Γ a .int → ValueIn Φ Γ b .int → ValueIn Φ Γ (.sub a b) .int
  | range : ValueIn Φ Γ a .int → ValueIn Φ Γ b .int → ValueIn Φ Γ (.range a b) (.set .int)
  | lt : ValueIn Φ Γ a .int → ValueIn Φ Γ b .int → ValueIn Φ Γ (.lt a b) .bool
  | add : ValueIn Φ Γ a .int → ValueIn Φ Γ b .int → ValueIn Φ Γ (.add a b) .int
  | index : ValueIn Φ Γ a (.map k t) → ValueIn Φ Γ b k → ValueIn Φ Γ (.index a b) t
  | emptySeq : ValueIn Φ Γ (.emptySeq t) (.seq t)
  | head : ValueIn Φ Γ a (.seq t) → ValueIn Φ Γ (.head a) t
  | tail : ValueIn Φ Γ a (.seq t) → ValueIn Φ Γ (.tail a) (.seq t)
  | seqOne : ValueIn Φ Γ a t → ValueIn Φ Γ (.seqOne a) (.seq t)
  | append : ValueIn Φ Γ a (.seq t) → ValueIn Φ Γ b (.seq t) → ValueIn Φ Γ (.append a b) (.seq t)
  | size : ValueIn Φ Γ s (.seq t) → ValueIn Φ Γ (.size s) .int
  | slice : ValueIn Φ Γ s (.seq t) → ValueIn Φ Γ a .int → ValueIn Φ Γ b .int →
      ValueIn Φ Γ (.slice s a b) (.seq t)
  | atIndex : ValueIn Φ Γ s (.seq t) → ValueIn Φ Γ i .int → ValueIn Φ Γ (.atIndex s i) t
  | update : ValueIn Φ Γ a (.map k t) → ValueIn Φ Γ b k → ValueIn Φ Γ c t →
      ValueIn Φ Γ (.update a b c) (.map k t)
  | len : ValueIn Φ Γ a (.map k t) → ValueIn Φ Γ (.len a) .int
  | atomAt (i : Nat) : ValueIn Φ Γ (.atomAt i) .atom
  | emptyMap (k t : Shape) : ValueIn Φ Γ (.emptyMap k t) (.map k t)
  | times : ValueIn Φ Γ a .int → ValueIn Φ Γ b .int → ValueIn Φ Γ (.times a b) .int
  | quot : ValueIn Φ Γ a .int → ValueIn Φ Γ b .int → ValueIn Φ Γ (.quot a b) .int
  | rem : ValueIn Φ Γ a .int → ValueIn Φ Γ b .int → ValueIn Φ Γ (.rem a b) .int
  | power : ValueIn Φ Γ a (.set k) → ValueIn Φ Γ (.power a) (.set (.set k))
  | flatten : ValueIn Φ Γ a (.set (.set k)) → ValueIn Φ Γ (.flatten a) (.set k)
  | keys : ValueIn Φ Γ a (.map k t) → ValueIn Φ Γ (.keys a) (.set k)
  | allMaps : ValueIn Φ Γ a (.set k) → ValueIn Φ Γ b (.set t) → ValueIn Φ Γ (.allMaps a b) (.set (.map k t))
  | collectSet (x : String) : ValueIn Φ Γ d (.set k) → ValueIn Φ (Context.extend Γ x k) p .bool →
      ValueIn Φ (Context.extend Γ x k) a t → ValueIn Φ Γ (.collectSet x d p a) (.set t)
  | pick (x : String) : ValueIn Φ Γ d (.set k) → ValueIn Φ (Context.extend Γ x k) p .bool →
      ValueIn Φ Γ (.pick x d p) k
  | primary : ValueIn Φ Γ .primary (.set .atom)
  | carrier (name : String) (count : Nat) : ValueIn Φ Γ (.carrier name count) (.set (.named name .atom))
  | diff : ValueIn Φ Γ a (.set t) → ValueIn Φ Γ b (.set t) → ValueIn Φ Γ (.diff a b) (.set t)
  | inter : ValueIn Φ Γ a (.set t) → ValueIn Φ Γ b (.set t) → ValueIn Φ Γ (.inter a b) (.set t)
  | card : ValueIn Φ Γ a (.set t) → ValueIn Φ Γ (.card a) .int
  | select : ValueIn Φ Γ c .bool → ValueIn Φ Γ a t → ValueIn Φ Γ b t → ValueIn Φ Γ (.select c a b) t
  | unbrand (key : String) : ValueIn Φ Γ e (.named key t) → ValueIn Φ Γ (.unbrand key e) t
  | casesOnSum (x y : String) : ValueIn Φ Γ e (.sum a b) → ValueIn Φ (Context.extend Γ x a) l t →
      ValueIn Φ (Context.extend Γ y b) r t → ValueIn Φ Γ (.casesOnSum e x l y r) t
  | bind (x : String) : ValueIn Φ Γ e k → ValueIn Φ (Context.extend Γ x k) b t → ValueIn Φ Γ (.bind x e b) t
  | all (x : String) : ValueIn Φ Γ d (.set k) → ValueIn Φ (Context.extend Γ x k) a .bool →
      ValueIn Φ Γ (.all x d a) .bool
  | tabulate (x : String) : ValueIn Φ Γ d (.set k) → ValueIn Φ (Context.extend Γ x k) a t →
      ValueIn Φ Γ (.tabulate x d a) (.map k t)
  | invoke (key : String) : Φ key = some (a,r) → ValueIn Φ Γ e a → ValueIn Φ Γ (.invoke key e) r
  | recursive (key x : String) (a r : Shape) :
      ValueIn (Signatures.bind Φ key a r) (Context.extend Γ x a) b r →
      ValueIn (Signatures.bind Φ key a r) Γ e t → ValueIn Φ Γ (.recursive key x a r b e) t

abbrev Value := ValueIn Signatures.empty

inductive Body : Context → Step → Shape → Type where
  | give : Value Γ a t → Body Γ (.give a) t
  | require : Value Γ a .bool → Body Γ b t → Body Γ (.require a b) t
  | call (method x : String) : Value Γ a k → Body (Context.extend Γ x k) b t →
      Body Γ (.call method x k a b) t
  | letVal (x : String) : Value Γ a k → Body (Context.extend Γ x k) b t →
      Body Γ (.letVal x a b) t
  | either : Body Γ a t → Body Γ b t → Body Γ (.either a b) t
  | over (x : String) : Value Γ d (.set k) → Body (Context.extend Γ x k) a t → Body Γ (.over x d a) t

abbrev Result (Φ : Signatures) (Γ : Context) (e : Term) := Option (Σ t, ValueIn Φ Γ e t)

def expect (t : Shape) (r : Result Φ Γ e) : Option (ValueIn Φ Γ e t) := do
  let ⟨u,v⟩ ← r
  if h : u = t then some (h ▸ v) else none

def inferIn (Φ : Signatures) (Γ : Context) : (e : Term) → Result Φ Γ e
  | .piece s => do
    let ⟨_,v⟩ ← elaboratePiece Γ s
    return ⟨_,.piece v⟩
  | .widen a => do return ⟨_, .widen (← expect .nat (inferIn Φ Γ a))⟩
  | .inl t a => do
    let ⟨_, v⟩ ← inferIn Φ Γ a
    return ⟨_, .inl t v⟩
  | .inr t a => do
    let ⟨_, v⟩ ← inferIn Φ Γ a
    return ⟨_, .inr t v⟩
  | .negate a => do return ⟨_, .negate (← expect .bool (inferIn Φ Γ a))⟩
  | .conj a b => do
    return ⟨_, .conj (← expect .bool (inferIn Φ Γ a)) (← expect .bool (inferIn Φ Γ b))⟩
  | .disj a b => do
    return ⟨_, .disj (← expect .bool (inferIn Φ Γ a)) (← expect .bool (inferIn Φ Γ b))⟩
  | .brand key e => do
    let ⟨_,v⟩ ← inferIn Φ Γ e
    return ⟨_,.brand key v⟩
  | .ascribe t e => do return ⟨_, .ascribe t (← expect t (inferIn Φ Γ e))⟩
  | .union a b => do
    let ⟨.set t, v⟩ ← inferIn Φ Γ a | none
    return ⟨_, .union v (← expect (.set t) (inferIn Φ Γ b))⟩
  | .emptySet t => some ⟨_, .emptySet t⟩
  | .singleton a => do
    let ⟨_,v⟩ ← inferIn Φ Γ a
    return ⟨_,.singleton v⟩
  | .insert a b => do
    let ⟨t, x⟩ ← inferIn Φ Γ a
    return ⟨_, .insert x (← expect (.set t) (inferIn Φ Γ b))⟩
  | .member a b => do
    let ⟨t, x⟩ ← inferIn Φ Γ a
    return ⟨_, .member x (← expect (.set t) (inferIn Φ Γ b))⟩
  | .join a b => do
    let ⟨_, l⟩ ← inferIn Φ Γ a
    let ⟨_, r⟩ ← inferIn Φ Γ b
    return ⟨_, .join l r⟩
  | .left a => do
    let ⟨.pair _ _, v⟩ ← inferIn Φ Γ a | none
    return ⟨_, .left v⟩
  | .right a => do
    let ⟨.pair _ _, v⟩ ← inferIn Φ Γ a | none
    return ⟨_, .right v⟩
  | .eq a b => do
    let ⟨t, l⟩ ← inferIn Φ Γ a
    return ⟨_, .eq l (← expect t (inferIn Φ Γ b))⟩
  | .implies a b => do
    return ⟨_, .implies (← expect .bool (inferIn Φ Γ a)) (← expect .bool (inferIn Φ Γ b))⟩
  | .sub a b => do
    return ⟨_, .sub (← expect .int (inferIn Φ Γ a)) (← expect .int (inferIn Φ Γ b))⟩
  | .range a b => do
    return ⟨_, .range (← expect .int (inferIn Φ Γ a)) (← expect .int (inferIn Φ Γ b))⟩
  | .lt a b => do
    return ⟨_, .lt (← expect .int (inferIn Φ Γ a)) (← expect .int (inferIn Φ Γ b))⟩
  | .add a b => do
    return ⟨_, .add (← expect .int (inferIn Φ Γ a)) (← expect .int (inferIn Φ Γ b))⟩
  | .index a b => do
    let ⟨.map k _, v⟩ ← inferIn Φ Γ a | none
    return ⟨_, .index v (← expect k (inferIn Φ Γ b))⟩
  | .emptySeq _ => some ⟨_,.emptySeq⟩
  | .head e => do
    let ⟨.seq _, v⟩ ← inferIn Φ Γ e | none
    return ⟨_,.head v⟩
  | .tail e => do
    let ⟨.seq _, v⟩ ← inferIn Φ Γ e | none
    return ⟨_,.tail v⟩
  | .seqOne e => do
    let ⟨_,v⟩ ← inferIn Φ Γ e
    return ⟨_, .seqOne v⟩
  | .append a b => do
    let ⟨.seq t,v⟩ ← inferIn Φ Γ a | none
    return ⟨_, .append v (← expect (.seq t) (inferIn Φ Γ b))⟩
  | .size s => do
    let ⟨.seq _,v⟩ ← inferIn Φ Γ s | none
    return ⟨_, .size v⟩
  | .slice s a b => do
    let ⟨.seq _,v⟩ ← inferIn Φ Γ s | none
    return ⟨_, .slice v (← expect .int (inferIn Φ Γ a)) (← expect .int (inferIn Φ Γ b))⟩
  | .atIndex s i => do
    let ⟨.seq _,v⟩ ← inferIn Φ Γ s | none
    return ⟨_, .atIndex v (← expect .int (inferIn Φ Γ i))⟩
  | .update a b c => do
    let ⟨.map k t, v⟩ ← inferIn Φ Γ a | none
    return ⟨_, .update v (← expect k (inferIn Φ Γ b)) (← expect t (inferIn Φ Γ c))⟩
  | .len a => do
    let ⟨.map _ _, v⟩ ← inferIn Φ Γ a | none
    return ⟨_, .len v⟩
  | .atomAt i => some ⟨_, .atomAt i⟩
  | .emptyMap k t => some ⟨_, .emptyMap k t⟩
  | .times a b => do return ⟨_, .times (← expect .int (inferIn Φ Γ a)) (← expect .int (inferIn Φ Γ b))⟩
  | .quot a b => do return ⟨_, .quot (← expect .int (inferIn Φ Γ a)) (← expect .int (inferIn Φ Γ b))⟩
  | .rem a b => do return ⟨_, .rem (← expect .int (inferIn Φ Γ a)) (← expect .int (inferIn Φ Γ b))⟩
  | .power a => do
    let ⟨.set _,v⟩ ← inferIn Φ Γ a | none
    return ⟨_, .power v⟩
  | .flatten a => do
    let ⟨.set (.set _),v⟩ ← inferIn Φ Γ a | none
    return ⟨_, .flatten v⟩
  | .keys a => do
    let ⟨.map _ _,v⟩ ← inferIn Φ Γ a | none
    return ⟨_, .keys v⟩
  | .allMaps a b => do
    let ⟨.set _,v⟩ ← inferIn Φ Γ a | none
    let ⟨.set _,w⟩ ← inferIn Φ Γ b | none
    return ⟨_, .allMaps v w⟩
  | .collectSet x d p a => do
    let ⟨.set k,v⟩ ← inferIn Φ Γ d | none
    let h ← expect .bool (inferIn Φ (Γ.extend x k) p)
    let ⟨_,w⟩ ← inferIn Φ (Γ.extend x k) a
    return ⟨_, .collectSet x v h w⟩
  | .pick x d p => do
    let ⟨.set k,v⟩ ← inferIn Φ Γ d | none
    return ⟨_, .pick x v (← expect .bool (inferIn Φ (Γ.extend x k) p))⟩
  | .primary => some ⟨_,.primary⟩
  | .carrier name count => some ⟨_,.carrier name count⟩
  | .diff a b => do
    let ⟨.set t,v⟩ ← inferIn Φ Γ a | none
    return ⟨_,.diff v (← expect (.set t) (inferIn Φ Γ b))⟩
  | .inter a b => do
    let ⟨.set t,v⟩ ← inferIn Φ Γ a | none
    return ⟨_,.inter v (← expect (.set t) (inferIn Φ Γ b))⟩
  | .card a => do
    let ⟨.set _,v⟩ ← inferIn Φ Γ a | none
    return ⟨_,.card v⟩
  | .select c a b => do
    let h ← expect .bool (inferIn Φ Γ c)
    let ⟨t,v⟩ ← inferIn Φ Γ a
    return ⟨_,.select h v (← expect t (inferIn Φ Γ b))⟩
  | .unbrand key e => do
    let ⟨.named k _,v⟩ ← inferIn Φ Γ e | none
    if eq : k = key then some ⟨_,.unbrand key (eq ▸ v)⟩ else none
  | .casesOnSum e x l y r => do
    let ⟨.sum a b,v⟩ ← inferIn Φ Γ e | none
    let ⟨t,left⟩ ← inferIn Φ (Γ.extend x a) l
    return ⟨_,.casesOnSum x y v left (← expect t (inferIn Φ (Γ.extend y b) r))⟩
  | .bind x e b => do
    let ⟨k,v⟩ ← inferIn Φ Γ e
    let ⟨_,w⟩ ← inferIn Φ (Γ.extend x k) b
    return ⟨_,.bind x v w⟩
  | .all x d a => do
    let ⟨.set k,v⟩ ← inferIn Φ Γ d | none
    return ⟨_, .all x v (← expect .bool (inferIn Φ (Γ.extend x k) a))⟩
  | .tabulate x d a => do
    let ⟨.set k,v⟩ ← inferIn Φ Γ d | none
    let ⟨_, w⟩ ← inferIn Φ (Γ.extend x k) a
    return ⟨_, .tabulate x v w⟩
  | .invoke key e => do
    match h : Φ key with
    | none => none
    | some (a,_) => return ⟨_,.invoke key h (← expect a (inferIn Φ Γ e))⟩
  | .recursive key x a r b e => do
    let here := Φ.bind key a r
    let body ← expect r (inferIn here (Γ.extend x a) b)
    let ⟨_,start⟩ ← inferIn here Γ e
    return ⟨_,.recursive key x a r body start⟩

abbrev infer := inferIn Signatures.empty

def check (Γ : Context) (t : Shape) : (b : Step) → Option (Body Γ b t)
  | .give a => do return .give (← expect t (infer Γ a))
  | .require a b => do return .require (← expect .bool (infer Γ a)) (← check Γ t b)
  | .call key x k a b => do
    return .call key x (← expect k (infer Γ a)) (← check (Γ.extend x k) t b)
  | .letVal x a b => do
    let ⟨k,v⟩ ← infer Γ a
    return .letVal x v (← check (Γ.extend x k) t b)
  | .either a b => do return .either (← check Γ t a) (← check Γ t b)
  | .over x d a => do
    let ⟨.set k, v⟩ ← infer Γ d | none
    return .over x v (← check (Γ.extend x k) t a)

theorem ValueIn.complete (v : ValueIn Φ Γ e t) : inferIn Φ Γ e = some ⟨t,v⟩ := by
  induction v with
  | piece p => simp [inferIn, p.complete]
  | invoke key h _ ih =>
    rw [inferIn]
    split
    · simp_all
    · rename_i _ _ eq
      rcases Option.some.inj (h.symm.trans eq) with ⟨⟩
      simp [ih,expect]
  | _ => simp_all [inferIn, expect]

theorem Value.complete (v : Value Γ e t) : infer Γ e = some ⟨t,v⟩ := ValueIn.complete v

theorem Body.complete (v : Body Γ a t) : check Γ t a = some v := by
  induction v with
  | give h => simp [check, h.complete, expect]
  | require h _ ih | call _ _ h _ ih => simp [check, h.complete, expect, ih]
  | letVal _ h _ ih | over _ h _ ih => simp [check, h.complete, ih]
  | _ => simp_all [check]

end F0029.Machine
