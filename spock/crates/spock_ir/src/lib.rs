//! A checked model, ready to compile (RFD0001).
//!
//! `spock_ir` is the contract between spock's front end and its engine. The front end parses a
//! `.spock` module, checks its types, picks one model, and lowers both into a [`Program`]: every
//! name is resolved to an id, every expression carries its type, abstract types are the atoms
//! the model gave them, and every constant is bound. The engine compiles a [`Program`] and
//! checks it. Nothing in here is evaluated: constants are expressions the engine evaluates when
//! it compiles.
//!
//! The IR has no syntax sugar. A `require c;` is an [`Step::If`] whose `else` is
//! [`Step::Stop`], `any x in S { .. }` and `let x = one_of(S);` are both [`Step::OneOf`], an
//! `Option<T>` is a [`TypeDef`] of two constructors, and a closure is a [`Function`].
//!
//! Ids index the tables of the [`Program`]: a [`TypeId`] indexes [`Program::types`], a [`Ty`]
//! [`Program::tys`], and so on. A [`LocalId`] indexes the `locals` of the body it appears in.
//! [`Program::validate`] checks that every id is in range and that the model's functions have
//! the shapes it needs.
//!
//! Besides the program, the contract holds what passes between the two sides around a check:
//! a [`Value`], as the engine reports one and spock writes it, and a [`Trace`] of a system's
//! run, which the front end reads and the engine checks against the model (RFD0008).

use std::fmt;

use serde::{Deserialize, Serialize};

pub mod bitvec;
mod branching;
pub mod coi;
pub mod commit;
pub mod float;
mod past;
mod probability;
pub mod rational;
pub mod sroa;
mod subaction;
mod trace;
mod validate;
mod value;
pub mod value_bytes;

pub use branching::{BranchFormula, BranchOp};
pub use past::PastFormula;
pub use probability::ProbabilityOp;
pub use rational::Rational;
pub use subaction::{SubActionRule, sub_action};
pub use trace::{Edge, Event, Log, LogProbe, Logs, OpSeen, Order, Place, Seen, Trace};
pub use validate::Invalid;
pub use value::{Value, abstract_atom, positional};

/// How a trait method takes its `self` receiver.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SelfMode {
    /// `&self`: read-only borrow; cannot mutate the linear trait handle.
    Borrow,
    /// `self`: linear move; consumes the old handle and returns a new one.
    Move,
}

/// Metadata for one concrete trait binding (`any Trait` bound to `impl_type`) in this model.
///
/// Populated by `spock_types` when lowering trait-using models so backends can exploit static
/// opacity, linearity, and disjointness without altering IR expression or step semantics.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct TraitMeta {
    pub name: String,
    pub impl_type: TypeId,
    /// Action methods of the trait bound to `impl_type`, with their receiver linearity mode.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub actions: Vec<(ActionId, SelfMode)>,
    /// Action-callable pure methods (`fn`) of the trait.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fns: Vec<FnId>,
    /// Invariant/property-only methods (`spec fn`) of the trait.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub spec_fns: Vec<FnId>,
}

/// A model and everything it uses, closed over: no free names, no unbound constants.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct Program {
    /// The source files, for [`Span::file`].
    pub files: Vec<String>,
    /// Every type an expression or a declaration has, each once: equal types have equal [`Ty`].
    pub tys: Vec<Type>,
    /// Structs, variants and atom types.
    pub types: Vec<TypeDef>,
    pub consts: Vec<Const>,
    pub fns: Vec<Function>,
    pub actions: Vec<Action>,
    /// The struct every state is a value of.
    pub state: TypeId,
    pub model: Model,
    /// The structs' derived fields and how a trace observes them (F0012), when any struct
    /// the state holds has one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub derived: Option<Derived>,
    /// Concrete trait bindings active in this model.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub traits: Vec<TraitMeta>,
    /// `(state_field_index, trait_index)` for each linear opaque `any Trait` field on `State`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub opaque_fields: Vec<(u32, u32)>,
    /// Actions statically proved total (cannot yield zero successors on any path). Derived
    /// from the actions, and filled for every program, so it is never written: the IR that
    /// `--ir-json` and certificates carry is the program's, which the Lean mirror
    /// (`formal/SpockIR`) reads. A program read back has none, which only turns the
    /// optimizations that use it off.
    #[serde(skip)]
    pub total_actions: Vec<ActionId>,
}

/// Derived fields (F0012): `name: T = value` in a struct is a function of the struct, never
/// stored, that a system's trace or a driver observes like a field.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Derived {
    /// Every derived field, by struct, in the order each struct declares them.
    pub fields: Vec<DerivedField>,
    /// `fn(self: State) -> O`: the derived fields of a state, at the places the state holds
    /// them. `O` is the state's observed type.
    pub observe: FnId,
    /// Each type that holds a derived field, and its observed type: a struct with derived fields,
    /// or with fields that hold one, is observed as a struct of its own (named `S'`) with those
    /// fields, the stored ones by their observed type, in declared order, then the derived
    /// ones; a map or a sequence of those, as a map or a sequence of their observed type.
    pub observed: Vec<(Ty, Ty)>,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct DerivedField {
    pub owner: TypeId,
    pub name: String,
    pub ty: Ty,
    /// `fn(self: owner) -> ty`.
    pub fun: FnId,
    pub span: Span,
}

impl Derived {
    /// The observed type of `ty`, if it holds a derived field.
    pub fn observed(&self, ty: Ty) -> Option<Ty> {
        self.observed.iter().find(|(t, _)| *t == ty).map(|(_, o)| *o)
    }

    /// The derived fields of the struct `owner`, in declared order.
    pub fn of(&self, owner: TypeId) -> impl Iterator<Item = &DerivedField> {
        self.fields.iter().filter(move |f| f.owner == owner)
    }
}

macro_rules! id {
    ($(#[$doc:meta])* $name:ident) => {
        $(#[$doc])*
        #[derive(Serialize, Deserialize, Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(pub u32);

        impl $name {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
    };
}

id!(
    /// An index into [`Program::tys`].
    Ty
);
id!(
    /// An index into [`Program::types`].
    TypeId
);
id!(
    /// An index into [`Program::consts`].
    ConstId
);
id!(
    /// An index into [`Program::fns`].
    FnId
);
id!(
    /// An index into [`Program::actions`].
    ActionId
);
id!(
    /// An index into the `locals` of the [`Function`], [`Action`], [`Const`], [`Property`] or
    /// [`Fairness`] the expression is in.
    LocalId
);

/// Where something is in the source: byte offsets into [`Program::files`]`[file]`.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub file: u32,
    pub lo: u32,
    pub hi: u32,
}

/// A type. Every type but [`Type::Int`], [`Type::Nat`] and [`Type::Seq`] has finitely many
/// values once the constants are known, and a [`Type::Set`] or [`Type::Map`] of finite types is
/// finite too.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    Bool,
    /// A 64-bit signed integer. Overflow is an error.
    Int,
    /// The integers `lo..=hi`, both ends included and both constants. A range is an `Int` with
    /// a bound: arithmetic on it gives `Int`, and the bound is checked where RFD0001 says types
    /// are checked (every reached state).
    Range {
        lo: ConstId,
        hi: ConstId,
    },
    /// A natural number: an integer `>= 0`, with no upper bound in the language (RFD0018). Its
    /// values are [`Value::Int`]s, and a `Nat` is an `Int` wherever an `Int` is expected.
    ///
    /// In a program from the front end no value of this type is negative: an `Int` becomes a
    /// `Nat` only through [`Builtin::ToNat`], which fails on a negative integer, or as a literal
    /// the front end saw is `>= 0`, or as `+`, `*`, `/` or `%` of two `Nat`s. A backend may rely
    /// on it. `spock check` holds a `Nat` in 64 bits, as an `Int`, so one above `i64::MAX` is an
    /// overflow error there; `spock prove` and `--symbolic` reason about every natural number.
    Nat,
    /// A struct, a variant or an atom type of [`Program::types`].
    Def(TypeId),
    Set(Ty),
    /// A finite map: a function from a finite set of keys of the first type to values of the
    /// second. Its keys are any subset of the key type, so a map can grow and shrink.
    Map(Ty, Ty),
    /// A finite sequence, indexed from 0.
    Seq(Ty),
    Tuple(Vec<Ty>),
    /// A nominal machine integer, distinct even from an Int or a range with the same bounds.
    BitVec(bitvec::BitVecType),
    /// A sized floating-point scalar (`f8`, `f16`, `f32`, `f64`).
    Float(float::FloatType),
    /// An exact `gcd`-normalized rational number (`p / q`, `q > 0`).
    Rational,
    /// A Unicode scalar value (`'a'`, `'🖖'`).
    Char,
    /// A valid UTF-8 string (`"hello 🖖"`).
    String,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct TypeDef {
    pub name: String,
    pub kind: TypeDefKind,
    pub span: Span,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub enum TypeDefKind {
    /// Fields in the order they are declared.
    Struct(Vec<Field>),
    /// Constructors in the order they are declared. A constructor's index is its position.
    Variant(Vec<Ctor>),
    /// An abstract type (`type Proc;`) and the atoms the model gave it (`type Proc = {a, b};`),
    /// in the model's order. An atom's index is its position.
    Atoms(Vec<String>),
    /// An unbound abstract type (`type RM;`) for symbolic checking or inductive proofs
    /// (`spock prove` / `spock check --symbolic`, RFD0009).
    Abstract,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

impl Field {
    /// Returns `true` if this is a `#field` ghost field.
    pub fn is_ghost(&self) -> bool {
        self.name.starts_with('#')
    }
}

/// A constructor of a variant. Its payload is its fields, in order. A positional payload
/// (`Some(T)`) has fields named `0`, `1`, and so on; a constructor without a payload has none.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Ctor {
    pub name: String,
    pub fields: Vec<Field>,
    pub span: Span,
}

/// A constant: a module's `const N: Int;` with the value the model gave it (or `None` when left
/// unbound for `spock prove` / `spock check --symbolic`), or a constant the front end made, such
/// as the bounds of a range. Its value may use earlier constants but no state.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Const {
    pub name: String,
    pub ty: Ty,
    pub locals: Vec<Local>,
    pub value: Option<Expr>,
    pub span: Span,
}

/// A variable of a body: a parameter, a `let`, or a binder of a quantifier, a `choose`, a
/// comprehension, a pattern or a step.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Local {
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

/// A pure function: `fn f(params) -> T { body }`, or a lifted closure. It may be recursive.
/// A method's first parameter is `self`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    /// The parameters are `locals[0..params]`.
    pub params: u32,
    pub locals: Vec<Local>,
    pub ret: Ty,
    pub body: Expr,
    /// Whether the function can call itself, directly or through other functions. Actions
    /// can't: the front end rejects an action that binds itself.
    pub recursive: bool,
    pub span: Span,
}

/// An action: `action f(params) -> State { body }`. Its successors are the states its body
/// yields, none or many. An `init` action has no `self`; any other has `self: State` first.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Action {
    pub name: String,
    /// The parameters are `locals[0..params]`.
    pub params: u32,
    pub locals: Vec<Local>,
    pub body: Step,
    pub span: Span,
    /// The interface operation this action implements, when it is a handler's (F0014): every
    /// [`Step::Bind`] of it is a call of that operation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub op: Option<OpSite>,
}

/// An interface operation, by the names the source gives it: `Net` and `send`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct OpSite {
    pub interface: String,
    pub op: String,
    /// The type of the result it gives besides the handler, `T` of `-> (Net, T)`; none when
    /// it gives only the handler.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub res: Option<Ty>,
    /// Whether it is the interface's constructor (it takes no `self`), which only `init`
    /// calls and which commits nothing.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub ctor: bool,
    /// Whether this is a commit point that [`crate::sroa`] leaves where it inlines the
    /// operation: an action with no parameters that yields `true` once, named and spanned
    /// for the action that did the operation. A bind of it runs what a bind of the operation
    /// runs after each result, the commit check, and nothing else. No program the front end
    /// lowers has one, so the IR a certificate or `--ir-json` carries never does.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub inlined: bool,
}

impl OpSite {
    /// Whether the operation is the interface's constructor.
    pub fn constructs(&self) -> bool {
        self.ctor
    }

    /// Whether the operation commits its caller (F0014's commit rule): every operation but
    /// a constructor, and every commit point [`crate::sroa`] leaves.
    pub fn commits(&self) -> bool {
        !self.ctor
    }
}

/// The body of an action: a tree of choices whose leaves yield states or stop.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// Yield one successor. The model's `init` and `next`, and the actions they bind, yield
    /// values of the state type. An action of another struct, such as the one a refinement
    /// checks `enabled` of, yields values of its `self`'s type.
    Yield(Expr),
    /// Yield nothing: the action is not enabled on this path.
    Stop,
    Let {
        local: LocalId,
        value: Expr,
        then: Box<Step>,
    },
    /// One branch for each element of `domain`, with `local` bound to it. An empty domain has
    /// no branches.
    OneOf {
        local: LocalId,
        domain: Domain,
        then: Box<Step>,
    },
    /// Every branch: the successors are all of theirs.
    Any(Vec<Step>),
    If {
        cond: Expr,
        then: Box<Step>,
        otherwise: Box<Step>,
    },
    /// The first arm whose pattern matches. The front end checks that the arms cover every
    /// value; in a program that isn't from it, no arm matching is an error at the scrutinee.
    Match {
        scrutinee: Expr,
        arms: Vec<(Pattern, Step)>,
    },
    /// One branch for each successor of `action(args)`, with `local` bound to it.
    /// `self.a(x)` in tail position is a bind whose `then` yields `local`.
    Bind {
        local: LocalId,
        action: ActionId,
        args: Vec<Expr>,
        then: Box<Step>,
    },
    /// One choice with a positive-probability outcome for each element of the set.
    /// An empty set disables the choice. The result is a state, not a continuation
    /// that can discard outcomes or introduce another scheduler decision.
    Random {
        local: LocalId,
        domain: Domain,
        outcome: Expr,
    },
}

/// What a quantifier, `choose`, comprehension or [`Step::OneOf`] ranges over.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub enum Domain {
    /// The elements of a set.
    Set(Expr),
    /// Every value of a finite type: `all p: Proc { .. }`.
    Type(Ty),
    /// The elements of a sequence, in order, an element that occurs twice twice: `sum x in s`
    /// and `[v for x in s]` (F0012). Only those two take one.
    Seq(Expr),
}

impl Domain {
    /// The set or the sequence a binder ranges over, for a domain that is a value.
    pub fn expr(&self) -> Option<&Expr> {
        match self {
            Domain::Set(e) | Domain::Seq(e) => Some(e),
            Domain::Type(_) => None,
        }
    }

    pub fn expr_mut(&mut self) -> Option<&mut Expr> {
        match self {
            Domain::Set(e) | Domain::Seq(e) => Some(e),
            Domain::Type(_) => None,
        }
    }
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Bool(bool),
    Int(i64),
    /// An atom of an atom type, by index.
    Atom(TypeId, u32),
    Const(ConstId),
    Local(LocalId),
    /// A struct's field, by index.
    Field(Box<Expr>, u32),
    /// A tuple's component, by index.
    Component(Box<Expr>, u32),
    /// `map[key]`, an error if `key` isn't a key, or `seq[i]`, an error if `i` is out of range.
    Index(Box<Expr>, Box<Expr>),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Builtin(Builtin, Vec<Expr>),
    Call(FnId, Vec<Expr>),
    If {
        cond: Box<Expr>,
        then: Box<Expr>,
        otherwise: Box<Expr>,
    },
    /// The first arm whose pattern matches. The front end checks that the arms cover every
    /// value; in a program that isn't from it, no arm matching is an error at the scrutinee.
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<(Pattern, Expr)>,
    },
    Let {
        local: LocalId,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    /// A struct with every field, in the declared order.
    Struct(TypeId, Vec<Expr>),
    /// A variant's constructor, by index, with its payload in order.
    Ctor(TypeId, u32, Vec<Expr>),
    Tuple(Vec<Expr>),
    Set(Vec<Expr>),
    Seq(Vec<Expr>),
    /// A map from its keys to its values. A key given twice is an error.
    Map(Vec<(Expr, Expr)>),
    /// `base` with each path replaced, in order: `S { ..base, f: v }`, `m.update(k, v)` or
    /// `s.update(i, v)`, with an update of a part of what they replace as a longer path,
    /// `[k].f`. A map key that isn't there is added.
    Update {
        base: Box<Expr>,
        updates: Vec<(Vec<PathStep>, Expr)>,
    },
    /// `all` (`exists == false`) or `any` (`exists == true`) over every combination of the
    /// binders' domains. A later domain may use earlier binders.
    Quant {
        exists: bool,
        binders: Vec<(LocalId, Domain)>,
        body: Box<Expr>,
    },
    /// The least element of `domain`, in spock's value order, for which `body` holds; an error
    /// if there is none.
    Choose {
        local: LocalId,
        domain: Box<Domain>,
        body: Box<Expr>,
    },
    /// `{ value for binders if filter }`: the set of `value` for every combination for which
    /// `filter` holds.
    SetOf {
        binders: Vec<(LocalId, Domain)>,
        filter: Option<Box<Expr>>,
        value: Box<Expr>,
    },
    /// `[ value for binders if filter ]`: `value` for every combination for which `filter`
    /// holds, in the order the binders visit them, the first binder outermost (F0012). A set
    /// domain is visited in spock's value order.
    SeqOf {
        binders: Vec<(LocalId, Domain)>,
        filter: Option<Box<Expr>>,
        value: Box<Expr>,
    },
    /// `sum binders { value }`: the sum of `value`, an `Int` or a `Nat`, over every combination
    /// of the binders; 0 when there is none (F0012). Equal values each count, unlike a sum over
    /// a set comprehension. Overflow is an error, as with `+`; under a symmetry, when the
    /// positive or the negative values add up past an `Int`, whatever their order (RFD0007).
    SumOf {
        binders: Vec<(LocalId, Domain)>,
        value: Box<Expr>,
    },
    /// `{ local -> value for local in domain }`: the map from each element to its value.
    MapOf {
        local: LocalId,
        domain: Box<Domain>,
        value: Box<Expr>,
    },
    /// Whether `action(args)` has a successor.
    Enabled(ActionId, Vec<Expr>),
    /// A checked literal including its signedness and width, with all 64 bits intact.
    BitVec(bitvec::BitVec),
    /// A sized floating-point literal with canonical bits.
    Float(float::FloatVal),
    /// An exact canonical rational literal.
    Rational(rational::Rational),
    /// A Unicode scalar literal (`'a'`, `'🖖'`).
    Char(char),
    /// A UTF-8 string literal (`"hello"`).
    Str(String),
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub enum PathStep {
    Field(u32),
    Component(u32),
    /// A map key or a sequence index.
    Index(Expr),
}

#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    Not,
    Neg,
}

/// `And`, `Or` and `Implies` evaluate their right side only when they need it. Arithmetic is
/// on `Int`; overflow and division by zero are errors. `Div` rounds toward zero and `Rem` has
/// the sign of the dividend, as in Rust.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    And,
    Or,
    Implies,
    /// Any two values of the same type.
    Eq,
    Ne,
    /// Integers only.
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    /// Sets: `|`, `&` and `-`.
    Union,
    Intersect,
    Diff,
    /// `x in s`.
    In,
    /// `s <= t` on sets: every element of `s` is in `t`.
    Subset,
    /// `a ++ b` on sequences.
    Concat,
}

/// The built-in functions. Each lists its arguments.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Builtin {
    /// `(set | seq | map) -> Int`: the number of elements or keys.
    Len,
    /// `map -> Set<K>`.
    Keys,
    /// `(map, key) -> Bool`.
    HasKey,
    /// `(map, key) -> map`: without that key.
    Remove,
    /// `(lo: Int, hi: Int) -> Set<Int>`: `lo..=hi`.
    RangeSet,
    /// `(lo: Int, hi: Int) -> Set<Int>`: `lo..hi` (empty when `lo >= hi`, including `hi == i64::MIN`).
    RangeSetExcl,
    /// `Set<Set<T>> -> Set<T>`.
    UnionAll,
    /// `Set<T> -> Set<Set<T>>`.
    Subsets,
    /// `(Set<K>, Set<V>) -> Set<Map<K, V>>`: every map whose keys are exactly the first set.
    Maps,
    /// `(seq, T) -> seq`: `x` appended.
    Push,
    /// `Seq<T> -> T`, an error if it is empty.
    Head,
    /// `Seq<T> -> Seq<T>`, an error if it is empty.
    Tail,
    /// `(seq, from: Int, to: Int) -> seq`: the elements `from..to`.
    Slice,
    /// `Seq<T> -> Set<T>`.
    Elements,
    /// `Set<Int> -> Int`, an error if empty. Of a `Set<Nat>`, a `Nat`.
    Min,
    Max,
    /// `Int -> Nat`: the same integer, an evaluation error if it is negative. The only way the
    /// front end turns an `Int` it can't see is natural into a `Nat` (RFD0018).
    ToNat,
    /// Arithmetic, order, bits or an explicit checked conversion on machine integers.
    BitVec(bitvec::BvOp),
    /// `Bool -> Bool`: the argument, or `false` where evaluating it is undefined (RFD0001's
    /// errors on values, such as a missing map key or an empty `choose`). A limit, such as a
    /// recursion too deep, is still an error. No spec writes it: `--cover` wraps each goal in
    /// it, so a goal undefined in a state is not met there and the search goes on.
    Defined,
    /// Sized IEEE 754 / OCP FP8 floating-point operations.
    Float(float::FloatOp),
    /// Exact rational arithmetic and conversion operations.
    Rational(RationalOp),
    /// Unicode character and UTF-8 string operations.
    Text(TextOp),
}

/// Operations on exact [`Type::Rational`] values.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RationalOp {
    New,
    FromInt,
    Num,
    Den,
    Add,
    Sub,
    Mul,
    Div,
    Neg,
    Abs,
    Lt,
    Le,
    Gt,
    Ge,
    Floor,
    Ceil,
    Trunc,
    Round,
    IsInt,
}

/// Operations on Unicode [`Type::Char`] and UTF-8 [`Type::String`].
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TextOp {
    /// `Char -> Int` (Unicode scalar codepoint `0..=0x10FFFF`).
    CharCode,
    /// `Int -> Option<Char>` (`Some(c)` for valid Unicode scalars, `None` otherwise).
    CharFromCode,
    /// `Char -> Int` (UTF-8 encoded length in bytes, `1..=4`).
    CharLenUtf8,
    /// `Char -> Bool`.
    CharIsAscii,
    /// `Char -> String`.
    CharToString,
    /// `String -> Int` (Unicode scalar count).
    StrLen,
    /// `String -> Int` (UTF-8 byte length).
    StrByteLen,
    /// `(String, String) -> String`.
    StrConcat,
    /// `(String, Int) -> Char` (0-indexed Unicode scalar access).
    StrIndex,
    /// `(String, Int, Int) -> String` (`[lo, hi)` Unicode scalar slice).
    StrSlice,
    /// `String -> Seq<Char>` (Unicode scalar values).
    StrChars,
    /// `String -> Seq<u8>` (UTF-8 bytes).
    StrBytes,
    /// `Seq<Char> -> String`.
    StrFromChars,
    /// `(String, String) -> Bool`.
    StrContains,
    /// `(String, String) -> Bool`.
    StrStartsWith,
    /// `(String, String) -> Bool`.
    StrEndsWith,
    /// `(Char, Char) -> Bool` or `(String, String) -> Bool`.
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub enum Pattern {
    Wild,
    Bind(LocalId),
    Bool(bool),
    Int(i64),
    Atom(TypeId, u32),
    /// A constructor and patterns for its payload, in order.
    Ctor(TypeId, u32, Vec<Pattern>),
    /// A struct pattern: `State { a, b: p, .. }`, fields in declaration order.
    Struct(TypeId, Vec<Pattern>),
    Tuple(Vec<Pattern>),
    /// Alternatives, which bind the same locals.
    Or(Vec<Pattern>),
    BitVec(bitvec::BitVec),
    Float(float::FloatVal),
    Rational(rational::Rational),
    Char(char),
    Str(String),
}

/// F0027. Index in the state struct, with one handler or one per present key.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub enum CarrierPath {
    Field(u32),
    Keyed(u32),
}

/// One stage in a history ladder. The predicate takes the handler as its receiver.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CoverGoal {
    pub pred: FnId,
    pub carrier: CarrierPath,
    pub name: String,
    pub span: Span,
}

/// What a model checks. The functions it names have these shapes, which
/// [`Program::validate`] checks:
/// - `init`: an action without parameters.
/// - `next`: an action whose only parameter is `self: State`.
/// - assumptions: `fn() -> Bool`.
/// - invariants and constraints: `fn(self: State) -> Bool`.
/// - step properties and step constraints: `fn(self: State, next: State) -> Bool`.
/// - `view`: `fn(self: State) -> T`.
/// - `terminal`: `fn(self: State) -> Bool`, only when `deadlock` is true.
/// - `hidden`: actions with `self: State`, but `init` and `next`.
/// - `inputs`: actions with `self: State` that aren't hidden; `environment`: hidden actions.
/// - `log`: an action with `self: State` and one more parameter, the line.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct Model {
    pub name: String,
    pub init: ActionId,
    pub next: ActionId,
    /// The actions of `next` a system doesn't log, as a lost message: when the engine checks
    /// a trace, any number of their steps may come between two lines (RFD0008). Checking the
    /// model ignores them.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hidden: Vec<ActionId>,
    /// The actions a test of a system gives it, its inputs (F0010, F0011): every other action
    /// that isn't hidden is the system's own, a step it takes by itself that a test waits
    /// for. `None` when the model doesn't say, and then every action a line names is an input
    /// and the system owes nothing (no quiescence check). Read it through [`Model::role`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub inputs: Option<Vec<ActionId>>,
    /// The hidden actions that are the environment's, as a lossy network's losses (F0010);
    /// those not listed are the system's own internal steps. Only with `inputs`. `None` when
    /// the model doesn't say, and then every hidden action is the environment's. Read it
    /// through [`Model::role`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub environment: Option<Vec<ActionId>>,
    /// The action that maps a line of the system's own log to the steps it stands for
    /// (RFD0008 Slice 2): `fn(self: State, line: L) -> State`. A trace event that names it,
    /// with the line as its one argument, is matched by its successors that are steps of
    /// `next` from the same state, or the state itself (a stutter).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub log: Option<ActionId>,
    /// TLA+'s `ASSUME`: functions of the constants alone, each true, checked in this order
    /// before the initial states. A stateful check needs an initial state in the constraints.
    pub assumptions: Vec<FnId>,
    /// The source declared only assumptions, with no behavior of its own or from a spec.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub assumptions_only: bool,
    /// Must hold in every state found, in this order.
    pub invariants: Vec<FnId>,
    /// Experimental history goals in declared order (F0027).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub covers: Vec<CoverGoal>,
    /// Inductive invariant conjuncts proved by `spock prove` (RFD0009): `Init => Ind`,
    /// `Ind /\ Next => Ind'`, and `Ind => invariants`. When empty, `spock prove` uses
    /// `invariants` directly.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inductive: Vec<FnId>,
    /// Must hold for every step `(s, t)` found, to a new state or not: TLA+'s `[][P]_vars`.
    pub step_properties: Vec<FnId>,
    /// A state that fails one, initial or a successor, is checked but not counted or
    /// explored, as with TLC's `CONSTRAINT`. A state whose successors all fail is not a
    /// deadlock.
    pub constraints: Vec<FnId>,
    /// The successor of a step that fails one is checked, and the step's step properties,
    /// but the successor isn't counted or explored, as with TLC's `ACTION_CONSTRAINT`.
    pub step_constraints: Vec<FnId>,
    pub properties: Vec<Property>,
    pub fairness: Vec<Fairness>,
    /// Atom types whose atoms can be permuted without changing any answer.
    pub symmetry: Vec<TypeId>,
    /// States with equal views are the same state.
    pub view: Option<FnId>,
    /// Whether a state where `next` has no successor, before constraints, is an error.
    pub deadlock: bool,
    /// When `deadlock` is true, a state with no successor where this `fn(self: State) -> Bool`
    /// holds is a valid terminal state, not a deadlock (and stutters for liveness).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub terminal: Option<FnId>,
    /// The specs the model refines (RFD0005), in the order `refines` lists them, as they were
    /// before lowering to step and temporal properties: a certificate (F0014) needs the
    /// mapping and the spec's own init, next and fairness.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub refinements: Vec<Refinement>,
    /// What `rankings` owes `spock prove` (F0017 §7): a ranking's obligations for each liveness
    /// property it certifies. The engine ignores them.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rankings: Vec<Ranking>,
    /// With `rankings`, machine closure of each of the model's fairness conditions, in the
    /// order of `fairness`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub closure: Vec<Closure>,
    pub span: Span,
}

/// One entry of `rankings` (F0017 §7): the obligations under which every fair behavior of the
/// constrained model satisfies `property`, a fairness condition of a spec the model refines,
/// or a `leads_to` or `eventually` of the model.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Ranking {
    /// The name of the property in [`Model::properties`] this certifies.
    pub property: String,
    pub obligations: Vec<RankingVc>,
}

/// One obligation of a ranking: a predicate that holds of every state of the inductive
/// invariant, or of every step between two of them that changes the state.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct RankingVc {
    pub vc: Vc,
    /// What it says, for a report: `case 2, position 1: State::tick is enabled`.
    pub name: String,
    /// `fn(self) -> Bool`, or `fn(self, next) -> Bool` where [`Vc::of_step`].
    pub pred: FnId,
}

/// Which of F0017 §7's obligations a predicate is.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[serde(rename_all = "snake_case")]
pub enum Vc {
    /// VC 0: some case of the ranking applies.
    Shape,
    /// VC 1: a rank is not negative.
    Natural,
    /// VC 2: the last helper is enabled in the constrained model, an earlier one is not, and
    /// a case without a helper has no state the property waits in.
    Node,
    /// VC 3: no step raises the rank, and a helper's step lowers it.
    Edge,
    /// Of a `leads_to`: a step from its region stays in it or reaches its goal.
    Stay,
}

impl Vc {
    /// Whether the predicate is of a step, not of a state.
    pub fn of_step(self) -> bool {
        matches!(self, Vc::Edge | Vc::Stay)
    }

    /// How a report names it.
    pub fn label(self) -> &'static str {
        match self {
            Vc::Shape => "VC 0, shape",
            Vc::Natural => "VC 1, rank is natural",
            Vc::Node => "VC 2, node rule",
            Vc::Edge => "VC 3, edge rule",
            Vc::Stay => "leads-to, stay",
        }
    }
}

/// Machine closure of one fairness condition of the model (F0017 §7, VC 5 and VC 6).
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Closure {
    /// The fairness condition, as a report names it: `weakly_fair(State::system)`.
    pub name: String,
    /// VC 5, `fn(self) -> Bool`: every step of the action that changes what the fairness
    /// watches is a step of `next`. [`sub_action`] decides it without a solver where it can.
    pub sub_action: FnId,
    /// VC 6, `fn(self) -> Bool`: where the action is enabled, it is enabled by a step into the
    /// constrained model. None for a model without constraints, where the two are one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub agree: Option<FnId>,
}

/// `refines = [s via f]` (RFD0005), kept for certificates (F0014).
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Refinement {
    /// `refines s via f`, as the lowered properties name it.
    pub name: String,
    /// `f`: `fn(self: State) -> S`.
    pub map: FnId,
    /// `S`, the spec's state type.
    pub state: Ty,
    /// The spec's initial states and next-state relation, as actions over `S`.
    pub init: ActionId,
    pub next: ActionId,
    /// The spec's fairness, over `S`.
    pub fairness: Vec<Fairness>,
    /// `fn(image: S) -> Bool`, true where it is defined: `enabled` of every step of the
    /// spec's `next` from `image`. The engine checks it at `map(state)` for every state found,
    /// after the invariants, once per distinct image, and runs every choice of the spec there
    /// (`exhaustive`), so a spec that errs at an image is an error, even where the model's
    /// step matches another branch.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub images: Option<FnId>,
    /// The actions whose `enabled` the engine runs in full, every choice, as under a
    /// symmetry: the spec's `init` to a given state, and its `next` from one (`images`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub exhaustive: Vec<ActionId>,
}

/// Who makes a step happen (F0011).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Giver {
    /// A test's input: a driver gives it.
    Test,
    /// The implementation's own step: a test waits for it, and the model's fairness of it is
    /// what the implementation owes.
    System,
    /// What the implementation doesn't control, as a network losing a message.
    Environment,
}

/// Whether the implementation's log shows a step (RFD0008's `hidden`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Visibility {
    Logged,
    Hidden,
}

/// The one per-action declaration every reader of ownership derives from (F0011): who gives
/// a step, and whether the log shows it. A test gives only logged steps, and the environment
/// takes only hidden ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Role {
    pub giver: Giver,
    pub seen: Visibility,
}

impl Role {
    /// A step a driver gives: the test's.
    pub fn input(self) -> bool {
        self.giver == Giver::Test
    }

    /// A step of the system's that its log shows: a test waits for it (F0010).
    pub fn own(self) -> bool {
        self == Role { giver: Giver::System, seen: Visibility::Logged }
    }

    pub fn hidden(self) -> bool {
        self.seen == Visibility::Hidden
    }
}

impl Model {
    /// `action`'s role, from `hidden`, `inputs` and `environment`. A model without `inputs`
    /// makes every logged action an input and every hidden one the environment's, as before
    /// F0010.
    pub fn role(&self, action: ActionId) -> Role {
        if self.hidden.contains(&action) {
            let environment = self.environment.as_ref().is_none_or(|e| e.contains(&action));
            let giver = if environment { Giver::Environment } else { Giver::System };
            Role { giver, seen: Visibility::Hidden }
        } else {
            let input = self.inputs.as_ref().is_none_or(|i| i.contains(&action));
            let giver = if input { Giver::Test } else { Giver::System };
            Role { giver, seen: Visibility::Logged }
        }
    }
}

/// A temporal property: `always(..)`, `eventually(..)` and `leads_to(..)` of state and step
/// predicates, which must hold on every behavior that satisfies the model's fairness. A step
/// predicate has `always`, `eventually` or `leads_to` around it, through any `!`, `&&`, `||`,
/// `==>` and quantifiers: it is TLA+'s `[A]_state` under `always` and `<<A>>_state` under
/// `eventually`, as the nearest one says once negations are pushed to the predicates.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Property {
    pub name: String,
    /// The binders of [`Temporal::All`] and [`Temporal::Any`].
    pub locals: Vec<Local>,
    pub formula: Temporal,
    pub span: Span,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub enum Temporal {
    /// `pred(state, args)`: a `fn(self: State, ..) -> Bool` of the current state. The args are
    /// expressions over the property's locals.
    State(FnId, Vec<Expr>),
    /// `pred(state, next, args)`: a `fn(self: State, next: State, ..) -> Bool` of a step.
    Step(FnId, Vec<Expr>),
    Not(Box<Temporal>),
    And(Vec<Temporal>),
    Or(Vec<Temporal>),
    Implies(Box<Temporal>, Box<Temporal>),
    Always(Box<Temporal>),
    Eventually(Box<Temporal>),
    /// `leads_to(p, q)`: TLA+'s `p ~> q`.
    LeadsTo(Box<Temporal>, Box<Temporal>),
    /// For every element of a constant domain.
    All(LocalId, Domain, Box<Temporal>),
    Any(LocalId, Domain, Box<Temporal>),
    /// A state formula of branching time, checked at every initial state. Only at the root:
    /// its path quantifiers do not range over the enclosing path of an LTL formula.
    Branch(Box<BranchFormula>),
    /// A closed history predicate. Currently supported only directly under a whole-property
    /// `Always`. It is not a state predicate: the same state can have different histories.
    Past(Box<PastFormula>),
    /// A whole-property question about reaching a closed state predicate on the MDP.
    Probability(ProbabilityOp, FnId),
}

/// `weakly_fair(..)` or `strongly_fair(..)` of an action, for every combination of the binders'
/// constant domains: TLA+'s `\A p \in P: WF_vars(A(p))`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Fairness {
    pub strong: bool,
    pub locals: Vec<Local>,
    pub binders: Vec<(LocalId, Domain)>,
    /// The action, applied to the state and to `args`, which are expressions over the binders.
    pub action: ActionId,
    pub args: Vec<Expr>,
    /// What a step of the action must change to count: a `fn(self: State) -> T`. Without one,
    /// any step that changes the state counts.
    pub changes: Option<FnId>,
    pub span: Span,
}

impl Step {
    /// Preorder, without recursing even on long chains of action statements.
    pub fn nodes(&self) -> impl Iterator<Item = &Step> {
        let mut todo = vec![self];
        std::iter::from_fn(move || {
            let step = todo.pop()?;
            match step {
                Step::Let { then, .. } | Step::OneOf { then, .. } | Step::Bind { then, .. } => {
                    todo.push(then);
                }
                Step::Any(arms) => todo.extend(arms.iter().rev()),
                Step::Match { arms, .. } => todo.extend(arms.iter().rev().map(|(_, arm)| arm)),
                Step::If { then, otherwise, .. } => {
                    todo.push(otherwise);
                    todo.push(then);
                }
                Step::Random { .. } | Step::Stop | Step::Yield(_) => {}
            }
            Some(step)
        })
    }

    /// Calls `expr` on every expression in the step, as [`Expr::visit`] does, and `bind` on the
    /// action of every [`Step::Bind`].
    pub fn visit(&self, expr: &mut dyn FnMut(&Expr), bind: &mut dyn FnMut(ActionId)) {
        for step in self.nodes() {
            match step {
                Step::Yield(e) => e.visit(expr),
                Step::Stop | Step::Any(_) => {}
                Step::Let { value, .. } => value.visit(expr),
                Step::OneOf { domain, .. } | Step::Random { domain, .. } => {
                    if let Domain::Set(set) = domain {
                        set.visit(expr);
                    }
                    if let Step::Random { outcome, .. } = step {
                        outcome.visit(expr);
                    }
                }
                Step::If { cond, .. } => cond.visit(expr),
                Step::Match { scrutinee, .. } => scrutinee.visit(expr),
                Step::Bind { action, args, .. } => {
                    bind(*action);
                    args.iter().for_each(|a| a.visit(expr));
                }
            }
        }
    }
}

impl Expr {
    /// Calls `f` on this expression and every expression inside it, outside in.
    pub fn visit(&self, f: &mut dyn FnMut(&Expr)) {
        // Explicit stack with children pushed in reverse so visit order matches recursion
        // without consuming machine stack on long expression chains.
        let mut todo = vec![self];
        while let Some(e) = todo.pop() {
            f(e);
            let at = todo.len();
            e.children(&mut |c| todo.push(c));
            todo[at..].reverse();
        }
    }

    /// Calls `f` on each expression directly inside this one, in order.
    pub fn children<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        fn domain<'a>(d: &'a Domain, f: &mut dyn FnMut(&'a Expr)) {
            if let Some(e) = d.expr() {
                f(e);
            }
        }
        match &self.kind {
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Atom(..)
            | ExprKind::Const(_)
            | ExprKind::Local(_) => {}
            ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => f(a),
            ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
                f(a);
                f(b);
            }
            ExprKind::Builtin(_, args)
            | ExprKind::Call(_, args)
            | ExprKind::Struct(_, args)
            | ExprKind::Ctor(_, _, args)
            | ExprKind::Tuple(args)
            | ExprKind::Set(args)
            | ExprKind::Seq(args)
            | ExprKind::Enabled(_, args) => args.iter().for_each(f),
            ExprKind::If { cond, then, otherwise } => {
                f(cond);
                f(then);
                f(otherwise);
            }
            ExprKind::Match { scrutinee, arms } => {
                f(scrutinee);
                arms.iter().for_each(|(_, arm)| f(arm));
            }
            ExprKind::Let { value, body, .. } => {
                f(value);
                f(body);
            }
            ExprKind::Map(pairs) => pairs.iter().for_each(|(k, v)| {
                f(k);
                f(v);
            }),
            ExprKind::Update { base, updates } => {
                f(base);
                for (path, value) in updates {
                    for step in path {
                        if let PathStep::Index(key) = step {
                            f(key);
                        }
                    }
                    f(value);
                }
            }
            ExprKind::Quant { binders, body, .. } => {
                binders.iter().for_each(|(_, d)| domain(d, f));
                f(body);
            }
            ExprKind::SetOf { binders, filter, value }
            | ExprKind::SeqOf { binders, filter, value } => {
                binders.iter().for_each(|(_, d)| domain(d, f));
                if let Some(filter) = filter {
                    f(filter);
                }
                f(value);
            }
            ExprKind::SumOf { binders, value } => {
                binders.iter().for_each(|(_, d)| domain(d, f));
                f(value);
            }
            ExprKind::Choose { domain: d, body: value, .. }
            | ExprKind::MapOf { domain: d, value, .. } => {
                domain(d, f);
                f(value);
            }
        }
    }

    /// Calls `f` on every constant this expression uses.
    pub fn consts(&self, f: &mut impl FnMut(ConstId)) {
        self.visit(&mut |e| {
            if let ExprKind::Const(id) = e.kind {
                f(id);
            }
        });
    }
}

impl Program {
    /// Whether the model uses a hook that the state-space reductions (`coi`, `sroa`, the
    /// engine's `por`) don't model: refinements (F0014), a log action (RFD0008), inputs or an
    /// environment, or derived fields (F0012). They leave such a program as it is rather than
    /// guess what the hook reads. Interface operations (F0014) are not such a hook: each
    /// reduction keeps their binds, or commit points in their place, and so the commit check.
    pub fn has_unreduced_hooks(&self) -> bool {
        let m = &self.model;
        !m.refinements.is_empty()
            || m.log.is_some()
            || m.inputs.is_some()
            || m.environment.is_some()
            || self.derived.is_some()
    }

    /// Whether binding `action` runs the commit check after each of its results (F0014's
    /// commit rule): an interface operation other than a constructor, or a commit point.
    pub fn commits(&self, action: ActionId) -> bool {
        self.actions[action.index()].op.as_ref().is_some_and(OpSite::commits)
    }

    /// The carrier fields of the state that `op`, an interface operation of the handler `H`,
    /// may run on: each field of type `H` or `Map<K, H>`, by index, with `K` for a per-key one
    /// (F0014 rev 2.9, rev 2.15: several fields may share an interface).
    pub fn op_fields(&self, op: ActionId) -> Vec<(u32, Option<Ty>)> {
        let Some(a) = self.actions.get(op.index()).filter(|a| a.op.is_some()) else {
            return Vec::new();
        };
        let Some(h) = a.locals.first().map(|l| l.ty) else { return Vec::new() };
        let TypeDefKind::Struct(fields) = &self.types[self.state.index()].kind else {
            return Vec::new();
        };
        let carrier = |(i, f): (usize, &Field)| match self.ty(f.ty) {
            _ if f.ty == h => Some((i as u32, None)),
            Type::Map(k, v) if *v == h => Some((i as u32, Some(*k))),
            _ => None,
        };
        fields.iter().enumerate().filter_map(carrier).collect()
    }

    /// The key type of the per-key field (`Map<K, H>`) whose instances `op`, an interface
    /// operation of the handler `H`, runs on: on `field` if given, else on every carrier field
    /// of `H`, which must agree; none for a field with one instance (F0014 rev 2.9).
    pub fn op_key_ty(&self, op: ActionId, field: Option<u32>) -> Option<Ty> {
        let fields = self.op_fields(op);
        match field {
            Some(f) => fields.iter().find(|(i, _)| *i == f)?.1,
            None => {
                let (_, first) = *fields.first()?;
                fields.iter().all(|(_, k)| *k == first).then_some(first).flatten()
            }
        }
    }

    /// Whether `action`, or an action it binds, transitively, calls an interface operation
    /// other than a constructor (F0014).
    pub fn does_op(&self, action: ActionId) -> bool {
        let mut seen = vec![false; self.actions.len()];
        let mut todo = vec![action];
        while let Some(a) = todo.pop() {
            if std::mem::replace(&mut seen[a.index()], true) {
                continue;
            }
            for step in self.actions[a.index()].body.nodes() {
                if let Step::Bind { action: b, .. } = step {
                    if self.commits(*b) {
                        return true;
                    }
                    todo.push(*b);
                }
            }
        }
        false
    }

    /// Whether F0014's commit check can fire in `step`, an action's body whose states go
    /// straight to the search: some bind of an operation, in it or in an action it binds, has
    /// a continuation that may yield no state. The reductions that drop or reorder steps
    /// (the engine's `por`) count such a step as one that can fail.
    pub fn commit_may_fail(&self, step: &Step) -> bool {
        self.commit_may_fail_in(step, true)
    }

    /// [`Program::commit_may_fail`] of `body`, whose yields go to a continuation that yields
    /// at least one state each time when `total` holds.
    fn commit_may_fail_in(&self, body: &Step, total: bool) -> bool {
        body.nodes().any(|node| match node {
            Step::Bind { action, then, .. } => {
                let rest = total && self.step_is_total(then);
                (self.commits(*action) && !rest)
                    || self.commit_may_fail_in(&self.actions[action.index()].body, rest)
            }
            _ => false,
        })
    }

    /// Whether some action implements an interface operation (F0014).
    pub fn has_ops(&self) -> bool {
        self.actions.iter().any(|a| a.op.is_some())
    }

    /// Whether some expression is a sequence comprehension or a `sum` (F0012), which the
    /// SMT and GPU backends decline.
    pub fn uses_folds(&self) -> bool {
        self.any_expr(&|e| matches!(e.kind, ExprKind::SeqOf { .. } | ExprKind::SumOf { .. }))
    }

    /// Whether `pred` holds of some expression in a constant, function or action.
    pub fn any_expr(&self, pred: &dyn Fn(&Expr) -> bool) -> bool {
        let is_fold = pred;
        let fold = |e: &Expr| {
            let mut found = false;
            e.visit(&mut |e| found |= is_fold(e));
            found
        };
        self.consts.iter().filter_map(|c| c.value.as_ref()).any(fold)
            || self.fns.iter().any(|f| fold(&f.body))
            || self.actions.iter().any(|a| {
                let mut found = false;
                a.body.visit(&mut |e| found |= is_fold(e), &mut |_| {});
                found
            })
    }

    pub fn ty(&self, ty: Ty) -> &Type {
        &self.tys[ty.index()]
    }

    pub fn def(&self, id: TypeId) -> &TypeDef {
        &self.types[id.index()]
    }

    /// The fields of the state struct.
    pub fn state_fields(&self) -> &[Field] {
        match &self.def(self.state).kind {
            TypeDefKind::Struct(fields) => fields,
            _ => &[],
        }
    }

    /// Whether `action` is statically certified total (cannot yield zero successors).
    pub fn is_total_action(&self, action: ActionId) -> bool {
        self.total_actions.contains(&action)
    }

    /// Returns the index into [`Program::traits`] if `state_field` is a linear opaque `any Trait`
    /// field on `State`.
    pub fn opaque_field_trait(&self, state_field: u32) -> Option<usize> {
        self.opaque_fields.iter().find_map(|&(f, t)| (f == state_field).then_some(t as usize))
    }

    /// Returns `(trait_index, SelfMode)` if `action` is a concrete trait action method.
    pub fn trait_action_info(&self, action: ActionId) -> Option<(usize, SelfMode)> {
        for (ti, tr) in self.traits.iter().enumerate() {
            if let Some(&(_, mode)) = tr.actions.iter().find(|&&(a, _)| a == action) {
                return Some((ti, mode));
            }
        }
        None
    }

    /// Whether `step` is guaranteed to yield at least one successor (cannot hit `Stop`, an
    /// empty `Any`, an empty `OneOf`/`Random` domain, or a potentially-stopping action).
    pub fn step_is_total(&self, step: &Step) -> bool {
        match step {
            Step::Yield(_) => true,
            Step::Stop => false,
            Step::Let { then, .. } => self.step_is_total(then),
            Step::OneOf { domain, then, .. } => {
                self.domain_always_nonempty(domain) && self.step_is_total(then)
            }
            Step::Random { domain, .. } => self.domain_always_nonempty(domain),
            Step::Any(branches) => {
                !branches.is_empty() && branches.iter().any(|b| self.step_is_total(b))
            }
            Step::If { then, otherwise, .. } => {
                self.step_is_total(then) && self.step_is_total(otherwise)
            }
            Step::Match { arms, .. } => {
                !arms.is_empty() && arms.iter().all(|(_, arm)| self.step_is_total(arm))
            }
            Step::Bind { action, then, .. } => {
                self.is_total_action(*action) && self.step_is_total(then)
            }
        }
    }

    /// Whether `step` is both total and deterministic: yields exactly one expression (no `Stop`,
    /// `OneOf`, `Random`, `Any` with != 1 arm, or `Bind`). Ideal for folding post-commit
    /// `match`/`if` continuations into conditional writes or SMT `ite` terms.
    pub fn step_is_det_total(&self, step: &Step) -> bool {
        match step {
            Step::Yield(_) => true,
            Step::Let { then, .. } => self.step_is_det_total(then),
            Step::If { then, otherwise, .. } => {
                self.step_is_det_total(then) && self.step_is_det_total(otherwise)
            }
            Step::Match { arms, .. } => {
                !arms.is_empty() && arms.iter().all(|(_, arm)| self.step_is_det_total(arm))
            }
            Step::Any(branches) if branches.len() == 1 => self.step_is_det_total(&branches[0]),
            Step::Stop
            | Step::OneOf { .. }
            | Step::Random { .. }
            | Step::Any(_)
            | Step::Bind { .. } => false,
        }
    }

    /// Conservative check that `domain` is guaranteed non-empty for every valuation.
    pub fn domain_always_nonempty(&self, domain: &Domain) -> bool {
        match domain {
            Domain::Set(_) | Domain::Seq(_) => false,
            Domain::Type(ty) => match self.ty(*ty) {
                Type::Bool => true,
                Type::Def(id) => match &self.def(*id).kind {
                    TypeDefKind::Atoms(atoms) => !atoms.is_empty(),
                    TypeDefKind::Variant(ctors) => ctors.iter().any(|c| c.fields.is_empty()),
                    _ => false,
                },
                _ => false,
            },
        }
    }

    /// Computes all actions in `self` that are guaranteed to yield at least one successor
    /// (conservative bottom-up fixpoint over `actions`).
    pub fn compute_total_actions(&self) -> Vec<ActionId> {
        let n = self.actions.len();
        let mut total = vec![false; n];
        loop {
            let mut changed = false;
            for i in 0..n {
                if total[i] {
                    continue;
                }
                if self.step_is_total_with(&self.actions[i].body, &total) {
                    total[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        total
            .into_iter()
            .enumerate()
            .filter_map(|(i, ok)| ok.then_some(ActionId(i as u32)))
            .collect()
    }

    fn step_is_total_with(&self, step: &Step, total: &[bool]) -> bool {
        match step {
            Step::Yield(_) => true,
            Step::Stop => false,
            Step::Let { then, .. } => self.step_is_total_with(then, total),
            Step::OneOf { domain, then, .. } => {
                self.domain_always_nonempty(domain) && self.step_is_total_with(then, total)
            }
            Step::Random { domain, .. } => self.domain_always_nonempty(domain),
            Step::Any(branches) => {
                !branches.is_empty() && branches.iter().any(|b| self.step_is_total_with(b, total))
            }
            Step::If { then, otherwise, .. } => {
                self.step_is_total_with(then, total) && self.step_is_total_with(otherwise, total)
            }
            Step::Match { arms, .. } => {
                !arms.is_empty() && arms.iter().all(|(_, arm)| self.step_is_total_with(arm, total))
            }
            Step::Bind { action, then, .. } => {
                total.get(action.index()).copied().unwrap_or(false)
                    && self.step_is_total_with(then, total)
            }
        }
    }

    /// Whether the values of `ty` can be listed, as a [`Domain::Type`] needs: it has no `Int`,
    /// `Nat` or `Seq`, also inside sets, maps, tuples and named types, and no named type in it
    /// contains itself. Full bit-vector type enumeration is not implemented; use an explicit set.
    pub fn finite(&self, ty: Ty) -> bool {
        fn finite(p: &Program, ty: Ty, open: &mut Vec<TypeId>) -> bool {
            match p.ty(ty) {
                Type::Bool | Type::Range { .. } => true,
                Type::Int
                | Type::Nat
                | Type::Seq(_)
                | Type::BitVec(_)
                | Type::Float(_)
                | Type::Rational
                | Type::Char
                | Type::String => false,
                Type::Set(t) => finite(p, *t, open),
                Type::Map(k, v) => finite(p, *k, open) && finite(p, *v, open),
                Type::Tuple(items) => items.iter().all(|t| finite(p, *t, open)),
                Type::Def(id) => {
                    if open.contains(id) {
                        return false;
                    }
                    open.push(*id);
                    let fields: Vec<Ty> = match &p.def(*id).kind {
                        TypeDefKind::Atoms(_) | TypeDefKind::Abstract => Vec::new(),
                        TypeDefKind::Struct(fields) => fields.iter().map(|f| f.ty).collect(),
                        TypeDefKind::Variant(ctors) => {
                            ctors.iter().flat_map(|c| &c.fields).map(|f| f.ty).collect()
                        }
                    };
                    let all = fields.into_iter().all(|t| finite(p, t, open));
                    open.pop();
                    all
                }
            }
        }
        finite(self, ty, &mut Vec::new())
    }

    /// Calls `f` on every constant the values of `ty` depend on: the bounds of its ranges,
    /// also inside sets, maps, sequences, tuples and named types. Listing the values of a type
    /// needs these constants first.
    pub fn ty_consts(&self, ty: Ty, f: &mut impl FnMut(ConstId)) {
        fn walk(p: &Program, ty: Ty, f: &mut impl FnMut(ConstId), seen: &mut Vec<TypeId>) {
            match p.ty(ty) {
                Type::Bool
                | Type::Int
                | Type::Nat
                | Type::BitVec(_)
                | Type::Float(_)
                | Type::Rational
                | Type::Char
                | Type::String => {}
                Type::Range { lo, hi } => {
                    f(*lo);
                    f(*hi);
                }
                Type::Set(t) | Type::Seq(t) => walk(p, *t, f, seen),
                Type::Map(k, v) => {
                    walk(p, *k, f, seen);
                    walk(p, *v, f, seen);
                }
                Type::Tuple(items) => items.iter().for_each(|t| walk(p, *t, f, seen)),
                Type::Def(id) => {
                    if seen.contains(id) {
                        return;
                    }
                    seen.push(*id);
                    match &p.def(*id).kind {
                        TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {}
                        TypeDefKind::Struct(fields) => {
                            fields.iter().for_each(|field| walk(p, field.ty, f, seen))
                        }
                        TypeDefKind::Variant(ctors) => ctors
                            .iter()
                            .flat_map(|c| &c.fields)
                            .for_each(|field| walk(p, field.ty, f, seen)),
                    }
                }
            }
        }
        walk(self, ty, f, &mut Vec::new())
    }

    /// An action that reaches itself through the actions it takes steps of ([`Step::Bind`]) or
    /// asks about ([`ExprKind::Enabled`]), directly or through the functions it calls. The
    /// engine inlines actions, so a valid program has none; functions may recurse.
    pub fn recursive_action(&self) -> Option<ActionId> {
        // Actions are nodes 0..A, and functions A.. after them.
        let actions = self.actions.len();
        let mut edges = vec![Vec::new(); actions + self.fns.len()];
        let refs = |e: &Expr, out: &mut Vec<usize>| match &e.kind {
            ExprKind::Call(f, _) => out.push(actions + f.index()),
            ExprKind::Enabled(a, _) => out.push(a.index()),
            _ => {}
        };
        for (i, action) in self.actions.iter().enumerate() {
            let (mut used, mut stepped) = (Vec::new(), Vec::new());
            action.body.visit(&mut |e| refs(e, &mut used), &mut |a| stepped.push(a.index()));
            edges[i] = used.into_iter().chain(stepped).collect();
        }
        for (i, f) in self.fns.iter().enumerate() {
            let out = &mut edges[actions + i];
            f.body.visit(&mut |e| refs(e, out));
        }
        (0..actions)
            .find(|&start| {
                let mut seen = vec![false; edges.len()];
                let mut todo = edges[start].clone();
                while let Some(node) = todo.pop() {
                    if node == start {
                        return true;
                    }
                    if node < seen.len() && !std::mem::replace(&mut seen[node], true) {
                        todo.extend(&edges[node]);
                    }
                }
                false
            })
            .map(|i| ActionId(i as u32))
    }

    /// Whether a backend must support [`Type::Nat`]. Every `Nat` value, and every
    /// [`Builtin::ToNat`], has the type, so the type table says.
    pub fn uses_nat(&self) -> bool {
        self.tys.contains(&Type::Nat)
    }

    /// The [`Ty`] of `ty`, added if it is new.
    pub fn intern(&mut self, ty: Type) -> Ty {
        match self.tys.iter().position(|t| *t == ty) {
            Some(i) => Ty(i as u32),
            None => {
                self.tys.push(ty);
                Ty(self.tys.len() as u32 - 1)
            }
        }
    }

    /// `ty` as spock writes it: `Map<Proc, Set<Int>>`.
    pub fn show(&self, ty: Ty) -> String {
        struct Show<'p>(&'p Program, Ty);
        impl fmt::Display for Show<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                let Show(program, ty) = *self;
                match program.ty(ty) {
                    Type::Bool => write!(f, "Bool"),
                    Type::Int => write!(f, "Int"),
                    Type::Nat => write!(f, "Nat"),
                    Type::BitVec(ty) => write!(f, "{ty}"),
                    Type::Float(ty) => write!(f, "{ty}"),
                    Type::Rational => write!(f, "Rational"),
                    Type::Char => write!(f, "Char"),
                    Type::String => write!(f, "String"),
                    Type::Range { lo, hi } => write!(
                        f,
                        "{}..={}",
                        program.consts[lo.index()].name,
                        program.consts[hi.index()].name
                    ),
                    Type::Def(id) => write!(f, "{}", program.def(*id).name),
                    Type::Set(t) => write!(f, "Set<{}>", Show(program, *t)),
                    Type::Map(k, v) => {
                        write!(f, "Map<{}, {}>", Show(program, *k), Show(program, *v))
                    }
                    Type::Seq(t) => write!(f, "Seq<{}>", Show(program, *t)),
                    Type::Tuple(items) => {
                        write!(f, "(")?;
                        for (i, t) in items.iter().enumerate() {
                            if i > 0 {
                                write!(f, ", ")?;
                            }
                            write!(f, "{}", Show(program, *t))?;
                        }
                        write!(f, ")")
                    }
                }
            }
        }
        Show(self, ty).to_string()
    }
}

enum DropItem {
    Temporal(Temporal),
    Branch(BranchFormula),
    Past(PastFormula),
    Expr(Expr),
    Step(Step),
    Pattern(Pattern),
}

fn push_domain(work: &mut Vec<DropItem>, domain: Domain) {
    match domain {
        Domain::Set(e) | Domain::Seq(e) => work.push(DropItem::Expr(e)),
        Domain::Type(_) => {}
    }
}

fn drain_ir_expr(work: &mut Vec<DropItem>, kind: ExprKind) {
    match kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_)
        | ExprKind::Local(_) => {}
        ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => {
            work.push(DropItem::Expr(*a));
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            work.push(DropItem::Expr(*a));
            work.push(DropItem::Expr(*b));
        }
        ExprKind::Builtin(_, args)
        | ExprKind::Call(_, args)
        | ExprKind::Struct(_, args)
        | ExprKind::Ctor(_, _, args)
        | ExprKind::Tuple(args)
        | ExprKind::Set(args)
        | ExprKind::Seq(args)
        | ExprKind::Enabled(_, args) => {
            work.extend(args.into_iter().map(DropItem::Expr));
        }
        ExprKind::If { cond, then, otherwise } => {
            work.push(DropItem::Expr(*cond));
            work.push(DropItem::Expr(*then));
            work.push(DropItem::Expr(*otherwise));
        }
        ExprKind::Match { scrutinee, arms } => {
            work.push(DropItem::Expr(*scrutinee));
            for (pat, arm) in arms {
                work.push(DropItem::Pattern(pat));
                work.push(DropItem::Expr(arm));
            }
        }
        ExprKind::Let { value, body, .. } => {
            work.push(DropItem::Expr(*value));
            work.push(DropItem::Expr(*body));
        }
        ExprKind::Map(pairs) => {
            for (k, v) in pairs {
                work.push(DropItem::Expr(k));
                work.push(DropItem::Expr(v));
            }
        }
        ExprKind::Update { base, updates } => {
            work.push(DropItem::Expr(*base));
            for (path, value) in updates {
                for step in path {
                    if let PathStep::Index(key) = step {
                        work.push(DropItem::Expr(key));
                    }
                }
                work.push(DropItem::Expr(value));
            }
        }
        ExprKind::Quant { binders, body, .. } => {
            for (_, d) in binders {
                push_domain(work, d);
            }
            work.push(DropItem::Expr(*body));
        }
        ExprKind::SetOf { binders, filter, value } | ExprKind::SeqOf { binders, filter, value } => {
            for (_, d) in binders {
                push_domain(work, d);
            }
            if let Some(filter) = filter {
                work.push(DropItem::Expr(*filter));
            }
            work.push(DropItem::Expr(*value));
        }
        ExprKind::SumOf { binders, value } => {
            for (_, d) in binders {
                push_domain(work, d);
            }
            work.push(DropItem::Expr(*value));
        }
        ExprKind::Choose { domain, body, .. } | ExprKind::MapOf { domain, value: body, .. } => {
            push_domain(work, *domain);
            work.push(DropItem::Expr(*body));
        }
    }
}

fn drain_ir_step(work: &mut Vec<DropItem>, step: Step) {
    match step {
        Step::Yield(e) => work.push(DropItem::Expr(e)),
        Step::Random { domain, outcome, .. } => {
            push_domain(work, domain);
            work.push(DropItem::Expr(outcome));
        }
        Step::Stop => {}
        Step::Let { value, then, .. } => {
            work.push(DropItem::Expr(value));
            work.push(DropItem::Step(*then));
        }
        Step::OneOf { domain, then, .. } => {
            push_domain(work, domain);
            work.push(DropItem::Step(*then));
        }
        Step::Any(branches) => work.extend(branches.into_iter().map(DropItem::Step)),
        Step::If { cond, then, otherwise } => {
            work.push(DropItem::Expr(cond));
            work.push(DropItem::Step(*then));
            work.push(DropItem::Step(*otherwise));
        }
        Step::Match { scrutinee, arms } => {
            work.push(DropItem::Expr(scrutinee));
            for (pat, arm) in arms {
                work.push(DropItem::Pattern(pat));
                work.push(DropItem::Step(arm));
            }
        }
        Step::Bind { args, then, .. } => {
            work.extend(args.into_iter().map(DropItem::Expr));
            work.push(DropItem::Step(*then));
        }
    }
}

impl Drop for Program {
    fn drop(&mut self) {
        // Dismantle deep `Expr`, `Step` and `Pattern` trees iteratively so dropping a `Program`
        // uses O(1) call stack on both native threads and WebKit Workers.
        let mut work = Vec::new();
        for c in self.consts.drain(..) {
            if let Some(e) = c.value {
                work.push(DropItem::Expr(e));
            }
        }
        for f in self.fns.drain(..) {
            work.push(DropItem::Expr(f.body));
        }
        for a in self.actions.drain(..) {
            work.push(DropItem::Step(a.body));
        }
        for prop in self.model.properties.drain(..) {
            work.push(DropItem::Temporal(prop.formula));
        }
        drain(work);
    }
}

/// Drops `step` in a loop, as a `Program` drops its trees: a tree's drop glue takes a frame of
/// the call stack for each level, and its lets, `require`s and `else if`s nest as deep as the
/// spec writes them. For a step that lives outside a `Program`, as the engine's copy of an
/// action's body.
pub fn drop_step(step: Step) {
    drain(vec![DropItem::Step(step)]);
}

/// Drops the trees in `work`, and theirs, without recursion.
fn drain(mut work: Vec<DropItem>) {
    while let Some(item) = work.pop() {
        match item {
            DropItem::Past(p) => p.into_children(|child| work.push(DropItem::Past(child))),
            DropItem::Branch(formula) => match formula {
                BranchFormula::State(_) => {}
                BranchFormula::Not(p) | BranchFormula::Paths(_, p) => {
                    work.push(DropItem::Branch(*p));
                }
                BranchFormula::And(p, q)
                | BranchFormula::Or(p, q)
                | BranchFormula::Implies(p, q) => {
                    work.push(DropItem::Branch(*p));
                    work.push(DropItem::Branch(*q));
                }
            },
            DropItem::Temporal(formula) => match formula {
                Temporal::Branch(p) => work.push(DropItem::Branch(*p)),
                Temporal::Past(p) => work.push(DropItem::Past(*p)),
                Temporal::Probability(..) => {}
                Temporal::State(_, args) | Temporal::Step(_, args) => {
                    work.extend(args.into_iter().map(DropItem::Expr));
                }
                Temporal::Not(p) | Temporal::Always(p) | Temporal::Eventually(p) => {
                    work.push(DropItem::Temporal(*p));
                }
                Temporal::Implies(p, q) | Temporal::LeadsTo(p, q) => {
                    work.push(DropItem::Temporal(*p));
                    work.push(DropItem::Temporal(*q));
                }
                Temporal::And(ps) | Temporal::Or(ps) => {
                    work.extend(ps.into_iter().map(DropItem::Temporal));
                }
                Temporal::All(_, d, p) | Temporal::Any(_, d, p) => {
                    push_domain(&mut work, d);
                    work.push(DropItem::Temporal(*p));
                }
            },
            DropItem::Expr(e) => drain_ir_expr(&mut work, e.kind),
            DropItem::Step(s) => drain_ir_step(&mut work, s),
            DropItem::Pattern(p) => match p {
                Pattern::Wild
                | Pattern::Bool(_)
                | Pattern::Int(_)
                | Pattern::BitVec(_)
                | Pattern::Float(_)
                | Pattern::Rational(_)
                | Pattern::Char(_)
                | Pattern::Str(_)
                | Pattern::Bind(_)
                | Pattern::Atom(..) => {}
                Pattern::Ctor(_, _, items)
                | Pattern::Struct(_, items)
                | Pattern::Tuple(items)
                | Pattern::Or(items) => {
                    work.extend(items.into_iter().map(DropItem::Pattern));
                }
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int_expr(n: i64) -> Expr {
        Expr { kind: ExprKind::Int(n), ty: Ty(1), span: Span { file: 0, lo: 0, hi: 0 } }
    }

    #[test]
    fn expr_visit_preserves_preorder_and_uses_no_call_stack() {
        let leaf = |n| Box::new(int_expr(n));
        let span = Span { file: 0, lo: 0, hi: 0 };
        let tree = Expr {
            kind: ExprKind::If {
                cond: leaf(1),
                then: Box::new(Expr {
                    kind: ExprKind::Binary(BinOp::Add, leaf(2), leaf(3)),
                    ty: Ty(1),
                    span,
                }),
                otherwise: leaf(4),
            },
            ty: Ty(1),
            span,
        };
        let mut seen = Vec::new();
        tree.visit(&mut |e| {
            if let ExprKind::Int(n) = e.kind {
                seen.push(n);
            }
        });
        assert_eq!(seen, vec![1, 2, 3, 4]);

        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let mut cur = int_expr(0);
                for i in 1..=100_000 {
                    cur = Expr {
                        kind: ExprKind::Binary(BinOp::Add, Box::new(cur), Box::new(int_expr(i))),
                        ty: Ty(1),
                        span,
                    };
                }
                let mut count = 0usize;
                let mut last = -1i64;
                cur.visit(&mut |e| {
                    count += 1;
                    if let ExprKind::Int(n) = e.kind {
                        assert_eq!(n, last + 1);
                        last = n;
                    }
                });
                assert_eq!(count, 200_001);
                assert_eq!(last, 100_000);
                // Dismantle iteratively so `Box<Expr>`'s derived Drop doesn't recurse on 64 KiB.
                while let ExprKind::Binary(_, l, _) = cur.kind {
                    cur = *l;
                }
            })
            .expect("spawn 64 KiB thread")
            .join()
            .expect("visit 100k chain without overflow");
    }

    #[test]
    fn drop_step_uses_no_call_stack() {
        // An action's lets, each with a deep expression, in `else if`s: its drop glue would take
        // frames for every level of both.
        let span = Span { file: 0, lo: 0, hi: 0 };
        let sum = |n: i64| {
            (1..n).fold(int_expr(0), |sum, i| Expr {
                kind: ExprKind::Binary(BinOp::Add, Box::new(sum), Box::new(int_expr(i))),
                ty: Ty(1),
                span,
            })
        };
        let lets = (0..100_000).fold(Step::Yield(sum(10)), |then, i| Step::Let {
            local: LocalId(i),
            value: sum(3),
            then: Box::new(then),
        });
        let step = (0..1_000).fold(lets, |otherwise, i| Step::If {
            cond: sum(if i == 0 { 100_000 } else { 10 }),
            then: Box::new(Step::Stop),
            otherwise: Box::new(otherwise),
        });
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || drop_step(step))
            .expect("spawn 64 KiB thread")
            .join()
            .expect("drop a deep step without overflow");
    }

    #[test]
    fn step_visit_preserves_preorder_and_uses_no_call_stack() {
        let tree = Step::If {
            cond: int_expr(1),
            then: Box::new(Step::Bind {
                local: LocalId(0),
                action: ActionId(10),
                args: vec![int_expr(2)],
                then: Box::new(Step::Yield(int_expr(3))),
            }),
            otherwise: Box::new(Step::Any(vec![
                Step::Bind {
                    local: LocalId(1),
                    action: ActionId(20),
                    args: vec![int_expr(4)],
                    then: Box::new(Step::Stop),
                },
                Step::Yield(int_expr(5)),
            ])),
        };
        let mut exprs = Vec::new();
        let mut binds = Vec::new();
        tree.visit(
            &mut |e| {
                if let ExprKind::Int(n) = e.kind {
                    exprs.push(n);
                }
            },
            &mut |a| binds.push(a.index()),
        );
        assert_eq!(exprs, vec![1, 2, 3, 4, 5]);
        assert_eq!(binds, vec![10, 20]);

        let deep = (0..100_000i64).rev().fold(Step::Yield(int_expr(100_000)), |then, i| Step::If {
            cond: int_expr(i),
            then: Box::new(then),
            otherwise: Box::new(Step::Stop),
        });
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let mut last = -1i64;
                deep.visit(
                    &mut |e| {
                        if let ExprKind::Int(n) = e.kind {
                            assert_eq!(n, last + 1);
                            last = n;
                        }
                    },
                    &mut |_| {},
                );
                assert_eq!(last, 100_000);
                drop_step(deep);
            })
            .expect("spawn 64 KiB thread")
            .join()
            .expect("visit 100k step chain without overflow");
    }
}
