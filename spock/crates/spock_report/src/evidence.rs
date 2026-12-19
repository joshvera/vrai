//! The shared verification evidence contract (roadmap §5, F0023): which claims a run requested,
//! what the Rust search observed about each, what an optional Lean observation said, how the two
//! compare, and what an optional certification established.
//!
//! The types here sit outside the search loop. They read results; they never run a search.
//!
//! The trust boundary is [`accept`]. [`AcceptedSafety`] and [`AcceptedReplay`] have private
//! fields, no `Deserialize`, no `Default` and no other constructor, so certified status reaches
//! a [`VerificationReport`] only through a checker verdict bound to the run's identity and
//! request inventory. A [`wire`] record that says `safe` decodes to a [`CertificationCandidate`]
//! and nothing more.
//!
//! Comparison and certification are independent dimensions. [`Comparison`] is computed from the
//! engine and Lean observations alone and never feeds the certified outcome; [`Certification`]
//! never changes what the comparison says.

pub mod proof_only;
pub mod wire;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::{Deserialize, Serialize};

/// Strict exit for a complete, validated, certified success.
pub const EXIT_CERTIFIED: i32 = 0;
/// Strict exit for a validated violation: certification succeeded, the model fails.
pub const EXIT_VIOLATION: i32 = 1;
/// Strict exit for unsupported, partial, subset or inconclusive results.
pub const EXIT_INCOMPLETE: i32 = 15;
/// Strict exit for missing, malformed, rejected or contradictory evidence and tool failure.
pub const EXIT_EVIDENCE: i32 = 150;

// ---------------------------------------------------------------------------------------------
// Validated atoms
// ---------------------------------------------------------------------------------------------

/// Why a value from outside could not become an identity component.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvalidIdentity {
    what: &'static str,
    value: String,
}

impl InvalidIdentity {
    fn new(what: &'static str, value: &str) -> InvalidIdentity {
        InvalidIdentity { what, value: value.to_owned() }
    }
}

impl fmt::Display for InvalidIdentity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid {}: {:?}", self.what, self.value)
    }
}

impl std::error::Error for InvalidIdentity {}

/// A SHA-256 digest the caller computed, as 64 lowercase hex digits.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct Digest(String);

impl Digest {
    pub fn parse(value: &str) -> Result<Digest, InvalidIdentity> {
        let hex =
            value.len() == 64 && value.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
        if !hex {
            return Err(InvalidIdentity::new("digest", value));
        }
        Ok(Digest(value.to_owned()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// An identifier: a model, a binding, a path segment of a qualified name, a capability.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct Name(String);

impl Name {
    pub fn parse(value: &str) -> Result<Name, InvalidIdentity> {
        let mut chars = value.chars();
        let head = chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
        if !head || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return Err(InvalidIdentity::new("name", value));
        }
        Ok(Name(value.to_owned()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Free text with no surrounding whitespace and no control characters: a reason, a revision,
/// a rendered value, a strategy.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct Text(String);

impl Text {
    pub fn parse(value: &str) -> Result<Text, InvalidIdentity> {
        let clean =
            !value.is_empty() && value.trim() == value && !value.chars().any(|c| c.is_control());
        if !clean {
            return Err(InvalidIdentity::new("text", value));
        }
        Ok(Text(value.to_owned()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// A normalized path relative to the source root: no leading `/`, no `.` or `..` or empty
/// segment, no backslash.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct EntryPath(String);

impl EntryPath {
    pub fn parse(value: &str) -> Result<EntryPath, InvalidIdentity> {
        let normalized = !value.is_empty()
            && !value.contains('\\')
            && !value.chars().any(|c| c.is_control())
            && value.split('/').all(|s| !s.is_empty() && s != "." && s != "..");
        if !normalized {
            return Err(InvalidIdentity::new("entry path", value));
        }
        Ok(EntryPath(value.to_owned()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// A resolved claim name: defining module, owner and member, `::`-separated.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct QualifiedName(String);

impl QualifiedName {
    pub fn parse(value: &str) -> Result<QualifiedName, InvalidIdentity> {
        if value.split("::").any(|segment| Name::parse(segment).is_err()) {
            return Err(InvalidIdentity::new("qualified name", value));
        }
        Ok(QualifiedName(value.to_owned()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

macro_rules! string_conversions {
    ($($ty:ident),*) => {$(
        impl TryFrom<String> for $ty {
            type Error = InvalidIdentity;
            fn try_from(value: String) -> Result<$ty, InvalidIdentity> {
                $ty::parse(&value)
            }
        }

        impl From<$ty> for String {
            fn from(value: $ty) -> String {
                value.0
            }
        }

        impl fmt::Display for $ty {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(&self.0)
            }
        }
    )*};
}

string_conversions!(Digest, Name, Text, EntryPath, QualifiedName);

/// A map from input that names a key twice is malformed, not last-one-wins.
fn unique_map<'de, D, K, V>(deserializer: D) -> Result<BTreeMap<K, V>, D::Error>
where
    D: serde::Deserializer<'de>,
    K: Deserialize<'de> + Ord,
    V: Deserialize<'de>,
{
    struct Unique<K, V>(std::marker::PhantomData<(K, V)>);

    impl<'de, K: Deserialize<'de> + Ord, V: Deserialize<'de>> serde::de::Visitor<'de> for Unique<K, V> {
        type Value = BTreeMap<K, V>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a map with distinct keys")
        }

        fn visit_map<A: serde::de::MapAccess<'de>>(
            self,
            mut map: A,
        ) -> Result<Self::Value, A::Error> {
            let mut out = BTreeMap::new();
            while let Some((key, value)) = map.next_entry()? {
                if out.insert(key, value).is_some() {
                    return Err(serde::de::Error::custom("duplicate key"));
                }
            }
            Ok(out)
        }
    }

    deserializer.deserialize_map(Unique(std::marker::PhantomData))
}

/// A set from input that lists a member twice is malformed, not silently collapsed.
fn unique_set<'de, D, T>(deserializer: D) -> Result<BTreeSet<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de> + Ord,
{
    let items = Vec::<T>::deserialize(deserializer)?;
    let count = items.len();
    let set: BTreeSet<T> = items.into_iter().collect();
    if set.len() != count {
        return Err(serde::de::Error::custom("duplicate member"));
    }
    Ok(set)
}

// ---------------------------------------------------------------------------------------------
// Run identity
// ---------------------------------------------------------------------------------------------

/// The selected model and its concrete bindings, by declared name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelBinding {
    pub model: Name,
    #[serde(deserialize_with = "unique_map")]
    pub bindings: BTreeMap<Name, Text>,
}

/// One model of one source entry: the F0023 `(entry path, model instance)` prefix of a key.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelKey {
    pub entry: EntryPath,
    pub binding: ModelBinding,
}

/// Which language a run admitted (roadmap §6.1). Upstream-compatible admission names every
/// capability it enables; the set is part of the identity.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum ExecutionProfile {
    Standard,
    UpstreamCompatible {
        #[serde(deserialize_with = "unique_set")]
        capabilities: BTreeSet<Name>,
    },
}

/// The tools whose revisions decide an answer.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ToolIdentity {
    pub spock: Text,
    pub exporter: Text,
    /// The independent checker's revision, when one runs.
    pub checker: Option<Text>,
}

/// The certification toolchain, strategy and trusted assumptions, when certification is
/// requested.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertificationSetup {
    pub toolchain: Text,
    pub strategy: Text,
    #[serde(deserialize_with = "unique_set")]
    pub assumptions: BTreeSet<Text>,
}

/// Everything a run's evidence is about (roadmap §5.3). Two receipts bind the same run only if
/// their identities are equal, field for field.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RunIdentity {
    pub model: ModelKey,
    /// The complete imported source graph, not just the entry file.
    pub graph: Digest,
    /// Actual settings, reductions, constraints, terminal policy, fairness, backend, limits
    /// and mode, as the caller canonicalized them.
    pub settings: Digest,
    pub profile: ExecutionProfile,
    pub tools: ToolIdentity,
    pub certification: Option<CertificationSetup>,
    /// A fresh identifier for this invocation, so a stored receipt cannot answer a new run.
    pub invocation: Text,
}

// ---------------------------------------------------------------------------------------------
// Requests
// ---------------------------------------------------------------------------------------------

/// The F0023 claim kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ClaimKind {
    Invariant,
    StepProperty,
    Temporal,
    Law,
    Refinement,
}

impl ClaimKind {
    /// Whether typed safety (`SafeC`) decides a claim of this kind.
    pub fn is_safety(self) -> bool {
        matches!(self, ClaimKind::Invariant | ClaimKind::StepProperty)
    }
}

/// A span in a source file of the graph.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceSite {
    pub file: EntryPath,
    pub lo: u32,
    pub hi: u32,
}

/// What produced a request that does not appear in the source as written.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Generator {
    Law,
    Refinement,
    Inline,
    Assumption,
    Expansion,
}

/// Where a request comes from. Part of its identity: two occurrences of one expression at two
/// sites are two requests.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Origin {
    Source {
        site: SourceSite,
    },
    /// A declaration named by a model setting list (`invariants`, `step_properties`, ...) at
    /// `position`. The IR keeps the declaration's site but not the list entry's, so the
    /// position is what tells two listings of one declaration apart.
    Setting {
        site: SourceSite,
        position: u32,
    },
    Generated {
        by: Generator,
        site: SourceSite,
        index: u32,
    },
}

/// One requested claim (roadmap §5.3): the F0023 key extended with the effective occurrence
/// index, specialization and origin. The occurrence is the request's position in the model's
/// ordered effective inventory, so repeated occurrences of one expression stay distinct.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RequestKey {
    pub model: ModelKey,
    pub kind: ClaimKind,
    pub name: QualifiedName,
    pub specialization: Vec<Text>,
    pub occurrence: u32,
    pub origin: Origin,
}

/// Whether a request resolved to a declaration. An unresolved one stays in the inventory.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Resolution {
    Resolved,
    Unresolved { reason: Text },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub key: RequestKey,
    pub resolution: Resolution,
}

/// Model checks that are not named claims, recorded separately (F0023 §3).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Mandatory {
    Assumptions,
    Initialization,
    TypeChecks,
    Constraints,
    Deadlock,
}

/// The independent inventory of one model's requests, in effective order, and its mandatory
/// obligations. Construction rejects duplicates and foreign keys before any lookup.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RequestInventory {
    model: ModelKey,
    requests: Vec<Request>,
    mandatory: BTreeSet<Mandatory>,
}

impl RequestInventory {
    pub fn new(
        model: ModelKey,
        requests: Vec<Request>,
        mandatory: BTreeSet<Mandatory>,
    ) -> Result<RequestInventory, EvidenceError> {
        if mandatory.is_empty() {
            return Err(EvidenceError::Inventory(InventoryError::NoMandatory));
        }
        for (index, request) in requests.iter().enumerate() {
            if request.key.model != model {
                return Err(EvidenceError::Inventory(InventoryError::ForeignModel(Box::new(
                    request.key.clone(),
                ))));
            }
            if usize::try_from(request.key.occurrence) != Ok(index) {
                let first = requests.iter().find(|r| r.key.occurrence == request.key.occurrence);
                return Err(EvidenceError::Inventory(match first {
                    Some(first) if !std::ptr::eq(first, request) => InventoryError::Duplicate(
                        Box::new(first.key.clone()),
                        Box::new(request.key.clone()),
                    ),
                    _ => InventoryError::OutOfOrder(Box::new(request.key.clone())),
                }));
            }
            // Two intentional occurrences differ in origin. Equal in everything but the
            // index, they are one occurrence transported twice.
            let same_site = |other: &&Request| {
                other.key.kind == request.key.kind
                    && other.key.name == request.key.name
                    && other.key.specialization == request.key.specialization
                    && other.key.origin == request.key.origin
            };
            if let Some(first) = requests.get(..index).and_then(|r| r.iter().find(same_site)) {
                return Err(EvidenceError::Inventory(InventoryError::Duplicate(
                    Box::new(first.key.clone()),
                    Box::new(request.key.clone()),
                )));
            }
        }
        Ok(RequestInventory { model, requests, mandatory })
    }

    pub fn model(&self) -> &ModelKey {
        &self.model
    }

    pub fn requests(&self) -> &[Request] {
        &self.requests
    }

    pub fn mandatory(&self) -> &BTreeSet<Mandatory> {
        &self.mandatory
    }

    fn get(&self, key: &RequestKey) -> Option<&Request> {
        let index = usize::try_from(key.occurrence).ok()?;
        self.requests.get(index).filter(|r| r.key == *key)
    }

    /// The resolved safety requests a typed safety certificate must cover exactly.
    fn safety_keys(&self) -> BTreeSet<&RequestKey> {
        self.requests
            .iter()
            .filter(|r| r.key.kind.is_safety() && r.resolution == Resolution::Resolved)
            .map(|r| &r.key)
            .collect()
    }

    fn has_unresolved_safety(&self) -> bool {
        self.requests.iter().any(|r| r.key.kind.is_safety() && r.resolution != Resolution::Resolved)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InventoryError {
    NoMandatory,
    ForeignModel(Box<RequestKey>),
    /// Two requests claim one occurrence: both locations.
    Duplicate(Box<RequestKey>, Box<RequestKey>),
    OutOfOrder(Box<RequestKey>),
}

// ---------------------------------------------------------------------------------------------
// Statuses
// ---------------------------------------------------------------------------------------------

/// What a reported violation looked like before any independent replay.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawViolation {
    /// The engine's exit for it.
    pub exit: i32,
    /// The engine's name for the violated predicate.
    pub reported: Text,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "reason", deny_unknown_fields)]
pub enum UnknownReason {
    /// Decision 5: an engine violation without independent replay. The raw report is kept.
    UnvalidatedViolation {
        violation: RawViolation,
    },
    Budget {
        resource: Text,
    },
    OpenObligation {
        obligation: Text,
    },
    NotShown {
        detail: Text,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "reason", deny_unknown_fields)]
pub enum UnsupportedReason {
    Translation {
        detail: Text,
    },
    Shape {
        detail: Text,
    },
    Setting {
        detail: Text,
    },
    Unresolved {
        detail: Text,
    },
    Dependency {
        setting: Setting,
        detail: Text,
    },
    /// The certification driver's first specific refusal.
    Refused {
        detail: Text,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "reason", deny_unknown_fields)]
pub enum OmissionReason {
    NotRequested,
    Policy {
        detail: Text,
    },
    PrerequisiteUnavailable {
        detail: Text,
    },
    /// The certified scope does not decide this kind of claim.
    OutsideScope,
    /// An earlier decisive failure stopped the check first.
    StoppedAtFailure,
}

/// One claim's status within one evidence tier (F0023 §2).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "status", content = "why", deny_unknown_fields)]
pub enum ClaimStatus {
    Established,
    Refuted,
    Unknown(UnknownReason),
    Unsupported(UnsupportedReason),
    Unchecked(OmissionReason),
}

impl ClaimStatus {
    fn is_established(&self) -> bool {
        matches!(self, ClaimStatus::Established)
    }

    fn is_refuted(&self) -> bool {
        matches!(self, ClaimStatus::Refuted)
    }

    fn is_unvalidated_violation(&self) -> bool {
        matches!(self, ClaimStatus::Unknown(UnknownReason::UnvalidatedViolation { .. }))
    }
}

/// What the Rust search said about one claim or mandatory obligation. A complete exploration
/// establishes; a reported violation stays unknown. Only a [`VerificationReport`] promotes it,
/// in [`VerificationReport::engine_status`], when its accepted replay names this request.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct EngineObservation {
    status: ClaimStatus,
}

impl EngineObservation {
    /// A complete exploration found no violation.
    pub fn established() -> EngineObservation {
        EngineObservation { status: ClaimStatus::Established }
    }

    /// The engine reported a violation. Without replay this is unknown, with the raw report.
    pub fn reported_violation(violation: RawViolation) -> EngineObservation {
        EngineObservation {
            status: ClaimStatus::Unknown(UnknownReason::UnvalidatedViolation { violation }),
        }
    }

    pub fn unknown(reason: UnknownReason) -> EngineObservation {
        EngineObservation { status: ClaimStatus::Unknown(reason) }
    }

    pub fn unsupported(reason: UnsupportedReason) -> EngineObservation {
        EngineObservation { status: ClaimStatus::Unsupported(reason) }
    }

    pub fn unchecked(reason: OmissionReason) -> EngineObservation {
        EngineObservation { status: ClaimStatus::Unchecked(reason) }
    }

    pub fn status(&self) -> &ClaimStatus {
        &self.status
    }
}

/// How a Lean observation was evaluated (F0023, evidence tiers).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EvaluationRoute {
    Kernel,
    Native,
    Executable,
}

/// A Lean-side observation of one claim, such as `pipeline props`. It feeds the comparison
/// only. Without an accepted certificate it never contributes to the certified outcome.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanObservation {
    pub status: ClaimStatus,
    pub route: EvaluationRoute,
}

/// A setting a claim's meaning depends on (roadmap §5.5).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Setting {
    Fairness,
    StateConstraint,
    StepConstraint,
    Symmetry,
    View,
    Reduction,
    Terminal,
    RefinementMapping,
    Assumptions,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "status", deny_unknown_fields)]
pub enum DependencyStatus {
    Applied,
    Irrelevant {
        reason: Text,
    },
    /// Unsupported fairness is never empty fairness: the claim cannot be completed.
    Unsupported {
        reason: Text,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DependencyResult {
    pub setting: Setting,
    pub status: DependencyStatus,
}

// ---------------------------------------------------------------------------------------------
// Comparison
// ---------------------------------------------------------------------------------------------

/// A decisive answer, for comparing two tiers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Decision {
    Established,
    Refuted,
}

impl Decision {
    fn of(status: &ClaimStatus) -> Option<Decision> {
        match status {
            ClaimStatus::Established => Some(Decision::Established),
            ClaimStatus::Refuted => Some(Decision::Refuted),
            _ => None,
        }
    }
}

/// Whether the engine and Lean observations agree. Computed from the two observations alone:
/// agreement is not certification, and certification does not overwrite a disagreement.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "comparison", deny_unknown_fields)]
pub enum Comparison {
    NotRun,
    /// At least one side gave no decisive answer.
    Unavailable,
    Agreed {
        decision: Decision,
        route: EvaluationRoute,
    },
    Disagreed {
        engine: Decision,
        lean: Decision,
        route: EvaluationRoute,
    },
}

impl Comparison {
    pub fn of(engine: &EngineObservation, lean: Option<&LeanObservation>) -> Comparison {
        let Some(lean) = lean else { return Comparison::NotRun };
        match (Decision::of(&engine.status), Decision::of(&lean.status)) {
            (Some(e), Some(l)) if e == l => Comparison::Agreed { decision: e, route: lean.route },
            (Some(engine), Some(l)) => Comparison::Disagreed { engine, lean: l, route: lean.route },
            _ => Comparison::Unavailable,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Certification
// ---------------------------------------------------------------------------------------------

/// What a certificate is about (roadmap §5.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CertifiedScope {
    TypedModel,
    SourceModel,
}

/// What an invocation demands of certification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EvidenceRequirement {
    Observe,
    RequireTypedCertification,
    RequireSourceCertification,
}

impl EvidenceRequirement {
    /// The scope a strict invocation requires, or None when it only observes.
    pub fn required_scope(self) -> Option<CertifiedScope> {
        match self {
            EvidenceRequirement::Observe => None,
            EvidenceRequirement::RequireTypedCertification => Some(CertifiedScope::TypedModel),
            EvidenceRequirement::RequireSourceCertification => Some(CertifiedScope::SourceModel),
        }
    }
}

/// An accepted typed or source safety certificate: every resolved safety request of the
/// inventory, exactly, with at least one discharged obligation. Only [`accept`] makes one.
///
/// It never decodes from input:
///
/// ```compile_fail,E0277
/// fn decodable<T: serde::de::DeserializeOwned>() {}
/// decodable::<spock_report::evidence::AcceptedSafety>();
/// ```
///
/// while the driver's record does:
///
/// ```
/// fn decodable<T: serde::de::DeserializeOwned>() {}
/// decodable::<spock_report::evidence::wire::CertificationRecord>();
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedSafety {
    identity: RunIdentity,
    /// The complete inventory, mandatory obligations included, that acceptance checked.
    inventory: RequestInventory,
    scope: CertifiedScope,
    covered: BTreeSet<RequestKey>,
    obligations: u64,
    receipt: Digest,
}

impl AcceptedSafety {
    pub fn identity(&self) -> &RunIdentity {
        &self.identity
    }

    pub fn scope(&self) -> CertifiedScope {
        self.scope
    }

    pub fn covered(&self) -> &BTreeSet<RequestKey> {
        &self.covered
    }

    pub fn obligations(&self) -> u64 {
        self.obligations
    }

    pub fn receipt(&self) -> &Digest {
        &self.receipt
    }
}

/// An accepted replay of a violation of one requested safety claim. Only [`accept`] makes one.
///
/// ```compile_fail,E0277
/// fn decodable<T: serde::de::DeserializeOwned>() {}
/// decodable::<spock_report::evidence::AcceptedReplay>();
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedReplay {
    identity: RunIdentity,
    /// The complete inventory, mandatory obligations included, that acceptance checked.
    inventory: RequestInventory,
    scope: CertifiedScope,
    key: RequestKey,
    trace: Digest,
    receipt: Digest,
}

impl AcceptedReplay {
    pub fn identity(&self) -> &RunIdentity {
        &self.identity
    }

    pub fn scope(&self) -> CertifiedScope {
        self.scope
    }

    pub fn key(&self) -> &RequestKey {
        &self.key
    }

    pub fn trace(&self) -> &Digest {
        &self.trace
    }

    pub fn receipt(&self) -> &Digest {
        &self.receipt
    }
}

/// The driver's first specific reason it could not decide the scope, and the requests it names.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FirstRefusal {
    pub reason: Text,
    #[serde(deserialize_with = "unique_set")]
    pub affected: BTreeSet<RequestKey>,
}

/// The exhausted resource or open obligation that left certification undecided.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OpenObligation {
    pub obligation: Text,
}

/// The certification outcome of one run (the #556 driver's four outcomes, and not requested).
/// Collector and transport failures are [`EvidenceError`]s, never one of these.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Certification {
    NotRequested,
    Unsupported(FirstRefusal),
    Inconclusive(OpenObligation),
    Safe(AcceptedSafety),
    Violation(AcceptedReplay),
}

impl Certification {
    /// This claim's status in the certified tier.
    fn status(&self, request: &Request) -> ClaimStatus {
        let key = &request.key;
        if let Resolution::Unresolved { reason } = &request.resolution {
            return ClaimStatus::Unsupported(UnsupportedReason::Unresolved {
                detail: reason.clone(),
            });
        }
        match self {
            Certification::NotRequested => ClaimStatus::Unchecked(OmissionReason::NotRequested),
            Certification::Unsupported(refusal) if refusal.affected.contains(key) => {
                ClaimStatus::Unsupported(UnsupportedReason::Refused {
                    detail: refusal.reason.clone(),
                })
            }
            Certification::Unsupported(refusal) => {
                ClaimStatus::Unchecked(OmissionReason::PrerequisiteUnavailable {
                    detail: refusal.reason.clone(),
                })
            }
            Certification::Inconclusive(open) if key.kind.is_safety() => {
                ClaimStatus::Unknown(UnknownReason::OpenObligation {
                    obligation: open.obligation.clone(),
                })
            }
            Certification::Inconclusive(_) => ClaimStatus::Unchecked(OmissionReason::OutsideScope),
            Certification::Safe(safe) if safe.covered.contains(key) => ClaimStatus::Established,
            Certification::Safe(_) => ClaimStatus::Unchecked(OmissionReason::OutsideScope),
            Certification::Violation(replay) if replay.key == *key => ClaimStatus::Refuted,
            Certification::Violation(_) => ClaimStatus::Unchecked(OmissionReason::StoppedAtFailure),
        }
    }

    /// A mandatory obligation's status in the certified tier: typed safety includes them all.
    fn mandatory_status(&self) -> ClaimStatus {
        match self {
            Certification::Safe(_) => ClaimStatus::Established,
            Certification::NotRequested => ClaimStatus::Unchecked(OmissionReason::NotRequested),
            Certification::Unsupported(refusal) => {
                ClaimStatus::Unsupported(UnsupportedReason::Refused {
                    detail: refusal.reason.clone(),
                })
            }
            Certification::Inconclusive(open) => {
                ClaimStatus::Unknown(UnknownReason::OpenObligation {
                    obligation: open.obligation.clone(),
                })
            }
            Certification::Violation(_) => ClaimStatus::Unchecked(OmissionReason::StoppedAtFailure),
        }
    }

    /// The run and complete inventory an accepted certificate was checked against.
    fn accepted_binding(&self) -> Option<(&RunIdentity, &RequestInventory)> {
        match self {
            Certification::Safe(safe) => Some((&safe.identity, &safe.inventory)),
            Certification::Violation(replay) => Some((&replay.identity, &replay.inventory)),
            _ => None,
        }
    }

    fn scope(&self) -> Option<CertifiedScope> {
        match self {
            Certification::Safe(safe) => Some(safe.scope),
            Certification::Violation(replay) => Some(replay.scope),
            _ => None,
        }
    }
}

/// What a driver claimed, decoded and validated in shape but not trusted. [`accept`] decides
/// whether it becomes a [`Certification`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertificationCandidate {
    pub identity: RunIdentity,
    pub scope: CertifiedScope,
    pub claim: CandidateClaim,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CandidateClaim {
    Safe { covered: Vec<RequestKey>, obligations: u64, receipt: Digest },
    Violation { key: RequestKey, origin: ModelKey, trace: Digest, receipt: Digest },
    Unsupported { reason: Text, affected: Vec<RequestKey> },
    Inconclusive { obligation: Text },
}

/// What the independent checker process did with the candidate's artifact, as the invoking
/// process observed it. Opaque: the only way to an accepting verdict is
/// [`CheckerVerdict::from_process`], given the digest of the bytes the caller itself sent and
/// the process's own exit and output. It never decodes from input:
///
/// ```compile_fail,E0277
/// fn decodable<T: serde::de::DeserializeOwned>() {}
/// decodable::<spock_report::evidence::CheckerVerdict>();
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerVerdict(Verdict);

#[derive(Debug, Clone, PartialEq, Eq)]
enum Verdict {
    /// The checker accepted the artifact whose bytes have this digest.
    Accepted {
        receipt: Digest,
    },
    Refused {
        reason: Text,
    },
    Failed {
        exit: Option<i32>,
    },
    TimedOut,
    NotRun,
}

impl CheckerVerdict {
    /// The checker process the caller ran on the bytes whose digest is `sent`: exit 0 with
    /// exactly `certified` accepts them, exit 1 with `uncertified: <reason>` refuses, and
    /// anything else, a signal included (`exit` None), is a tool failure.
    pub fn from_process(sent: Digest, exit: Option<i32>, stdout: &[u8]) -> CheckerVerdict {
        let refusal = std::str::from_utf8(stdout)
            .ok()
            .and_then(|out| out.strip_prefix("uncertified: "))
            .and_then(|reason| Text::parse(reason.trim_end_matches('\n')).ok());
        CheckerVerdict(match (exit, stdout) {
            (Some(0), b"certified\n") => Verdict::Accepted { receipt: sent },
            (Some(1), _) if refusal.is_some() => match refusal {
                Some(reason) => Verdict::Refused { reason },
                None => Verdict::Failed { exit },
            },
            _ => Verdict::Failed { exit },
        })
    }

    /// The checker did not finish within the caller's limit.
    pub fn timed_out() -> CheckerVerdict {
        CheckerVerdict(Verdict::TimedOut)
    }

    /// No checker ran: enough for a refusal, never for an accepted certificate.
    pub fn not_run() -> CheckerVerdict {
        CheckerVerdict(Verdict::NotRun)
    }
}

/// What the invocation expects a candidate to be about.
#[derive(Debug, Clone, Copy)]
pub struct Expected<'a> {
    pub identity: &'a RunIdentity,
    pub inventory: &'a RequestInventory,
    pub scope: CertifiedScope,
}

/// Why required evidence is absent, unusable or contradictory. Every one exits 150 in strict
/// mode, and none is an unsupported-language classification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvidenceError {
    Missing,
    Malformed(String),
    TimedOut,
    ToolFailure {
        exit: Option<i32>,
    },
    Rejected(Rejection),
    Inventory(InventoryError),
    /// The results do not cover the inventory one for one.
    Coverage(CoverageError),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rejection {
    Model {
        expected: Box<ModelKey>,
        found: Box<ModelKey>,
    },
    SourceGraph {
        expected: Digest,
        found: Digest,
    },
    Identity,
    Scope {
        expected: CertifiedScope,
        found: CertifiedScope,
    },
    CheckerRefused(Text),
    /// The checker's verdict contradicts the candidate's outcome.
    CheckerContradiction,
    Receipt {
        candidate: Digest,
        checker: Digest,
    },
    NoObligations,
    DuplicateCoverage(Box<RequestKey>),
    /// A covered key that the inventory does not request as a resolved safety claim.
    UnrequestedCoverage(Box<RequestKey>),
    MissingCoverage(Box<RequestKey>),
    UnresolvedSafety,
    /// The replay's origin is a different model than the one requested.
    CrossedOrigin(Box<ModelKey>),
    UnrequestedKey(Box<RequestKey>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoverageError {
    Duplicate(Box<RequestKey>),
    Missing(Box<RequestKey>),
    Unexpected(Box<RequestKey>),
    DuplicateMandatory(Mandatory),
    MissingMandatory(Mandatory),
    UnexpectedMandatory(Mandatory),
    /// The report and its accepted certificate name different runs or inventories.
    Identity,
}

fn reject(rejection: Rejection) -> EvidenceError {
    EvidenceError::Rejected(rejection)
}

/// The trust boundary. Turn a candidate and the checker's verdict into a [`Certification`] only
/// if both are bound to exactly the expected run, scope and request inventory.
pub fn accept(
    candidate: CertificationCandidate,
    checker: CheckerVerdict,
    expected: &Expected,
) -> Result<Certification, EvidenceError> {
    bind_identity(&candidate.identity, expected.identity)?;
    if candidate.scope != expected.scope {
        return Err(reject(Rejection::Scope { expected: expected.scope, found: candidate.scope }));
    }
    let inventory = expected.inventory;
    match candidate.claim {
        CandidateClaim::Safe { covered, obligations, receipt } => {
            checker_accepted(&checker, &receipt)?;
            if obligations == 0 {
                return Err(reject(Rejection::NoObligations));
            }
            if inventory.has_unresolved_safety() {
                return Err(reject(Rejection::UnresolvedSafety));
            }
            let covered = exact_safety_cover(inventory, covered)?;
            Ok(Certification::Safe(AcceptedSafety {
                identity: candidate.identity,
                inventory: inventory.clone(),
                scope: candidate.scope,
                covered,
                obligations,
                receipt,
            }))
        }
        CandidateClaim::Violation { key, origin, trace, receipt } => {
            checker_accepted(&checker, &receipt)?;
            if origin != expected.identity.model {
                return Err(reject(Rejection::CrossedOrigin(Box::new(origin))));
            }
            let requested = inventory
                .get(&key)
                .is_some_and(|r| r.key.kind.is_safety() && r.resolution == Resolution::Resolved);
            if !requested {
                return Err(reject(Rejection::UnrequestedKey(Box::new(key))));
            }
            Ok(Certification::Violation(AcceptedReplay {
                identity: candidate.identity,
                inventory: inventory.clone(),
                scope: candidate.scope,
                key,
                trace,
                receipt,
            }))
        }
        CandidateClaim::Unsupported { reason, affected } => {
            checker_declined(&checker)?;
            let affected = requested_keys(inventory, affected)?;
            Ok(Certification::Unsupported(FirstRefusal { reason, affected }))
        }
        CandidateClaim::Inconclusive { obligation } => {
            checker_declined(&checker)?;
            Ok(Certification::Inconclusive(OpenObligation { obligation }))
        }
    }
}

fn bind_identity(found: &RunIdentity, expected: &RunIdentity) -> Result<(), EvidenceError> {
    if found.model != expected.model {
        return Err(reject(Rejection::Model {
            expected: Box::new(expected.model.clone()),
            found: Box::new(found.model.clone()),
        }));
    }
    if found.graph != expected.graph {
        return Err(reject(Rejection::SourceGraph {
            expected: expected.graph.clone(),
            found: found.graph.clone(),
        }));
    }
    if found != expected {
        return Err(reject(Rejection::Identity));
    }
    Ok(())
}

fn checker_accepted(checker: &CheckerVerdict, receipt: &Digest) -> Result<(), EvidenceError> {
    match &checker.0 {
        Verdict::Accepted { receipt: checked } if checked == receipt => Ok(()),
        Verdict::Accepted { receipt: checked } => {
            Err(reject(Rejection::Receipt { candidate: receipt.clone(), checker: checked.clone() }))
        }
        Verdict::Refused { reason } => Err(reject(Rejection::CheckerRefused(reason.clone()))),
        Verdict::Failed { exit } => Err(EvidenceError::ToolFailure { exit: *exit }),
        Verdict::TimedOut => Err(EvidenceError::TimedOut),
        Verdict::NotRun => Err(EvidenceError::Missing),
    }
}

/// A refusal needs no checker, but a checker that accepted something contradicts it.
fn checker_declined(checker: &CheckerVerdict) -> Result<(), EvidenceError> {
    match &checker.0 {
        Verdict::NotRun | Verdict::Refused { .. } => Ok(()),
        Verdict::Accepted { .. } => Err(reject(Rejection::CheckerContradiction)),
        Verdict::Failed { exit } => Err(EvidenceError::ToolFailure { exit: *exit }),
        Verdict::TimedOut => Err(EvidenceError::TimedOut),
    }
}

/// The covered keys as a set equal to the inventory's resolved safety requests: a bijection,
/// not a count match.
fn exact_safety_cover(
    inventory: &RequestInventory,
    covered: Vec<RequestKey>,
) -> Result<BTreeSet<RequestKey>, EvidenceError> {
    let required = inventory.safety_keys();
    let mut set = BTreeSet::new();
    for key in covered {
        if !required.contains(&key) {
            return Err(reject(Rejection::UnrequestedCoverage(Box::new(key))));
        }
        if set.contains(&key) {
            return Err(reject(Rejection::DuplicateCoverage(Box::new(key))));
        }
        set.insert(key);
    }
    if let Some(missing) = required.into_iter().find(|k| !set.contains(*k)) {
        return Err(reject(Rejection::MissingCoverage(Box::new(missing.clone()))));
    }
    Ok(set)
}

fn requested_keys(
    inventory: &RequestInventory,
    keys: Vec<RequestKey>,
) -> Result<BTreeSet<RequestKey>, EvidenceError> {
    let mut set = BTreeSet::new();
    for key in keys {
        if inventory.get(&key).is_none() {
            return Err(reject(Rejection::UnrequestedKey(Box::new(key))));
        }
        set.insert(key);
    }
    Ok(set)
}

// ---------------------------------------------------------------------------------------------
// Results and aggregation
// ---------------------------------------------------------------------------------------------

/// One requested claim's results in every dimension but certification, which is per run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClaimResult {
    key: RequestKey,
    dependencies: Vec<DependencyResult>,
    engine: EngineObservation,
    lean: Option<LeanObservation>,
    comparison: Comparison,
}

impl ClaimResult {
    pub fn new(
        key: RequestKey,
        dependencies: Vec<DependencyResult>,
        engine: EngineObservation,
        lean: Option<LeanObservation>,
    ) -> ClaimResult {
        let comparison = Comparison::of(&engine, lean.as_ref());
        ClaimResult { key, dependencies, engine, lean, comparison }
    }

    pub fn key(&self) -> &RequestKey {
        &self.key
    }

    pub fn dependencies(&self) -> &[DependencyResult] {
        &self.dependencies
    }

    pub fn engine(&self) -> &EngineObservation {
        &self.engine
    }

    pub fn lean(&self) -> Option<&LeanObservation> {
        self.lean.as_ref()
    }

    pub fn comparison(&self) -> &Comparison {
        &self.comparison
    }

    fn unsupported_dependency(&self) -> Option<&DependencyResult> {
        self.dependencies.iter().find(|d| matches!(d.status, DependencyStatus::Unsupported { .. }))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MandatoryResult {
    pub obligation: Mandatory,
    pub engine: EngineObservation,
    /// A Lean-side observation of the obligation, shown in the Lean observation tier.
    pub lean: Option<LeanObservation>,
}

/// Whether the run covered every model of its selection or a filtered subset.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RunScope {
    Model,
    Subset,
}

/// The raw execution the engine tier came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawExecution {
    /// The search's exit, or `None` when no search ran (a request the strict path classifies
    /// as unsupported before collecting).
    pub exit: Option<i32>,
    /// Whether the engine result came from a cache rather than this invocation's search.
    pub cached: bool,
}

/// The F0023 §4 aggregation, first matching row.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Aggregate {
    Failure,
    Complete,
    PartialSafety,
    Incomplete,
}

/// The engine tier's aggregate. It renders as `engine_*` and never satisfies a strict exit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct EngineOutcome(pub Aggregate);

impl EngineOutcome {
    pub fn as_str(self) -> &'static str {
        match self.0 {
            Aggregate::Failure => "engine_failure",
            Aggregate::Complete => "engine_complete",
            Aggregate::PartialSafety => "engine_partial_safety",
            Aggregate::Incomplete => "engine_incomplete",
        }
    }
}

/// The Lean observation tier's aggregate (F0023 §4's Lean tier over observations such as
/// `pipeline props`). It renders as `lean_*` and is shown, never used for a strict exit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LeanOutcome(pub Aggregate);

impl LeanOutcome {
    pub fn as_str(self) -> &'static str {
        match self.0 {
            Aggregate::Failure => "lean_failure",
            Aggregate::Complete => "lean_complete",
            Aggregate::PartialSafety => "lean_partial_safety",
            Aggregate::Incomplete => "lean_incomplete",
        }
    }
}

/// The certified tier's aggregate: F0023's unqualified `outcome`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CertifiedOutcome(pub Aggregate);

impl CertifiedOutcome {
    pub fn as_str(self) -> &'static str {
        match self.0 {
            Aggregate::Failure => "failure",
            Aggregate::Complete => "complete",
            Aggregate::PartialSafety => "partial_safety",
            Aggregate::Incomplete => "incomplete",
        }
    }
}

/// One tier's input to [`aggregate`]: each claim's status and whether its dependencies are
/// discharged.
struct Tier<'a> {
    mandatory: Vec<&'a ClaimStatus>,
    claims: Vec<(ClaimStatus, bool)>,
}

/// F0023 §4 for one model and one tier. `base` needs a nonempty mandatory set, all established;
/// a model with no named requests completes on `base` alone (F0023 §4, stateful models).
fn aggregate(tier: &Tier) -> Aggregate {
    let failed = tier.mandatory.iter().any(|s| s.is_refuted())
        || tier.claims.iter().any(|(s, _)| s.is_refuted());
    let base = !tier.mandatory.is_empty() && tier.mandatory.iter().all(|s| s.is_established());
    let covered = tier.claims.iter().all(|(_, discharged)| *discharged);
    let all = tier.claims.iter().all(|(s, _)| s.is_established());
    match () {
        _ if failed => Aggregate::Failure,
        _ if base && covered && all => Aggregate::Complete,
        _ if base => Aggregate::PartialSafety,
        _ => Aggregate::Incomplete,
    }
}

/// An engine result that contradicts an accepted certificate about the same claim.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Contradiction {
    pub subject: Subject,
    pub engine: ClaimStatus,
    pub certified: ClaimStatus,
}

/// A named claim or a mandatory obligation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Subject {
    Claim(RequestKey),
    Mandatory(Mandatory),
}

/// One model's evidence: identity, inventory, raw execution, each claim's results and the
/// run's certification. Built only by [`VerificationReport::assemble`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerificationReport {
    identity: RunIdentity,
    inventory: RequestInventory,
    scope: RunScope,
    raw: RawExecution,
    claims: Vec<ClaimResult>,
    mandatory: Vec<MandatoryResult>,
    certification: Certification,
}

impl VerificationReport {
    /// Check exact one-for-one coverage of the inventory's requests and mandatory obligations,
    /// and that the inventory and any accepted certificate name this identity.
    pub fn assemble(
        identity: RunIdentity,
        inventory: RequestInventory,
        scope: RunScope,
        raw: RawExecution,
        claims: Vec<ClaimResult>,
        mandatory: Vec<MandatoryResult>,
        certification: Certification,
    ) -> Result<VerificationReport, EvidenceError> {
        let coverage = |e| EvidenceError::Coverage(e);
        if inventory.model != identity.model {
            return Err(coverage(CoverageError::Identity));
        }
        if let Some((accepted, checked)) = certification.accepted_binding()
            && (*accepted != identity || *checked != inventory)
        {
            return Err(coverage(CoverageError::Identity));
        }
        let claims = one_for_one(&inventory, claims)?;
        let mandatory = one_for_one_mandatory(&inventory, mandatory)?;
        if let Certification::Safe(safe) = &certification {
            let required = inventory.safety_keys();
            if safe.covered.iter().collect::<BTreeSet<_>>() != required {
                return Err(coverage(CoverageError::Identity));
            }
        }
        if let Certification::Violation(replay) = &certification
            && inventory.get(&replay.key).is_none()
        {
            return Err(coverage(CoverageError::Identity));
        }
        Ok(VerificationReport { identity, inventory, scope, raw, claims, mandatory, certification })
    }

    pub fn identity(&self) -> &RunIdentity {
        &self.identity
    }

    pub fn inventory(&self) -> &RequestInventory {
        &self.inventory
    }

    pub fn scope(&self) -> RunScope {
        self.scope
    }

    pub fn raw(&self) -> RawExecution {
        self.raw
    }

    /// In inventory order.
    pub fn claims(&self) -> &[ClaimResult] {
        &self.claims
    }

    pub fn mandatory(&self) -> &[MandatoryResult] {
        &self.mandatory
    }

    pub fn certification(&self) -> &Certification {
        &self.certification
    }

    /// This report's result for `key`, if it requested it.
    fn claim(&self, key: &RequestKey) -> Option<&ClaimResult> {
        self.claims.iter().find(|c| c.key == *key)
    }

    /// The status of this report's claim `key` in the certified tier: only an accepted
    /// certificate establishes or refutes, and an unsupported dependency makes the claim
    /// unsupported. `None` when the report has no such claim.
    pub fn certified_status(&self, key: &RequestKey) -> Option<ClaimStatus> {
        self.claim(key).map(|claim| self.certified_status_of(claim))
    }

    fn certified_status_of(&self, claim: &ClaimResult) -> ClaimStatus {
        let Some(request) = self.inventory.get(&claim.key) else {
            return ClaimStatus::Unchecked(OmissionReason::OutsideScope);
        };
        let status = self.certification.status(request);
        match claim.unsupported_dependency() {
            Some(dependency) if status != ClaimStatus::Refuted => {
                let detail = match &dependency.status {
                    DependencyStatus::Unsupported { reason } => reason.clone(),
                    _ => return status,
                };
                ClaimStatus::Unsupported(UnsupportedReason::Dependency {
                    setting: dependency.setting.clone(),
                    detail,
                })
            }
            _ => status,
        }
    }

    pub fn engine_outcome(&self) -> EngineOutcome {
        let tier = Tier {
            mandatory: self.mandatory.iter().map(|m| &m.engine.status).collect(),
            claims: self.claims.iter().map(|c| (self.engine_status_of(c), true)).collect(),
        };
        EngineOutcome(aggregate(&tier))
    }

    /// The Lean observation tier: the same aggregation over the Lean observations, with a
    /// missing observation unchecked.
    pub fn lean_outcome(&self) -> LeanOutcome {
        let absent = ClaimStatus::Unchecked(OmissionReason::NotRequested);
        let lean = |o: Option<&LeanObservation>| o.map_or(absent.clone(), |o| o.status.clone());
        let mandatory: Vec<ClaimStatus> =
            self.mandatory.iter().map(|m| lean(m.lean.as_ref())).collect();
        let tier = Tier {
            mandatory: mandatory.iter().collect(),
            claims: self
                .claims
                .iter()
                .map(|c| (lean(c.lean.as_ref()), c.unsupported_dependency().is_none()))
                .collect(),
        };
        LeanOutcome(aggregate(&tier))
    }

    pub fn outcome(&self) -> CertifiedOutcome {
        let mandatory = self.certification.mandatory_status();
        let tier = Tier {
            mandatory: self.mandatory.iter().map(|_| &mandatory).collect(),
            claims: self
                .claims
                .iter()
                .map(|c| (self.certified_status_of(c), c.unsupported_dependency().is_none()))
                .collect(),
        };
        CertifiedOutcome(aggregate(&tier))
    }

    /// The status of this report's claim `key` in the engine tier. A reported violation
    /// becomes refuted only here, when this report's accepted replay names the same request of
    /// the same run and inventory (F0023 §2, decision 5); the observation is always this
    /// report's own, never one passed in from another run. [`ClaimResult::engine`] keeps the
    /// observation as reported. `None` when the report has no such claim.
    pub fn engine_status(&self, key: &RequestKey) -> Option<ClaimStatus> {
        self.claim(key).map(|claim| self.engine_status_of(claim))
    }

    fn engine_status_of(&self, claim: &ClaimResult) -> ClaimStatus {
        match &self.certification {
            Certification::Violation(replay)
                if replay.key == claim.key && claim.engine.status.is_unvalidated_violation() =>
            {
                ClaimStatus::Refuted
            }
            _ => claim.engine.status.clone(),
        }
    }

    /// Engine results that contradict the accepted certificate: a run error (F0023 §4).
    pub fn contradictions(&self) -> Vec<Contradiction> {
        let claims = self.claims.iter().map(|claim| {
            (
                Subject::Claim(claim.key.clone()),
                &claim.engine.status,
                self.certified_status_of(claim),
            )
        });
        let certified_mandatory = self.certification.mandatory_status();
        let mandatory = self.mandatory.iter().map(|m| {
            (Subject::Mandatory(m.obligation), &m.engine.status, certified_mandatory.clone())
        });
        let replayed = match &self.certification {
            Certification::Violation(replay) => Some(Subject::Claim(replay.key.clone())),
            _ => None,
        };
        claims
            .chain(mandatory)
            .filter_map(|(subject, engine, certified)| {
                let contradicts = match &certified {
                    ClaimStatus::Established => {
                        engine.is_refuted() || engine.is_unvalidated_violation()
                    }
                    ClaimStatus::Refuted => engine.is_established(),
                    // The engine's violation is of something other than what was replayed.
                    _ => {
                        replayed.as_ref().is_some_and(|r| *r != subject)
                            && (engine.is_refuted() || engine.is_unvalidated_violation())
                    }
                };
                contradicts.then(|| Contradiction { subject, engine: engine.clone(), certified })
            })
            .collect()
    }

    /// Whether the engine's raw exit is an answer that the certification can stand beside: a
    /// pass or budget stop beside a safety certificate, the replayed predicate's own exit
    /// beside a certified violation, and any engine answer beside a refusal.
    fn raw_exit_consistent(&self) -> bool {
        const ANSWERS: [i32; 6] = [0, 10, 11, 12, 13, spock_engine::report::BUDGET_STOP];
        let Some(exit) = self.raw.exit else {
            // No search ran: only a certification that decides nothing is consistent with it.
            return matches!(
                self.certification,
                Certification::NotRequested | Certification::Unsupported(_)
            );
        };
        match &self.certification {
            _ if !ANSWERS.contains(&exit) => false,
            Certification::Safe(_) => exit == 0 || exit == spock_engine::report::BUDGET_STOP,
            Certification::Violation(replay) => match replay.key.kind {
                ClaimKind::Invariant => exit == 12,
                ClaimKind::StepProperty => exit == 13,
                _ => false,
            },
            Certification::NotRequested
            | Certification::Unsupported(_)
            | Certification::Inconclusive(_) => true,
        }
    }

    /// The certified claims among the named requests, for "n of m named claims certified".
    pub fn certified_count(&self) -> usize {
        self.claims.iter().filter(|c| self.certified_status_of(c).is_established()).count()
    }
}

fn one_for_one(
    inventory: &RequestInventory,
    claims: Vec<ClaimResult>,
) -> Result<Vec<ClaimResult>, EvidenceError> {
    let coverage = |e| EvidenceError::Coverage(e);
    let mut slots: Vec<Option<ClaimResult>> = inventory.requests.iter().map(|_| None).collect();
    for claim in claims {
        let Some(index) = usize::try_from(claim.key.occurrence)
            .ok()
            .filter(|i| inventory.requests.get(*i).is_some_and(|r| r.key == claim.key))
        else {
            return Err(coverage(CoverageError::Unexpected(Box::new(claim.key))));
        };
        let Some(slot) = slots.get_mut(index) else {
            return Err(coverage(CoverageError::Unexpected(Box::new(claim.key))));
        };
        if slot.is_some() {
            return Err(coverage(CoverageError::Duplicate(Box::new(claim.key))));
        }
        *slot = Some(claim);
    }
    slots
        .into_iter()
        .zip(&inventory.requests)
        .map(|(slot, request)| {
            slot.ok_or_else(|| coverage(CoverageError::Missing(Box::new(request.key.clone()))))
        })
        .collect()
}

fn one_for_one_mandatory(
    inventory: &RequestInventory,
    results: Vec<MandatoryResult>,
) -> Result<Vec<MandatoryResult>, EvidenceError> {
    let coverage = |e| EvidenceError::Coverage(e);
    let mut seen = BTreeMap::new();
    for result in results {
        if !inventory.mandatory.contains(&result.obligation) {
            return Err(coverage(CoverageError::UnexpectedMandatory(result.obligation)));
        }
        if seen.contains_key(&result.obligation) {
            return Err(coverage(CoverageError::DuplicateMandatory(result.obligation)));
        }
        seen.insert(result.obligation, result);
    }
    if let Some(missing) = inventory.mandatory.iter().find(|m| !seen.contains_key(*m)) {
        return Err(coverage(CoverageError::MissingMandatory(*missing)));
    }
    Ok(seen.into_values().collect())
}

// ---------------------------------------------------------------------------------------------
// Strict policy
// ---------------------------------------------------------------------------------------------

/// What a certification-required invocation concludes (roadmap §5.7).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrictVerdict {
    /// Complete, validated, certified success.
    Certified,
    /// A validated violation: the certification succeeded and the model fails.
    CertifiedViolation,
    /// Unsupported, partial, subset or inconclusive, or a certified run whose engine run was
    /// not complete.
    Incomplete(CertifiedOutcome, RunScope),
    /// Missing, malformed, rejected or contradictory evidence, or a tool failure.
    Evidence(StrictFailure),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrictFailure {
    Error(EvidenceError),
    NotCertified,
    CachedExecution,
    /// The engine's own exit contradicts the certificate or is not an answer (spock exits 10
    /// to 13 for a violation, 20 for a budget stop and 150 for an error).
    Execution {
        exit: Option<i32>,
    },
    Scope {
        expected: CertifiedScope,
        found: CertifiedScope,
    },
    Contradictions(Vec<Contradiction>),
}

impl StrictVerdict {
    pub fn exit_code(&self) -> i32 {
        match self {
            StrictVerdict::Certified => EXIT_CERTIFIED,
            StrictVerdict::CertifiedViolation => EXIT_VIOLATION,
            StrictVerdict::Incomplete(..) => EXIT_INCOMPLETE,
            StrictVerdict::Evidence(_) => EXIT_EVIDENCE,
        }
    }
}

/// Judge a run that requires certification of `scope`. Any failure to build or accept the
/// evidence arrives as `Err` and is never success.
pub fn strict(
    report: Result<&VerificationReport, EvidenceError>,
    scope: CertifiedScope,
) -> StrictVerdict {
    let failure = |f| StrictVerdict::Evidence(f);
    let report = match report {
        Ok(report) => report,
        Err(error) => return failure(StrictFailure::Error(error)),
    };
    if report.raw.cached {
        return failure(StrictFailure::CachedExecution);
    }
    let contradictions = report.contradictions();
    if !contradictions.is_empty() {
        return failure(StrictFailure::Contradictions(contradictions));
    }
    if !report.raw_exit_consistent() {
        return failure(StrictFailure::Execution { exit: report.raw.exit });
    }
    match report.certification.scope() {
        Some(found) if found != scope => {
            return failure(StrictFailure::Scope { expected: scope, found });
        }
        Some(_) => {}
        None if report.certification == Certification::NotRequested => {
            return failure(StrictFailure::NotCertified);
        }
        None => {}
    }
    let outcome = report.outcome();
    // A complete certificate over an incomplete engine run (a budget stop, unchecked claims)
    // is not the requested complete success.
    let engine_complete = report.engine_outcome().0 == Aggregate::Complete;
    match (outcome.0, report.scope) {
        (Aggregate::Failure, _) => StrictVerdict::CertifiedViolation,
        (Aggregate::Complete, RunScope::Model) if engine_complete && report.raw.exit == Some(0) => {
            StrictVerdict::Certified
        }
        (_, scope) => StrictVerdict::Incomplete(outcome, scope),
    }
}

#[cfg(test)]
mod tests;
