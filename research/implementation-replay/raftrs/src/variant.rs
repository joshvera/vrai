//! Which raft-rs source a build compiles: shared by `build.rs` and the library. A source is
//! known by its SHA-256 alone, so a comment or any other edit makes it unsupported.

use sha2::{Digest, Sha256};

/// The raft-rs `src/raft.rs` sources this adapter supports.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Variant {
    /// The testbed's vendor at the pinned revision, as exported.
    Unpatched,
    /// The export with `patches/0001-ignore-hup-from-a-non-member.patch` applied.
    Fixed,
}

/// SHA-256 of the exported `vendor/raft-rs/src/raft.rs` at the pinned testbed revision.
pub const UNPATCHED: &str = "57be97661f1fd1cfea17d6e01e5d8db0fd29a2f3d02060b19e54ec27e5a042fb";
/// SHA-256 of the same file with the repair applied.
pub const FIXED: &str = "1f9b05b99bcf176603a476d5f64cbd2d03352fc8585a9b224a135d250c65e504";

/// Every source digest this adapter supports.
pub const SOURCES: [&str; 2] = [UNPATCHED, FIXED];

/// SHA-256 of `source`, in lower-case hex.
pub fn digest(source: &str) -> String {
    Sha256::digest(source.as_bytes()).iter().map(|b| format!("{b:02x}")).collect()
}

/// The variant `source` is, or `None` for a source this adapter does not support.
pub fn of(source: &str) -> Option<Variant> {
    match digest(source).as_str() {
        UNPATCHED => Some(Variant::Unpatched),
        FIXED => Some(Variant::Fixed),
        _ => None,
    }
}
