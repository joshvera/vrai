//! Tells the tests and the binary which raft-rs this build compiled: the testbed's vendor as
//! exported, or with patches/0001-ignore-hup-from-a-non-member.patch applied (`just fix`).

#[path = "src/variant.rs"]
mod variant;

const RAFT: &str = "testbed/vendor/raft-rs/src/raft.rs";

fn main() {
    println!("cargo::rerun-if-changed={RAFT}");
    println!("cargo::rustc-check-cfg=cfg(raftrs_fixed)");
    let source = match std::fs::read_to_string(RAFT) {
        Ok(source) => source,
        Err(e) => return println!("cargo::error={RAFT}: {e}; run `just testbed` first"),
    };
    match variant::of(&source) {
        Some(variant::Variant::Fixed) => println!("cargo::rustc-cfg=raftrs_fixed"),
        Some(variant::Variant::Unpatched) => {}
        None => return println!("cargo::error={RAFT} is neither the pinned export nor the repair"),
    }
    // The digest of the source compiled, which the build reports as its own (`raftrs_replay::build`).
    println!("cargo::rustc-env=RAFTRS_SOURCE_DIGEST={}", variant::digest(&source));
}
