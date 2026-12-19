//! Tells the tests and the binary which raft-rs this build compiled: the testbed's vendor as
//! exported, or with patches/0001-ignore-hup-from-a-non-member.patch applied (`just fix`).

#[path = "src/variant.rs"]
mod variant;

const RAFT: &str = "testbed/vendor/raft-rs/src/raft.rs";

fn main() {
    println!("cargo::rerun-if-changed={RAFT}");
    println!("cargo::rustc-check-cfg=cfg(raftrs_fixed)");
    match std::fs::read_to_string(RAFT).map(|source| variant::of(&source)) {
        Ok(Some(variant::Variant::Fixed)) => println!("cargo::rustc-cfg=raftrs_fixed"),
        Ok(Some(variant::Variant::Unpatched)) => {}
        Ok(None) => println!("cargo::error={RAFT} is neither the pinned export nor the repair"),
        Err(e) => println!("cargo::error={RAFT}: {e}; run `just testbed` first"),
    }
}
