//! Tells the tests and the binary which raft-rs this build compiled: the testbed's vendor as
//! exported, or with patches/0001-ignore-hup-from-a-non-member.patch applied (`just fix`).

const RAFT: &str = "testbed/vendor/raft-rs/src/raft.rs";
/// A line only the patch adds.
const FIXED: &str = "is no member of the configuration";

fn main() {
    println!("cargo::rerun-if-changed={RAFT}");
    println!("cargo::rustc-check-cfg=cfg(raftrs_fixed)");
    match std::fs::read_to_string(RAFT) {
        Ok(source) if source.contains(FIXED) => println!("cargo::rustc-cfg=raftrs_fixed"),
        Ok(_) => {}
        Err(e) => println!("cargo::error={RAFT}: {e}; run `just testbed` first"),
    }
}
