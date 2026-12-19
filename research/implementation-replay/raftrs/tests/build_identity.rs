//! #562 R2 review: a build names the raft-rs it compiled only for a source this adapter
//! supports, byte for byte, and `just build` keeps the executable cargo produced.

use std::process::Command;

use raftrs_replay::variant::{self, Variant};

const RAFT: &str = "testbed/vendor/raft-rs/src/raft.rs";
const PATCH: &str = "patches/0001-ignore-hup-from-a-non-member.patch";

/// The exported source with the repair taken out, whichever state the export is in, worked
/// out in a folder of `test`'s own.
fn unpatched(test: &str) -> String {
    let source = std::fs::read_to_string(RAFT).unwrap();
    if variant::of(&source) != Some(Variant::Fixed) {
        return source;
    }
    let dir = scratch(&format!("unpatched-{test}"));
    std::fs::create_dir_all(dir.join("vendor/raft-rs/src")).unwrap();
    std::fs::write(dir.join("vendor/raft-rs/src/raft.rs"), &source).unwrap();
    let patch = std::fs::File::open(PATCH).unwrap();
    let status = Command::new("patch")
        .args(["-p1", "--reverse", "--batch", "--quiet", "-d"])
        .arg(&dir)
        .stdin(patch)
        .status()
        .unwrap();
    assert!(status.success());
    std::fs::read_to_string(dir.join("vendor/raft-rs/src/raft.rs")).unwrap()
}

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("raftrs-identity-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn the_export_as_pinned_is_the_unpatched_variant() {
    assert_eq!(variant::of(&unpatched("pinned")), Some(Variant::Unpatched));
}

#[test]
fn the_repair_named_only_in_a_comment_is_no_supported_source() {
    let source = unpatched("comment")
        + "\n// ignoring MsgHup because it is no member of the configuration\n";
    assert_eq!(variant::of(&source), None);
}

#[test]
fn any_other_change_to_the_source_is_no_supported_source() {
    let source = unpatched("other").replacen("fn hup(", "fn hup (", 1);
    assert_eq!(variant::of(&source), None);
}

/// `just build` copies the executable cargo reports, not whatever sits in `target/debug`.
#[test]
fn the_build_recipe_keeps_the_executable_cargo_produced() {
    let dir = scratch("build");
    let write_exe = |path: &std::path::Path, text: &str| {
        std::fs::write(path, text).unwrap();
        let chmod = Command::new("chmod").arg("+x").arg(path).status().unwrap();
        assert!(chmod.success());
    };
    std::fs::create_dir_all(dir.join("target/debug")).unwrap();
    write_exe(&dir.join("target/debug/raftrs-replay"), "#!/bin/sh\necho '{\"stale\":true}'\n");
    let fresh = dir.join("fresh-raftrs-replay");
    write_exe(&fresh, "#!/bin/sh\necho '{\"fresh\":true}'\n");
    let artifact = serde_json::json!({
        "reason": "compiler-artifact",
        "target": { "name": "raftrs-replay", "kind": ["bin"] },
        "executable": fresh,
    });
    let cargo = dir.join("cargo");
    write_exe(&cargo, &format!("#!/bin/sh\necho '{artifact}'\n"));
    let name = format!("identity-test-{}", std::process::id());
    let output = Command::new("just")
        .args(["build", &name, "--release"])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("RAFTRS_CARGO", &cargo)
        .env("CARGO_TARGET_DIR", dir.join("target"))
        .output()
        .expect("`just` runs the recipe");
    let bin = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("bin");
    let copied = std::fs::read_to_string(bin.join(&name)).unwrap_or_default();
    for suffix in ["", ".build.json", ".sha256"] {
        let _ = std::fs::remove_file(bin.join(format!("{name}{suffix}")));
    }
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    assert!(copied.contains("fresh"), "copied {copied:?}");
}
