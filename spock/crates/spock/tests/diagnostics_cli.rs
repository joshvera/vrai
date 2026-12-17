use std::process::Command;

#[test]
fn diagnostics_require_the_experimental_feature() {
    let enabled = cfg!(feature = "experimental-diagnostics");
    let dir = tempfile::tempdir().unwrap();
    for command in [vec![], vec!["check"], vec!["prove"]] {
        let run = |args: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_spock"))
                .current_dir(dir.path())
                .args(&command)
                .args(args)
                .output()
                .unwrap()
        };
        let help = run(&["--help"]);
        assert!(help.status.success());
        let help = String::from_utf8(help.stdout).unwrap();
        for flag in ["--diagnostics", "--diagnostics-json"] {
            let mut words = help.split_whitespace();
            assert_eq!(words.any(|word| word == flag), enabled, "{command:?} {flag}");
            if enabled {
                // Clap can wrap the description. Stop before the next option.
                let mut description = words.take_while(|word| !word.starts_with('-'));
                assert!(
                    description.any(|word| word
                        .trim_end_matches('.')
                        .eq_ignore_ascii_case("experimental")),
                    "{command:?} {flag} must be marked experimental in --help"
                );
            } else {
                let rejected = run(&[flag, "out.jsonl"]);
                assert_eq!(rejected.status.code(), Some(2));
                assert!(String::from_utf8_lossy(&rejected.stderr).contains("unexpected argument"));
                assert!(!dir.path().join("out.jsonl").exists());
            }
        }
    }
}
