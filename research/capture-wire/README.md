# Experimental F0024 capture and the saw field

On replay M1 `2526236`, only omission sealed. Under
[#234](https://github.com/vrai-lang/vrai/issues/234), an empty array also
means zero hook observations. This matrix extends #240.

## Reproduce

From this directory, run the Just recipes `build`, `experimental` and
`test` in order, passing the same fresh absolute target directory to each.
Use a clean checkout. The Rust 1.97 build records HEAD, the compiler version
and the checker SHA-256 in checker.txt. Keep that record trusted.
The matrix hashes a private copy before executing it for drive and
finalization. The test recipe substitutes a forwarding wrapper under
optimized Python and checks that it never runs.

Use the cache fixture with seed 3, model hook, 12 steps, max states 4567
and required fields durable and pending. Vary only took replies.
Ordinary drive exits 14 at flush on step 12 for every row. The nonempty
array reports a mismatch during flush, the others after flush.

| saw on took | Experimental capture | Finalize | Sealed |
| --- | --- | --- | --- |
| omitted | 14 | 0 | yes |
| [] | 14 | 0 | yes |
| [post-state] | 150 | 150 | no |
| null | 150 | 150 | no |
| {} | 150 | 150 | no |

Both accepted forms must reproduce the same inputs and trace and seal
a line 13 divergence with batch exit 14. Rejected forms must stop on
the first apply with a saw diagnostic, no digest and no pending file.

## Wire contract and producers

At replay M1 `2526236`, ordinary drive treats non-arrays as zero
observations (`spock/crates/spock/src/trace/drive.rs:341`).
Experimental capture rejects them.

- The cache and Tally fixture omits the field on ordinary took replies.
  Cache saw mode supplies one state (`spock/crates/spock/tests/fixtures/replay.py:34-43,64-69`).
  The Rust cache test omits it (`spock/crates/spock/tests/trace_drive.rs:50`).
  Swift TallyDrive in vrai-demo `9401453` omits it by construction
  (`Drive/Sources/TallyDrive/Adapter.swift:46-50,113-114`, `Protocol.swift:89`).
- Python, TypeScript and Ruby always send an array on took, empty without
  observations and populated otherwise. See under `spock/plugins/`
  `pypi/spock-trace/src/spock_trace/drive.py:246-258`,
  `npm/spock-trace/src/drive.ts:275-279` and
  `rubygems/spock-trace/lib/spock/trace/drive.rb:175-178`.
  The #208 adapter does likewise at `ebcdf73`,
  `research/replay-collisions/collisions.py:18-19`.
  No inspected producer emits null or an object for saw.

## Shortcuts

None added. Producer inventory is source inspection. This matrix exercises
the cache fixture only.
