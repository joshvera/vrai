# Experimental S60 generation for #200

All six clean cases reproduced their ordered inputs. This preflight stops
at generation. The [capture](walks.jsonl) freezes the declaration order,
mask in that order, complete named weights, requested length, actual stop,
one-based zero-weight picks and ordered inputs. Input hashes use the
[dispatch](../walk-dispatch/README.md) compact sorted ASCII JSON convention.

| Target | Seed | Mask | Weights in declaration order | Taken / requested | Stop |
|---|---:|---|---|---:|---|
| paxos | 100000000 | 0001 | 0 0 0 5 | 22 / 259 | no_moves |
| paxos | 200000000 | 0101 | 0 11 0 10 | 17 / 70 | no_moves |
| two_phase | 100000000 | 0001001 | 0 0 0 16 0 0 14 | 9 / 38 | no_moves |
| two_phase | 200000000 | 0101001 | 0 2 0 2 0 0 9 | 7 / 266 | no_moves |
| kvs | 100000000 | 000100 | 0 0 0 1 0 0 | 299 / 299 | limit |
| kvs | 200000000 | 010100 | 0 2 0 2 0 0 | 97 / 97 | limit |

## Pins and method

The original local origin/main was caff28afb029ed9370a2e0c3029b7d782eb1180b. Its
walk-dispatch directory matches PR #236 at caee4746325ec02c1baae1fee7a58490ba52fcee.
The runner pins that capture by SHA-256 and uses its model headers and
source pins. The original release from Vrai 2820aa0996ee7efcf5306a0b59ce1c318b0d0927
matched both release.json and the reviewed binary SHA-256
1ffaa37dc257495182cc7e61d33aae8a6609c7c0fd82bf468d8497b1a8195cce
before and after capture.

Only Git blobs from testbed 3c672a881c9f5ded920aeb90b56f5dba8e2634f0
enter temporary scratch. The runner verifies each spec including imports.
For these exact roots the State actions taking self except next are the
steps. Complete guard search independently witnessed all 17 names, with
both unreachable lists empty. Discovery rejects empty lists, duplicates,
missing or extra names. Neither witness order nor call order sets draw order.

Rust 1.97.1 compiles lines 540 through 584 of crates/harness/src/eval.rs
unchanged with a small argument reader. Python independently checks each
SplitMix64 draw sequence against the Rust result. The sampler redraws a
whole mask until nonempty, draws only included weights, then draws length.
This follows code order where eval/RULE.md item 4 could suggest interleaving.

Every walk must report scheme given and the exact vector including zeros.
An omitted weight defaults to one. A zero-weight pick is possible when
all actions with moves weigh zero, as [search.rs](../../spock/crates/spock_engine/src/search.rs)
selects uniformly then. The walk report does not expose offered sets.
The capture records such picks without claiming independent verification
of enabledness. No ambiguous indices occurred.

## Reproduction

Use this directory's justfile with the original dispatch scratch containing
release.json and target/release/spock. Both capture and verify take scratch,
the required experimental flag and optionally a read-only testbed repo.
The initial attempt passed --no-config to walk and failed with CLI exit 2
and empty stdout. Only check accepts that option. An abbreviated experimental
flag also exited 2 as intended.

| Command | Result |
|---|---|
| `PYTHONOPTIMIZE=1 just test` | 8 passed, 0 skipped |
| `SPOCK_VM=invalid SPOCK_WALK_ARGS=--bogus PYTHONOPTIMIZE=1 just capture /private/tmp/walk.hCaaJD --experimental` | 3 guard searches, 6 draws, 12 walks, 0 skipped |
| `PYTHONOPTIMIZE=1 just verify /private/tmp/walk.hCaaJD --experimental` | Same counts with invalid overrides, byte-identical 10 rows, 17,986 bytes |

Capture SHA-256 is e67efb626340c0941fb328ddbbec21de3f62fbcd0c780bcb46e59584885f96c7.

## Review controls

The experimental control recipe runs one named case. A revision selects
a separate detached checkout in temporary storage. Omit it to exercise
the current runner. These runs used Python 3.14.7 with PYTHONOPTIMIZE=1,
just 1.50.0, Git 2.54.0 (Apple Git-157), rustc 1.97.1 (8bab26f4f),
and the digest-checked Spock 0.15.0 (unknown) above.

| Recipe | Control exit | Inner result |
|---|---:|---|
| `just control /private/tmp/walk.hCaaJD --experimental inventory caff28afb029ed9370a2e0c3029b7d782eb1180b` | 1 | Legacy check exited 2, 0 stdout bytes, 0 of 4 names |
| `just control /private/tmp/walk.hCaaJD --experimental inventory` | 0 | Capture exited 0, 4 of 4 names in order |
| `just control /private/tmp/walk.hCaaJD --experimental replacement 3b1c2b553639601d6a0845545310564b5f83f9ba` | 1 | Capture exited 0 with replacement digest, 17,986 bytes |
| `just control /private/tmp/walk.hCaaJD --experimental replacement` | 0 | Capture exited 0, identical to frozen output |
| `just control /private/tmp/walk.hCaaJD --experimental digest 3b1c2b553639601d6a0845545310564b5f83f9ba` | 1 | Capture exited 1, compiler sentinel reached (42), 0 stdout bytes |
| `just control /private/tmp/walk.hCaaJD --experimental digest` | 0 | Capture exited 1, sampler digest mismatch before compiler, 0 stdout bytes |
| `just control /private/tmp/walk.hCaaJD --experimental omit-zero 3b1c2b553639601d6a0845545310564b5f83f9ba` | 1 | Capture exited 1, generic policy or weights mismatch, 0 stdout bytes |
| `just control /private/tmp/walk.hCaaJD --experimental omit-zero` | 0 | Capture exited 1, missing State::phase1a=0, 0 stdout bytes |

The base lacks an S60 recipe. The inventory control checks the pinned
xtask launcher argument list and invokes that exact Spock request on
three_ballots with the pinned Paxos root and both imports. It exercises
the subprocess boundary without building xtask. The release reported
`invalid value 'actions' for '--cover <WHAT>'`. The same ordered equality
check saw an empty list there and State::phase1a, State::phase1b,
State::phase2a, State::phase2b in the fixed capture.

The replacement case appends a comment beyond line 584 in a disposable
testbed clone and confirms ordinary Git reads see the replacement
(804834416b39a84128249870a25e5b6ab7624feb9f929ec7898ed6f0507055f4).
Capture disables replacement refs on all blob reads and requires full
eval.rs SHA-256 01c3b5061e3d77c4758172f8137c574436825940a298508564b198eab6d8bbf2
before compiling. The digest case separately alters Git output and marks
any compiler invocation.

The omission control removes one explicit zero from the first walk's
argument list in a temporary runner copy. The verified binary receives
the shortened vector. Both versions rejected it. The failing assertion
on 3b1c2b5 concerns the missing diagnostic detail. Each successful full
capture ran three searches and twelve walks for ten JSONL rows. All four
fixed controls passed, none skipped. The optimized test and verify recipes
above both exited 0 again, with eight tests and unchanged capture bytes.

## Shortcuts

No requested case deferred. No mutant execution, driver replay, policy
comparison, release build or Lean build. GitHub DNS failed, so remote
freshness and current issue and review comments remain unverified.
