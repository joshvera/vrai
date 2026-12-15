# Human review of the headline claims

Lean checks that each proof proves its statement. This file records that a person read the
statements behind each headline claim and found that they say what the claim says. The
claims, the declarations each rests on, glosses and questions are in the reading packet,
[`docs/review/headline-claims.md`](docs/review/headline-claims.md).

## Agent reviews

See the [agent review rules](docs/review/agents.md). Only a human reviewer can sign a claim here.

## How to sign off

1. Check out the vrai commit you reviewed. Read the claim's section of the packet and
   explain its assumptions and one behavior it excludes in the notes or a linked issue.
2. Run `python3 tools/review/review.py hash C1`, replacing `C1` with the claim ID. Paste
   the output into the last column (`Hash`). The SHA-256 covers the manifest title and
   ordered item list, the packet heading and wording before the first excerpt (including
   the gloss), and each item's repository, revision, file and declaration.
3. Enter the vrai commit (7 to 40 hex digits), your name, the date (`YYYY-MM-DD`) and a
   verdict. Answer the packet's questions in the notes or link your answers there. Notes
   are required for `holds, narrower` and `does not hold`. Leave an unsigned row blank.
4. Run `just review-check ~/github/conformance-testbed`
   with a checkout containing the pinned commits, then commit the row. Gate runs this
   check too. If the claim, its sources or a reviewed declaration changes, read the
   changes and sign again at the new commit.

Verdicts:

- **holds**: the statements say what the claim says, under the trust base the packet states.
- **holds, narrower**: they say less than the claim; the notes say what, and the claim's text
  is to be narrowed to match.
- **does not hold**: they do not say what the claim says; the notes link the issue.

A sign-off covers statements, not proofs, and not `TypedTLA.eval` or the parts of
the typed translator the packet leaves out. Items pinned to a commit outside vrai's `main` (see
C8 to C10 in conformance-testbed) are reviewed as pinned; re-pin and re-read when they move.

## Sign-offs

| Claim | Commit | Reviewer | Date | Verdict | Notes | Hash |
|---|---|---|---|---|---|---|
| C1 Safety verdicts | b6941261 | Josh Vera | 2026-12-12 | holds | I accept the safety claim for selected models under the stated trust assumptions. Constrained safety requires an admitted initial state. The two-process lost-update example demonstrates how both processes can write the same value and violate the expected final count. A refutation establishes that safety fails without necessarily identifying the specific failed invariant in its theorem statement. General translation completeness, semantic preservation and trustworthy arbitrary binary verdicts remain outstanding objectives. | 256711610a09e3e6fc1e4af4ba996bc2967b508c7996573343f5b60caee3799e |
| C2 Liveness under WF(next) | | | | | |
| C3 Refinement under fairness | | | | | |
| C4 Meaning of a `.spock` file | be7b246c19932c980e1f0872c10bbbf849a3fffb | Josh Vera | 2026-12-12 | holds | I accept the typed translator as the current formal definition of Spock semantics. Acceptance requires successful checking, translation and applicable handle discipline. An accepted model cannot contain an integer-valued invariant. Unsupported temporal properties and fairness must remain visible. Translation completeness and semantic preservation remain open under #248 and #249. Agreement with the Rust binary is empirical. | 8aac334e6a1077abf74465f967f6e94fb89e4277463e2446889ec6bf8aa3d863 |
| C5 Lowering agrees with the typed translator | | | | | |
| C6 Effect verdicts transfer | | | | | |
| C7 No false rejection when the Lean validator answers | | | | | |
| C8 redb model crash safety under reordering without early eviction or on a strict disk | | | | | |
| C9 raft-rs committed-log spec | | | | | |
| C10 Paxos consensus spec | | | | | |
