# Human review of the headline claims

Lean checks that each proof proves its statement. This file records that a person read the
statements behind each headline claim and found that they say what the claim says. The
claims, the declarations each rests on, glosses and questions are in the reading packet,
[`docs/review/headline-claims.md`](docs/review/headline-claims.md).

## How to sign off

1. Read the claim's section of the packet at the commit you sign.
2. Fill its row below: the commit (7 to 40 hex digits), your name, the date, a verdict, and
   notes. Answer the packet's questions in the notes or in an issue linked from them.
3. Commit the row. `python3 tools/review/review.py check` (CI job `review`) then fails as soon
   as any declaration under a signed claim changes, so a sign-off cannot silently outlive the
   text it covers. Re-read the changed declaration and sign again at the new commit.

Verdicts:

- **holds**: the statements say what the claim says, under the trust base the packet states.
- **holds, narrower**: they say less than the claim; the notes say what, and the claim's text
  is to be narrowed to match.
- **does not hold**: they do not say what the claim says; the notes link the issue.

A sign-off covers statements, not proofs, and not `TypedTLA.eval` or the parts of
the typed translator the packet leaves out. Items pinned to a commit outside vrai's `main` (see
C8 to C10 in conformance-testbed) are reviewed as pinned; re-pin and re-read when they move.

## Sign-offs

| Claim | Commit | Reviewer | Date | Verdict | Notes |
|---|---|---|---|---|---|
| C1 Safety verdicts | | | | | |
| C2 Liveness under WF(next) | | | | | |
| C3 Refinement under fairness | | | | | |
| C4 Meaning of a `.spock` file | | | | | |
| C5 Lowering agrees with the typed translator | | | | | |
| C6 Effect verdicts transfer | | | | | |
| C7 No false rejection when the Lean validator answers | | | | | |
| C8 redb store spec | | | | | |
| C9 raft-rs committed-log spec | | | | | |
| C10 Paxos consensus spec | | | | | |
