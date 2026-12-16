# F0025. Blinded mutation drills

Status proposed. This is a protocol for a review exercise. It changes no checks or sign-offs.

Can a plausible defect survive the checks and review that support a particular decision?
For example, if an inherited temporal request is silently dropped, a green aggregate can
survive. The [property inventory](../../ci/props_inventory.txt) should name the lost
request even after someone refreshes the expected outputs. A different failure, a
never-enabled antecedent, can survive an unchanged inventory ([F0017](../F0017-proof-certificates.md),
[#163](https://github.com/vrai-lang/vrai/issues/163)). Exercise both detection and its limits.

## Before disclosure

1. Once a month and before a broad audit, Josh appoints a seeder outside the review
   team and a separate adjudicator. Rotate the seeder. Select one headline claim from
   [the manifest](../review/items.toml) in rotation and draw one ordinary case at random
   from its model population. Record the eligible population, exclusions, revision,
   random draw, expected checks, review budget and cut-off before starting.
2. The seeder creates disposable copies of a clean, passing revision. In each of two
   copies introduce one realistic, compiling defect across a claim boundary. Keep a
   third copy clean. Privately demonstrate the changed behavior with a minimal witness
   against both revisions. Seal the patch, witness, expected consequence and random
   assignment with the adjudicator before anyone reviews. Keep this key outside all
   reviewer accounts, retrieval indexes and build contexts.
3. Give each reviewer the ordinary claim, assumptions, check commands and an anonymous
   source snapshot. Shuffle the copies and assign different reviewers so nobody sees
   two versions of a case. Disclose participation in an exercise, withhold the count,
   location and nature of the seeds and the control assignment. Remove Git history,
   remotes, timestamps that identify edits, caches, patch files and seeder logs.
   Use isolated runners without network, credentials, production data or access to
   the original checkout. Supply the same pinned tools and dependencies. If a check
   needs a baseline, provide its ordinary baseline artifact to the runner only.
4. For AI reviewers start separate sessions with identical neutral instructions.
   Disable memory, shared transcripts, retrieval and tools that could reach the key,
   sibling runs or upstream. Never reuse a seeding session or pass on its summary.
   Record model and tool versions. Correlated reviewers count as one opportunity to
   detect each seed. Freeze all findings and ordinary check output before unblinding.

## Decide and record

The adjudicator replays each candidate detection on clean and seeded copies. A catch
requires a pre-disclosure check failure attributable to the defect, or a review finding
that identifies the affected claim and gives a reproducible falsifying case or precise
mechanism confirmed by replay. Count a seed once, recording check, reviewer or both.
A vague suspicion, unrelated failure, timeout or discovery after disclosure earns no
catch. Report false alarms on clean controls and independent real defects separately.
Treat a leak, indistinguishable mutation or broken control as invalid, record why and
replace it next round. Record a valid seed missed by the deadline as a miss.

After disclosure append a dated entry to the recurring drill issue. Include the base
revision, selection and exclusions, time and compute used, and for each case the claim,
falsifying example, detecting mechanism, residual risk, status and follow-up issue.
Show caught and valid seed counts and their ratio by claim and mechanism over time.
Report invalid runs and control alarms alongside them. Leave the rate undefined when
no seed was valid. Compare like populations and budgets. The rate describes the chosen
defects, without estimating the prevalence of real bugs or authorizing a claim.

Budget two seeder hours, three half-hour reviews, half an hour for replay and at most
one hosted runner-hour per round. Use focused checks within that budget. Record any
excluded checks and cap overruns. A miss gets a separate regression task on clean
source. Recheck the mechanism later with a fresh, undisclosed example.

## Disposal

The seeder destroys every temporary checkout, private ref, runner volume, cache,
session and unredacted log after adjudication, including aborted rounds. The adjudicator
records disposal and retains only the sanitized record and minimal replay evidence.
Never push a seeded change, share its build cache or use a drill as release evidence.
