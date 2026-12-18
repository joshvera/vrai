# Proposed keep scoring amendment for a fresh panel

Draft only. Josh and the independent evaluator must adopt the text before
sealing a new panel. It changes no existing registration, result or score.

For each independently qualified fault, record all three outcomes separately,
including misses and unresolved checks. Count at most one detection. Assign
the first independently reproduced semantic rejection in this order.

1. **Conformance.** The reference rejects a well-typed observation. Replay
   must reproduce the rejected step and discrepancy on the same prefix.
2. **Unmodelled.** The adapter reports an observation outside the vocabulary
   or a missing or ambiguous projection join through the driver. Require
   identical step, field, raw value and reason in a fresh process with
   the same inputs. This counts toward the 7/8 threshold.
3. **Hand table.** A named discrepancy against the precommitted raw answers
   must reproduce on the same input sequence in a fresh process. I propose
   that hand-table-only detections **count toward 7/8** because the table
   independently specifies observable engine behavior. Report the total
   excluding these detections as well, so the contract's contribution is
   visible.

Keep the oracle prefix separate from the raw engine session. At the first
rejection, stop the oracle. Deliver remaining slots in ascending numeric
order, then finish and inspect, omitting already executed commands. Record
the requested prefix and the drain separately. Check raw observations
against the actual combined order. A drain cannot extend the oracle prefix
or earn additional oracle detections.

Bare exceptions, malformed replies, incomplete evidence, harness failures,
crashes and timeouts earn zero. Keep valid survivors in the denominator.
The eight-case minimum, all-critical rule, independent replay, incremental
comparator requirement and all other registered bounds still apply.
