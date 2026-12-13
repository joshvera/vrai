# Before search, OCaml 5.4.0

Use tag 5.4.0 (907eec0b75c5bcf0fe6da5f4b9f11c5c22995a16).
Follow runtime/{weak,major_gc,minor_gc}.c and runtime/caml/weak.h.
Compare with stdlib/{ephemeron,obj,weak}.mli and the ML wrappers.

* Finite slices of one cycle. Rooted ephemerons, up to two keys each,
  ordinary boxed identities, fixed external roots. Exercise aliases, a chain
  and a cycle. Exclude finalizers, special tags, failure, invalid indices,
  weak tables, concurrent clients and weak memory.
* With no other actor, take one mark visit, ordinary propagation or whole
  primitive per step. Iterate marking to quiescence. In overlap tests use
  one collector and one client on different domains, sequential consistency.
  Split each competing shared field load and store, including tests before
  stores. Keep local work with its access. Phase boundaries and the minor
  promotion barrier are cuts. Key loads wait on minor locks. Do not make
  the whole cleanup or whole API call atomic across domains.
* Check empty creation, set/unset, get/check agreement with occupied slots,
  key/data blit and physical-identity query. Compare marking to independent
  least closure under roots, ordinary edges and all full keys. Check live
  key/data retention and removal of dead keys and associated data, including
  separately rooted data. Empty keys do not veto retention.
* During major sweep, test the as-if simultaneous cleanup rule in weak.c
  94-122. Can a client observe removed data, lose a fresh write or obtain
  an unmarked block? Check minor key exclusion and test whether data access
  also respects cleanup after the barrier. Separate these timing hypotheses
  from documented promises. Check completed observations, not temporary
  internal disagreement. No eventual collection deadline or progress claim.

Report counterexamples as model traces. Neither a trace nor a clean bounded
search establishes behavior of a compiled runtime.
