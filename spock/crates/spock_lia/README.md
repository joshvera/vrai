# spock_lia

Spike: an in-house decision procedure for `spock prove`'s obligations, with no dependencies.

- `front`: a sound relaxation of the SMT-LIB that `spock prove` sends to z3 (arrays as finite
  maps over the keys in use, datatypes as tags and fields, universal Int hypotheses instantiated
  at literal and symbolic keys, skolemized existentials, `div`/`mod` by constants). UNSAT of the
  relaxation implies UNSAT of the original; SAT means unknown.
- `solver`: CDCL(T) over Tseitin gates with a Dutertre–de Moura simplex on `i128` rationals,
  bound propagation and branch and bound. UNSAT answers carry a certificate (RUP steps with
  hints, Farkas steps, branch atoms), trimmed to the steps the empty clause needs.
- `check`: re-checks a certificate in Rust; `lean`: writes it, sliced to the definitions it uses,
  for `formal/Lia`.

```
spock-lia [--lean DIR] transcript.smt2...
```

reads transcripts captured from `spock prove`'s z3 pipe (with z3's answers in `<file>.out`)
and prints one TSV row per query.
