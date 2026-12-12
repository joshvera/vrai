# F0024 M1, lost manifest ID

Experimental research only. Base and local origin/main were
`caff28afb029ed9370a2e0c3029b7d782eb1180b` (#237). Remote refresh was
unavailable. The read-only sibling review/replay-m1 was at
`25262363550c9493ae3e7e62c82b80d14e227983`.

From this directory, use **build** once with a fresh target and **digest**
to link the small BLAKE3 reader against the same locked crate. **experimental**
checks the SHA-256 pins in the justfile before executing either binary.
The pins identify this local build. For a fresh build, review the printed
hashes and supply the matching just variable overrides if they differ.
The adapter source is also pinned in probe.py.

The broken cache adapter and drive each exit 14. The host observes one
conformance done ending on flush, checker EOF and both waits. It first
substitutes an incorrect capture digest. After checking the tree is
unchanged it copies the original pending bytes and adapter into a second
private directory. Both finalizers receive the same valid receipt.

As in research/trace-delivery, the host closes the sole stdout reader
before releasing stdin EOF in the loss case. M1 reads the receipt to EOF
before sealing. This orders reader loss before the write without sleeps.
The write itself follows rename and pending cleanup in
`spock/crates/spock/src/trace/package.rs` (seal and finalize).

## Observed on macOS, cargo +1.97 (1.97.1), debug

**experimental** passed normally and with PYTHONOPTIMIZE=1, five finalizations
each. A deliberately incorrect checker_sha stopped the probe before drive.
The ordinary run produced the following results. Received counts bytes at
the host, so zero for a closed reader says nothing about attempted writes.

| Receipt / reader | Exit | Received | .sealed.pending | sealed |
|---|---:|---:|---|---|
| Wrong digest / open | 150 | 0 | unchanged | absent |
| Valid / open | 0 | 65 | absent | complete |
| Retry / open | 150 | 0 | absent | unchanged |
| Valid / closed | 101 | 0 | absent | complete |
| Retry / reopened | 150 | 0 | absent | unchanged |

The failed control reported `wrong capture digest`. The closed case panicked
with `failed printing to stdout: Broken pipe (os error 32)`. Both retries
reported `destination already exists`. File bytes and inode numbers stayed
unchanged on retry.

BLAKE3 over exact manifest.json bytes gave these IDs.

- Open, equal to stdout before LF, `8bb603dcaa6c160cad267e33e9c6e51f4e875420af4da5379c81c2e7cbba26ab`
- Closed, recovered from disk, `4ca1c5f06aeda3391cd18a7321a7b2d2410a88178f6095f7dae72428cbe30c58`

Both manifests matched the checker and all three file digests. The model
matched the source, done matched the receipt, and batch diverged on the
last event. Only report.json seconds (0.004765333 vs 0.005734875) and the
corresponding manifest file digest differed in the parsed comparison.
Recreating a capture elsewhere cannot be counted on to recover the ID.

## Recovery

A failed finalizer exit alone leaves publication ambiguous. In the trusted
fresh parent, preserve the destination, check its contents against the
receipt and expected inputs, and hash the original manifest bytes. A local
digest alone cannot authenticate an untrusted directory or prove delivery.
Retry against this existing directory neither returns the ID nor replaces
the evidence. The wrong-digest control instead retained a usable pending
capture. These observations cover sequential retries on this binary only,
without claims about racing writers, crash durability or Lean proofs.
No publication policy change or deferred implementation.
