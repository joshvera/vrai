# Running the checker from the extension (E0)

Status: design for #561, E1 to E3. Experimental, and it changes nothing about `spock lsp`. Verified against `spock check` built at `origin/main` with `--features experimental-diagnostics`.

## Invocation

The command `Spock: Check model` exists only when `spock.experimental.check` is true. It checks the saved file, never the buffer. It refuses a dirty document. The extension spawns the binary from `spock.server.path`, with no shell:

```
spock check --json --no-cache --model <m> --diagnostics-json <run-dir>/d.jsonl <file>
```

The working directory is the file's directory (diagnostic paths are relative to the source root). `<run-dir>` is a fresh temp directory per run, removed afterwards. The model comes from a quick pick, then from the setting. A binary built without the feature rejects the flag. The extension reports that, and does not treat it as a pass.

## What it consumes

- Exit code and stdout, one `version: 1` report: `spec`, `model`, `outcome.kind` (`invariant` for a violation, `error` for a load failure), `trace[]` (`action`, `args`, `state`), `passed`. Exit 0 is a pass, 1 a violation, 150 a spec or tool error. Anything else, a signal, a timeout, unparseable stdout or `version != 1` is a failed run.
- `d.jsonl`, one `version: 1` diagnostic per line: `code`, `message`, `source.entry`, `source.files[entry]` (sha256 of the entry bytes), `model.name`, `span` (`file`, `lo`, `hi` as UTF-8 byte offsets, `line`, `column`, `precision: "declaration"`), `detail.state` and `evidence[0].{sha256,pointer}`.

The verdict comes from exit code plus stdout. An empty `d.jsonl` means nothing: it is the same for a pass, an unsupported category and a failed run (#559).

## Rejecting stale results

A result is shown only if every binding holds. Otherwise it is discarded and the status bar says "stale result discarded".

1. **Invocation.** The diagnostics path is new for each run and the checker creates it exclusively, so an earlier file cannot be read. Each run has a monotonic id. Starting a run, or any edit to the document, kills the previous child. A result is applied only if its id is still the latest for that URI.
2. **File contents.** Before spawning, the extension hashes the bytes of the file (H0) and records `document.version`. It accepts a result only if `source.files[entry]` equals H0, the file on disk still hashes to H0 after exit, and the document is still at the recorded version and not dirty. Spans are byte offsets into the H0 bytes, converted to editor positions from those same bytes.
3. **Report.** `evidence[0].sha256` must equal the sha256 of stdout without its trailing newline. A null digest (host without `sha256sum`) means the diagnostics are unbound, so they are rejected.
4. **Model.** `model.name` and `spec` must equal the report's and the requested ones, and the diagnostic code must agree with `outcome.kind`.

The diagnostics are stored per document URI and cleared on the next edit, so a highlight never outlives the text it points at.

## What is missing

- **Imports.** `source.files` holds only the entry, `source.graph` is null, and imported-module failures have `span: null`. An edit to an imported file mid-run is undetected. E1 therefore shows those failures at the model's file level and says so. This closes with #559 (graph digest) and the evidence contract's `RunIdentity`.
- **Invocation id.** The diagnostics carry none. Binding rests on the fresh path plus H0 plus the report digest. The evidence contract's per-invocation id would replace the path argument.
- **Scope and certification (E3).** Neither appears in the report or diagnostics. `docs/evidence-contract.md` on `claude/evidence-report` defines `vrai.certification/1` (`scope`, `outcome`, `identity`), but says the CLI does not consume it yet. E3 is blocked until `spock check` prints it. The extension would then require `identity` to match its own invocation, as `evidence::accept` does, and would show "engine only" for anything lacking an accepted certificate.
- **Trace navigation (E2).** The stdout `trace` has every state (names and values), but the diagnostic carries only the last state's fields and an index (`detail.state`). E2 reads the trace from the report that the digest in rule 3 binds.
- **Publication.** The file is not written atomically and a write failure only warns (#559). A truncated file fails line parsing, so the run is rejected.
