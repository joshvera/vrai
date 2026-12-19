# Running the checker from the extension (E0)

Status: design for #561, E1 to E3. E1 is implemented in `src/check.ts` and `src/checkCommand.ts`. Experimental, and it changes nothing about `spock lsp`. Verified against `spock check` built at `origin/main` with `--features experimental-diagnostics`.

## Invocation

The command `Spock: Check model` exists only when `spock.experimental.check` is true. It checks the saved file, never the buffer. It refuses a dirty document. The extension spawns the binary from `spock.server.path`, with no shell:

```
spock check --json --no-cache --model <m> --diagnostics-json <run-dir>/d.jsonl <file>
```

The working directory is the file's directory (diagnostic paths are relative to the source root). `<run-dir>` is a fresh temp directory per run, removed afterwards. `--model` is passed only when `spock.experimental.checkModel` is set. Otherwise every model in the file is checked, one report line each. A binary built without the feature rejects the flag. The extension reports that, and does not treat it as a pass.

## What it consumes

- Stdout, one `version: 1` report per model: `spec`, `model`, `outcome.kind`, `expectation_matched`, `unchecked`, `trace[]` (`action`, `args`, `state`). Exit code 0 does **not** mean safe: grading makes a violation the model `expect`s exit 0, with `outcome.kind` still `invariant` and `passed: true`. The verdict therefore comes from `outcome.kind`: `ok` is a clean report, which carries no source identity and is never shown as safe (see Clean verdicts), `invariant` is a violation (shown as information when `expectation_matched`, as an error otherwise), `error` is an error, and every other kind is "not a pass". The exit code only has to exist (no signal, no timeout). No reports, unparseable stdout or `version != 1` is a failed run.
- `d.jsonl`, one `version: 1` diagnostic per line: `code`, `message`, `source.entry`, `source.files[entry]` (sha256 of the entry bytes), `model.name`, `span` (`file`, `lo`, `hi` as UTF-8 byte offsets, `line`, `column`, `precision: "declaration"`), `detail.state` and `evidence[0].{sha256,pointer}`.

An empty `d.jsonl` means nothing: it is the same for a pass, an unsupported category and a failed run (#559).

## Rejecting stale results

A result is shown only if every binding holds. Otherwise it is discarded and the status bar says "stale result discarded".

1. **Invocation.** The diagnostics path is new for each run and the checker creates it exclusively, so an earlier file cannot be read. Each run has a monotonic id. Starting a run, or any edit to the document, kills the previous child. A result is applied only if its id is still the latest for that URI.
2. **File contents.** Before spawning, the extension hashes the bytes of the file (H0) and records `document.version`. It accepts a result only if `source.files[entry]` equals H0, the file on disk still hashes to H0 after exit, and the document is still at the recorded version and not dirty. Spans are byte offsets into the H0 bytes, converted to editor positions from those same bytes.
3. **Report.** `evidence[0].sha256` must equal the sha256 of stdout without its trailing newline. A null digest (host without `sha256sum`) means the diagnostics are unbound, so they are rejected.
4. **Model and file.** `model.name` must equal the report's, `source.entry` the file's name, and a span's file the entry. An invariant violation with no bound diagnostic is an error, not a verdict.

The diagnostics are stored per document URI and cleared on the next edit, so a highlight never outlives the text it points at. Saving a document that was checked reruns the check. With several models, each diagnostic is matched to its own report line by that line's digest.

## Clean verdicts

A clean report (`outcome.kind` `ok`) has no diagnostics and carries no source identity, so none of the bindings above can tie it to the bytes checked (#559). The extension validates it (spec equals the file name, model equals the requested one, `unchecked`, `trace`, `expectation_matched` and `passed` well typed) but reports it as "no violation reported, no source identity", never as safe. A violation is bound by its diagnostic's entry digest. Integers in states are parsed losslessly (i64). The failing state must be the final trace index (or `/outcome` for an empty trace) and match the evidence pointer. A span must lie in the file, select exactly the name it reports, and that name must be the violated invariant's member. The command accepts only `file:` documents, and the document text must equal the bytes read.

## What is missing

- **Clean-run identity.** The report needs a source digest and invocation id for a clean pass to be shown as safe (#559).
- **Imports.** `source.files` holds only the entry, `source.graph` is null, and imported-module failures have `span: null`. An edit to an imported file mid-run is undetected. E1 shows those failures on the first line of the file and says in the message that the invariant is declared in the other module and that no verified location exists. This closes with #559 (graph digest) and the evidence contract's `RunIdentity`.
- **Invocation id.** The diagnostics carry none. Binding rests on the fresh path plus H0 plus the report digest. The evidence contract's per-invocation id would replace the path argument.
- **Scope and certification (E3).** Neither appears in the report or diagnostics. `docs/evidence-contract.md` on `claude/evidence-report` defines `vrai.certification/1` (`scope`, `outcome`, `identity`), but says the CLI does not consume it yet. E3 is blocked until `spock check` prints it. The extension would then require `identity` to match its own invocation, as `evidence::accept` does, and would show "engine only" for anything lacking an accepted certificate.
- **Trace navigation (E2, implemented).** The stdout `trace` has every state (names and values) and the action with its arguments. The extension reads it from the report line that rule 3 binds, and offers `Show Counterexample States`, `Next` and `Previous` (a quick pick or stepping, values and changed fields in the Spock output, the failing declaration revealed). The report gives no location for actions, so only the state named by `detail.state` links to the invariant's declaration. Other steps show no location. The trace is dropped with the diagnostics on any edit.
- **Publication.** The file is not written atomically and a write failure only warns (#559). A truncated file fails line parsing, so the run is rejected.
