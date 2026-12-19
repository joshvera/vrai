# Running the checker from VS Code

**Spock: Check model** is experimental and off by default. Set
`spock.experimental.check` and point `spock.server.path` at a binary built with
`experimental-diagnostics`. Save the entry and imports before checking. The command
runs the local checker on the active file, even with a saved cloud default.
Set `spock.experimental.checkModel` to select one model. Otherwise the command
checks every model in the file.

## What the editor accepts

The extension runs the executable directly in the entry's directory, disables
the cache and requests JSON reports and a fresh diagnostics file in a private
temporary directory. It removes the directory after the run. See the
[publication contract](../../../docs/rfds/RFD0021-unified-suites-and-proof-progress.md#experimental-diagnostics-publication-559).

1. Read the final complete receipt from this process's stderr. Require a published
   outcome, the requested destination and the actual process exit. Reject a
   signal, cancellation, timeout or missing receipt. Older binaries that lack
   the receipt cannot supply findings.
2. Verify the entire artifact, including line endings and count. Bind each
   report in order to its exact stdout line, spec, model, raw outcome and status.
   Check each finding's invocation and report index, evidence digest and
   pointer to the final recorded state (or outcome for an empty trace).
   The extension keeps integers exact through parsing.
3. Check each loaded file against its digest and rebuild the sorted source graph
   digest. Resolve names under the enclosing `spec` root or the entry directory.
   Reject changed sources and dirty or mismatched open buffers. An imported
   invariant's `claim.declaration` points into its own module. For a local
   invariant, use `span`. Require the full qualifier to match the module path
   (`pkg::lib::State::ok` belongs to `pkg/lib.spock`). Reject a claimed location
   when its module cannot be verified. Check the owner, member and selected
   bytes before converting UTF-8 byte offsets to VS Code's UTF-16 positions.
4. Publish results together. Each checked entry owns its diagnostics collection,
   separate from other entries and the language server. Editing an entry or
   import clears dependent diagnostics and trace navigation. Saving reruns
   affected checks. The extension records filesystem events throughout the
   run, including cleanup. Before displaying results, it rechecks changed files
   in the new graph against the verified bytes, even for closed imports.
   A superseded run cannot reinstall older findings.

## Reading results

An expected invariant violation can exit zero. It still has a counterexample,
shown as information. An unexpected violation is an error. The checker may also
report unsupported categories, unfinished checks or execution errors without
findings. Only a verified successful report with no unchecked claims gives a
clean engine result. This does not certify a model.

**Show Counterexample States**, **Next** and **Previous** display recorded
actions, arguments, values and changed fields. Only the failing state links to
the verified declaration. The trace supplies no source location for actions.

## Acceptance

The repository recipe `just diagnostics-vscode` runs the Node tests and launches
an isolated Extension Host with the installed dependencies. Set `SPOCK` to the
absolute path of a diagnostics-enabled executable and `CODE` to the VS Code
executable if needed. The host checks an imported invariant beside a local
namesake, follows the trace, repairs the import and breaks it again. The
language server and an independent diagnostic on the import retain their
own findings. The manual `tree-sitter` workflow builds the publisher and runs this test under Xvfb.
