# Third-party code

Vrai's own code is under the MIT license in [`LICENSE`](LICENSE). This repository also
contains, or transcribes, code from the projects below. Each keeps its own license and
copyright.

| Path | Source | License |
|---|---|---|
| `spock/` | [leostera/spock](https://github.com/leostera/spock) by Leandro Ostera, with Vrai's changes on top | MIT, [`spock/LICENSE`](spock/LICENSE) |
| `formal/TypedTLA/` | `formal/TypedTLA` of [leostera/spock](https://github.com/leostera/spock) | MIT, [`spock/LICENSE`](spock/LICENSE) |
| `formal/Composed/Composed/Velvet.lean` (transcribed definitions) | [verse-lab/velvet](https://github.com/verse-lab/velvet) at `ce0dc5c` | Apache-2.0 |
| `formal/Composed/Composed/Veil.lean` (transcribed definitions) | [verse-lab/veil](https://github.com/verse-lab/veil) at `b1128cc5` and [verse-lab/loom](https://github.com/verse-lab/loom) at `dc269f2` | Apache-2.0 |
| `formal/Composed/Composed/Lentil.lean` (transcribed definitions) | [verse-lab/Lentil](https://github.com/verse-lab/Lentil) at `8626b0e` | Apache-2.0 |
| `formal/Composed/Composed/Leslie/` (mirrored definitions) | [rupakm/leslie](https://github.com/rupakm/leslie) at `58e58b2` | Apache-2.0 |
| `tlc/examples/` (wrapper modules only) | extend specs of [tlaplus/Examples](https://github.com/tlaplus/Examples), which are not copied here | MIT |
| `tla2tools.jar` in the `tlc-*` releases (unmodified binary, used by CI; not in the repository) | [tlaplus/tlaplus](https://github.com/tlaplus/tlaplus) at the commit the release names; it bundles Jakarta Mail and Activation, JLine, Apache Commons Math and Gson | MIT (Microsoft Research); bundled code EPL-2.0, BSD-3-Clause, Apache-2.0, texts inside the jar |

The transcribed Lean definitions are copies of a few definitions, made so that theorems can
be stated about them without depending on those packages; `formal/Interop/` proves each
transcription equal to the original at the pinned commit. The Apache-2.0 license text is at
<https://www.apache.org/licenses/LICENSE-2.0>. The files that transcribe these definitions
say so in their headers, with the source file and line numbers.
