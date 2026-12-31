# Verification and dependencies

The [Lake manifest](lake-manifest.json) pins all packages. This project uses Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Lake 5.0.0-src+611c117 and Mathlib v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [version log](logs/versions.log) includes transitive revisions and the hashes of the release executables used for verification.

## Reproduce from a checkout

Use Bash, Git, Python 3 and GNU core utilities. Install the official Linux Lean 4.36.0 distribution or use elan with the pinned toolchain. From the repository root, run

```bash
cd formalization/hodge-selmer
export PATH="$(lean --print-prefix)/bin:$PATH"
mapfile -t imports < <(awk '/^(public )?import Mathlib[.]/ {print $NF}' Nilsson/*.lean | sort -u)
lake exe cache get "${imports[@]}"
lake build
lake env lean Audit.lean
bash verify.sh
```

The cache command above requests only the direct Mathlib imports and their dependencies. `lake exe cache get` also works if a full cache is preferred. The last command builds and audits the library again, then replays proofs, overwriting the corresponding logs. It requires the checker binaries shipped with the Linux release. The generated declaration export is in `.lake/proofs.ndjson`. It can also be replayed independently with

```bash
lean4lean --import .lake/proofs.ndjson
leanchecker --from-export .lake/proofs.ndjson
```

## Verification record

The recorded run built 511 project modules and audited 1575 selected declarations. The independent checker replayed 62,124 declarations with dependencies. Only `propext`, `Classical.choice` and `Quot.sound` appeared in the audited axiom lists. External mathematical assumptions are parameters in the theorem statements. Kernel validation does not establish that the manuscript's geometric or arithmetic objects satisfy those parameters.

| Check | Evidence |
|---|---|
| Lean build | [Build](logs/build.log) |
| Signatures and axioms | [Audit](Audit.lean) · [Output](logs/statements.log) |
| Proof modules checked against their imports | [Per-module replay](logs/modules.log) |
| Selected declarations and transitive dependencies | [Export command and digest](logs/export.log) |
| Replay from the same text export | [Lean kernel](logs/kernel.log) · [Lean4Lean](logs/independent.log) |

[verify.sh](verify.sh) runs each module in a separate process because the multi-module checker crashed in an initial combined run. The independent checker reads the official declaration export because direct loading of project object files reported an incompatible header. The aggregate module contains only imports. Timing, log order, executable paths and export serialization can vary between runs.
