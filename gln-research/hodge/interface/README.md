# Frobenius on the original invariants

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Four-page note](periods.pdf) · [LaTeX source](periods.tex) · [Double-cover paper](../semisimplicity/) · [External verification record](https://math.mit.edu/~drew/gln/)

This note isolates an arithmetic input sufficient for Theorem 1(iv) of the double-cover paper. That test asks only for the part killed by monodromy. At the coefficient prime it suffices to study crystalline periods, even at a place of bad reduction.

**Status.** The conclusions for finite fields and arbitrary smooth proper varieties remain conditional. The Lean files here check implications against the statement file of [constantterm/gln at revision 2e2c0bf](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). We compiled its [Challenge.lean](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean) with its intentional proof placeholders. We did not rebuild the full upstream proof library. The identification with classical objects in the note, the geometric construction and the applications have written arguments only. No claim of priority or independent peer review.

## What was checked

| File | Result of the check |
| --- | --- |
| [Statement.lean](Statement.lean) | The statement away from the coefficient prime is formulated in mathlib alone. This file defines the proposition. |
| [Parts.lean](Parts.lean) | Mathlib-only proofs assemble the independent components, descend a squarefree annihilator and transfer semisimplicity to a kernel. The axiom reports for the main lemmas contain just `propext`, `Classical.choice` and `Quot.sound`. |
| [Away.lean](Away.lean) | From the specified arithmetic inputs one gets semisimplicity on the actual geometric Frobenius matrix, including at a ramified place. |
| [Above.lean](Above.lean) | The analogous deduction at the coefficient prime goes all the way from a corrected operator after extension to the residue-degree power of Frobenius on the original crystalline invariants. |
| [TraceInputs.lean](TraceInputs.lean) | Reports declarations directly mentioning `sorryAx` reached through the types and proof terms of the two conclusions, with shared dependencies counted once. |

The two arithmetic files report `sorryAx`. All 151 direct placeholder references reported by the diagnostic belong to declarations named in the upstream [comparator.json](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/comparator.json). These include the three result declarations used in the paper and supporting declarations inside the types of the inputs. For example, projecting out one clause still imports the type of the whole conjunction. The count measures syntactic dependencies in this statement environment. It gives neither a minimal set of mathematical hypotheses nor a verdict on the upstream proofs.

## Replay

Use Linux with Git, Python 3, Lean via elan, and a checkout of the pinned GLn repository. The specification alone is large. Obtain mathlib and its cache at the locked revision first. From the GLn checkout run

~~~sh
git checkout --detach 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474
lake exe cache get
lake env bash /absolute/path/to/ResearchReplay/gln-research/hodge/interface/replay.sh
~~~

[The script](replay.sh) expects Lean 4.34.1 and mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. It can also be run with the corresponding compiler on `PATH` and prebuilt mathlib and dependencies on `LEAN_PATH`, which was our test setup. It checks the source pin and specification digest, writes compiled objects and reports to a new temporary directory, prints that path and leaves the directory available for inspection. Run with ordinary Python assertion checks enabled. The script does not invoke the solution comparator.

For a separate investigation with a built proof library, the solution module named by the comparator is `Results.All`. Substituting it for `Challenge` in the arithmetic files and reviewing the new axiom lists would be a different test. The placeholder diagnostic in this directory is specific to the specification run.

Build the note with `latexmk -pdf -interaction=nonstopmode -halt-on-error periods.tex`.
