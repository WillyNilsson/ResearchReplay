# Reproduction guide

This guide covers the manuscripts in [open-problems](README.md) and the two earlier [Borel papers](../proofatlas/borel/). The projects were developed with AI assistance. We make no claim of priority. The manuscripts are open to independent review.

## Check the downloaded files

In a checkout of this repository, run the following with Python 3.10 or later. These steps require only the standard library.

    python3 open-problems/audit.py
    python3 proofatlas/replay.py

The first command verifies the two SHA-256 manifests, counts PDF and source pairs and compares the recorded replay lists to the Lean sources in the manifests. The second regenerates the finite Pisot and causal examples. A matching checksum identifies a file. It cannot certify the proof or the date of discovery.

## Replay a formal proof

The 18 packages below have 413 local modules counted by package. Some projects share code. A paper and its companion may use the same project. Each row links to the scope notes and the recorded kernel replay.

| Project | Modules | What the formal result covers |
|---|---:|---|
| [Disjoint clusters](bhk/) | [7](bhk/lean/replay.txt) | A six-vertex counterexample and covariance formula. The weighted repair theorems are written. |
| [Unit distances](brass/) | [38](brass/lean/replay.txt) | Extraction of a geometric core assuming the strict antipodal exclusion. The extremal counts and classification are written. |
| [Schreier graphs](canopy/) | [11](canopy/lean/replay.txt) | A counterexample to Question 4.14 and a finite estimate with hypotheses. The rooted growth threshold is written. |
| [Transportation costs](cardinal/) | [49](cardinal/lean/replay.txt) | An upper bound and a lower bound assuming three estimates of Xie. The alternative Gaussian bound and further classifications are written. |
| [Coarse vs. uniform](coarse/) | [20](coarse/lean/replay.txt) | A counterexample to one implication, plus one target for all separable metric sources. |
| [Dimension growth](control/) | [16](control/lean/replay.txt) | Two main group constructions. Finite quotient and action applications are written. |
| [Stable metrics](kalton/) | [37](kalton/lean/replay.txt) | The arbitrary-density reflexive theorem, sharpness and optimal controls. The general weak-compactness extension is written. |
| [Integer lattices](lattice/) | [23](lattice/lean/replay.txt) | Fixed-scale coloring estimates and small ranks. Boundedness in all ranks remains unresolved here. |
| [Property Q](layers/) | [27](layers/lean/replay.txt) | A countable metric counterexample and two distortion formulas. The Schur example is written. |
| [Lp nonembedding](lp/) | [24](lp/lean/replay.txt) | The real unit-interval answer to Problem 24, a mixed-exponent obstruction and uniform collapse. The best sphere coefficient is written. |
| [Maximal operators](maximal/) | [20](maximal/lean/replay.txt) | Qualitative unboundedness from failure of negative type. The rates are written. |
| [Perfect sets](perfect/) | [17](perfect/lean/replay.txt) | Four central affine and uncountable-closure statements. The analytic and smooth companion papers have written proofs. |
| [Projective graphs](projective/) | [8](projective/lean/replay.txt) | Graph properties of the 48-vertex witness. The surface embedding and the infinite family are written. |
| [Small color classes](smallclasses/) | [4](smallclasses/lean/replay.txt) | A cylinder estimate under explicit hypotheses. The surface conclusions are written. |
| [Separable bidual](universal/) | [29](universal/lean/replay.txt) | Existence and sharp coarse distortion for c₀ in Problem 27. The longer strings of duals and the general metric theorems are written. |
| [Borsuk covers](wheels/) | [30](wheels/lean/replay.txt) | The finite version of Hujter–Lángi Problem 1. The Problem 3 constructions are written. |
| [Weak completeness](wsc/) | [23](wsc/lean/replay.txt) | Both implications in Kalton 6.4 and quantitative upper estimates. The property Q and Schur applications are written. |
| [Borel decompositions](../proofatlas/borel/) | [30](../proofatlas/borel/verification.txt) | The Euclidean deduction assumes measurable matching and null-charge rigidity. Lean also checks the orbit bound for pointwise flows and selected lemmas for local fields. |

For example, to replay the coarse and uniform embedding result from the repository root, install [Lean with elan](https://lean-lang.org/install/) and run

    cd open-problems/coarse/lean
    lake exe cache get
    lake env python3 verify.py

Each project pins Lean 4.28.0. Projects using mathlib pin revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Use the same commands in the appropriate directory for another project. The projective graph and small color class projects need only the Lean distribution, so omit the cache command there. For Borel use `proofatlas/borel` as the project directory. Preparation can require internet access and several gigabytes of free disk space. The recorded runs used locally staged dependencies.

The project scripts compile local modules into an empty temporary directory, review the listed axiom reports and replay local declarations with Lean’s kernel. The local proofs depend on the imported libraries and toolchain. The order of replay lines may vary. Compare the sets of modules and axiom reports. The audit of axioms alone cannot identify assumptions in a theorem statement, so check the hypotheses in the linked source.

## Checks on the public copies

On 27 December 2026 we downloaded the public repository anonymously and checked the following results. The manuscript, Lean and verifier sources match [this version](https://github.com/WillyNilsson/ResearchReplay/commit/c3d0826e1d6a238066c23e1ec809ca7232edcfd2).

- Three passes of pdfLaTeX with shell escape disabled rebuilt the 53 manuscript PDFs. The output of `pdftotext -layout` matched for every page, 641 pages in total. This compares extracted text. PDF timestamps and rendering details may vary.
- Each of the 18 Lean project verifiers completed from source with the specified toolchain and locally staged libraries. The 413 module replays and 202 printed lists of axiom dependencies matched the archived records, allowing for replay order. Counts include shared modules and repeated declarations. The 413 source files have 392 distinct file contents. Each list used at most propositional extensionality, classical choice and quotient soundness.
- The [Pisot and causal checks](../proofatlas/README.md) reproduced the recorded outputs. Two further complete runs of the [voter-model verifier](extremal/voter/review.md#complete-replays) matched the original on all 242 intervals apart from timings.

These tests concern reproducibility. Whether each formalization captures the intended question and whether the written arguments are sound remain matters for mathematical review.

## Computation and written mathematics

The [voter-model papers](extremal/voter/) include a computer-assisted inequality, with its own [coverage report](extremal/voter/check/coverage.txt) and [review record](extremal/voter/review.md). The [link-dynamics paper](extremal/link/) uses interval arithmetic for numerical enclosures. Other programs test finite examples or calculations as described in each folder. Their outputs do not verify the general arguments.

See the [public version record](HISTORY.md) for the commits associated with each group of manuscripts.
