# Unit distances in normed three-space

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete. Prepared with AI assistance for Willy Nilsson.

The [manuscript](brass.pdf) gives a proposed proof of the three-dimensional case of Brass's conjecture as stated by [Swanepoel, Conjecture 10](https://arxiv.org/abs/1702.00066v2). The [LaTeX source](brass.tex) builds with two runs of pdflatex. The claims concern sufficiently large n.

* **Theorem A.** The maximum over all three-dimensional norms is attained in the maximum norm. Its exact value is ⌊3n²/8⌋ + ⌊(n+3)/8⌋. The graph is complete four-partite with one matching added. The precise size condition is in the theorem.
* **Theorem B.** Every fixed norm attaining the leading coefficient 3/8 has a quadruple of nondegenerate segments with all cross distances one. Their possible lengths determine the exact eventual maxima for both unit distances and diameters. In every remaining norm the leading coefficient is at most 1/3.
* **Theorem C.** The ordinary antipodal maximizers for sufficiently large n are exactly balanced configurations on the four matching edges of a parallelotope, with all eight vertices present.

The proof invokes the finite strict antipodality obstruction from [Ziegler, Proposition 5.3](https://hexagonmath.org/abs/2612.08598v1), a very recent preprint. The propositions concerning lines, templates and unit-distance counts have been checked in a separate agent review. This is a research manuscript, without journal peer review. See [the literature notes](LITERATURE.md) for scope and priority checks.

## Supplement on strict antipodal pairs

The [supplement](obstruction.pdf) gives a direct minimum-volume proof of the exclusion of a complete four-partite graph with two vertices per part. This is a consequence of [A. S. Ziegler's Proposition 5.3](https://hexagonmath.org/abs/2612.08598v1). His proposition also describes the links of four-cycles. Only the exclusion is proved in the [supplement source](obstruction.tex). The proof is written, including the comparison of five affine coefficients and the cases for orientation changes. It is not counted as a separate conjecture.

## Lean verification of the core construction

In a real normed space of dimension three, suppose a finite set of n points has at least 0.749n unit-distance neighbors at every vertex. Assume the strict antipodal exclusion [NoStrict](lean/Brass/Peak.lean) and the explicit size threshold in [MinDegree.seed](lean/Brass/Cluster.lean). Lean then constructs four classes of 10¹⁸ sites satisfying the [Core conditions](lean/Brass/Batch.lean) on a common [geometric frame](lean/Brass/Frame.lean). The proof includes extraction from the minimum degree bound, clustering the four classes, and the geometric implications of the strict antipodal obstruction.

The supplement gives a written proof of the exclusion. It remains a hypothesis in Lean. The subsequent argument that controls the remaining sites, the final extremal counts, the lower bounds and the equality classifications are written proofs. The Lean project does not establish Theorems A–C in their entirety.

The [entry point](lean/Brass.lean) audits six declarations. With Lean 4.28.0 and the pinned mathlib revision, run the following from the [Lean directory](lean/).

    lake exe cache get
    lake build Brass
    lake env python3 verify.py

The verifier compiles all 38 local modules in a temporary directory, treats warnings as errors, checks the [axiom lists](lean/axioms.txt) and replays the local declarations using Lean’s kernel. The [replay record](lean/replay.txt) was produced with locally staged dependencies. The [Lake log](lean/lake-build.txt) records the final incremental build.

