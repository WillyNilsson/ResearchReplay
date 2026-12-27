# Unit distances in normed three-space

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete. Prepared with AI assistance for Willy Nilsson.

The [manuscript](brass.pdf) gives a proposed proof of the three-dimensional case of Brass's conjecture as stated by [Swanepoel, Conjecture 10](https://arxiv.org/abs/1702.00066v2). The [LaTeX source](brass.tex) builds with two runs of pdflatex. The claims concern sufficiently large n.

* **Theorem A.** The maximum over all three-dimensional norms is attained in the maximum norm. Its exact value is ⌊3n²/8⌋ + ⌊(n+3)/8⌋. The graph is complete four-partite with one matching added. The precise size condition is in the theorem.
* **Theorem B.** Every fixed norm attaining the leading coefficient 3/8 has a quadruple of nondegenerate segments with all cross distances one. Their possible lengths determine the exact eventual maxima for both unit distances and diameters. In every remaining norm the leading coefficient is at most 1/3.
* **Theorem C.** The ordinary antipodal maximizers for sufficiently large n are exactly balanced configurations on the four matching edges of a parallelotope, with all eight vertices present.

The proof invokes the finite strict antipodality obstruction from [Ziegler, Proposition 5.3](https://hexagonmath.org/abs/2612.08598v1), a very recent preprint. The propositions concerning lines, templates and unit-distance counts have been checked in a separate agent review. This is a research manuscript, without journal peer review. See [the literature notes](LITERATURE.md) for scope and priority checks.

## Supplement on strict antipodal pairs

The [supplement](obstruction.pdf) gives a direct minimum-volume proof of the exclusion of a complete four-partite graph with two vertices per part. This is a consequence of [A. S. Ziegler's Proposition 5.3](https://hexagonmath.org/abs/2612.08598v1). His proposition also describes the links of four-cycles. Only the exclusion is proved in the [supplement source](obstruction.tex). The proof is written, including the comparison of five affine coefficients and the cases for orientation changes. It is not counted as a separate conjecture.
