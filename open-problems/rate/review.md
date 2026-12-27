# Scope and prior results

Reviewed 26–27 December 2026 UTC. The manuscript addresses the sharp exponential base and the multiplicative error for many forbidden lengths.

## Original question and current status

[Erdős Ledger, problem 706](https://erdosledger.com/problems/706), release 9bb1620 dated 26 December 2026, separates the estimation of the growth rate from the polynomial upper bound conjecture. It reports 4.0485^r < L(r) ≤ 7^r and records the optimal base as undetermined. The [machine-readable record](https://erdosledger.com/api/problems/706) and the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/706.lean) concern finite point sets in the plane, with adjacency exactly at one of r allowed lengths.

Galán's [preprint](https://github.com/decalion89/chromatic-number-of-the-plane/blob/cb660f322dce47a773f347d39818ffc46e6ca72c/papers/forbidden-distances/forbidden-distances.pdf), pp. 4–5, quotes the original question from [Erdős, Combinatorica 1981](https://doi.org/10.1007/BF02579174). The author's archive was inaccessible here, so the wording was checked against that quotation and the two public formulations above. The polynomial conjecture was disproved before this draft. The new estimate pins down the exponential rate as the reciprocal of an independent density constant. It gives no numerical evaluation of that constant or unrestricted leading factor.

## Mathematical dependencies

- Bukh, [Measurable sets with excluded distances](https://arxiv.org/abs/math/0703856), Theorem 1, proves convergence of the density for a fixed number of far-apart distances. Sections 4–6 motivate the quantitative approximation in the new paper.
- Galán's Theorem 12 supplies the ordinary planar coloring transfer and Theorem 9 the two-scale lower bound. His Corollaries 6, 7 and 10 contain prior exponential lower bounds, the 7^r upper bound and the improvement for recursively chosen distances. Lemma 14 is the qualitative approximation. The proof of Theorem 1 gives finite-support fractional colorings.
- Howe, Huffman, Kohlmeyer and Kruer, [Erdős problem 706 and uniform multiscale refinements](https://hexagonmath.org/2611.00779v1), Part 1 gives a detailed exposition of the earlier argument including the exact lower bound, and Part 2 gives a qualitative uniform product theorem for compact planar clusters and a quantitative result for a fixed weighted graph. The present uniform bound is expressed directly through each cluster's optimal density.
- The upper bound and density estimates in the new paper do not use any recent coloring transfer. The ordinary higher-dimensional lower bounds invoke [Bass, Theorem 2.1](https://github.com/outsidetext/euclidean-chromatic-transfer/blob/44cb2c4e48eb679ab971ae4bccee768152d42ba1/preprints/Monochromatic-distances-in-finite-colorings-of-the-plane-October-14-2026/paper.pdf) for algebraic distances. [Davies, Theorem 1.1](https://arxiv.org/abs/2610.12301) covers rational squared lengths in dimensions at least four.
- Scheinerman and Ullman, [Fractional Graph Theory](https://www.ams.jhu.edu/ers/wp-content/uploads/2015/12/fgt.pdf), Corollary 3.4.3, establishes the disjunctive-power limit for finite graphs. The qualitative upper bound in this draft also follows by combining that fact with Galán's finite-support fractional approximation. The quantitative density, palette construction and polynomial bound do more than the qualitative limit.

## Recent coverage

I examined the Erdős Ledger and formal statement, [Is It Solved](https://isitsolved.com/erdos/706), relevant public GitHub versions, Hexagon searches for 706, forbidden distances, Galán, and unit distance, and arXiv and DataCite searches covering the same subject. I found no earlier statement of the sharp exponential base, the polynomial multiplicative error, or the constant-factor upper bound at exponential separation. This is a bounded search. The newer numerical preprint [Zenodo 25156793](https://doi.org/10.5281/zenodo.25156793) was flagged during review and is unnecessary for any claim in the draft. Numerical context uses the older published upper estimate for unit-distance-avoiding density.

## Internal checks

Run `python3 check.py` for a rational recurrence check through 74 stages and finite enumeration of the staggered grids in dimensions two and three. These supplement the proofs in the paper. They do not prove the estimates for real parameters.

## Proof details worth checking

The smoothing lemma controls the error by the square norm of the input times a power of the smoothing radius. In Section 4 keeping that square norm, bounded by the current mean, makes the accumulated error relative to the mean and hence uniform even at exponentially small densities. The local estimate uses the average of restricted pair counts over cube translations. A finite net of radii is taken before the union bound. This avoids inferring a bound on the mean of a supremum from a supremum of means.

Section 6 improves the planar polynomial factor from the direct covering bound r² to r log(2r). The event that any offset lies in the excluded initial gap has probability at most one quarter. Truncating each reciprocal offset at the gap before averaging allows a second exclusion of probability at most one quarter. The same shift therefore works for every group. The physical thickening radius in each group exceeds the old distances by a factor at least exp(g/2)/M. This supplies separation for the staggered grids. Reperiodizing the intersection in one large cube controls the logarithm of the number of net points by the length of one grid interval, independently of the original periods. Palette sizes at least double at each step, enough for a summable sequence of relative errors in the multiplicity estimates.

The script `shifts.py` checks an integer model of the common shift, including families with repeated scales. Its constants belong to that discrete experiment. The proof uses asymptotic constants depending on the dimension and the width of the cluster band.
