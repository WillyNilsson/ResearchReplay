# Proof dependencies and points for review

This note records internal checks on 27 December 2026. A second agent read the mass argument and production verifier, then the original finite-size comparison through the balanced binary optimizer. A subsequent review checked the two arguments again, completed the all-distinct comparison and developed the exchangeable-color extension. These are internal project checks. The final logarithmic and exchangeable comparisons in particular deserve further mathematical scrutiny.

## The leading bound and stability

1. **Time scale and the lower bound.** The rate in the first paper is N⁴ total updates per unit time. The conductance of an edge is N/W for W = 2|E|/N². At the two equal end groups on a barbell the limiting resistance is 2/27. The two-walker lower estimate and the balanced bit disagreement give 1/108, consistent with the leading term after rescaling in the second paper.
2. **Groupwise changes.** Small resistance is used for coherence at fixed positive times. A separate killed-walk estimate controls exits on a time mesh. The terminal features of the weighted two-forests are held fixed over the mesh. The local inequality is applied to individual group changes before the size of the terminal set tends to infinity. The feature of the residual mass can be any number in [0,1]. Its contribution to the initial objective is convex in that feature, so the two endpoints suffice. Taking the complementary feature gives the same test.
3. **Equality geometry.** The resistance bottleneck is obtained on sets in the original graph. Their distance is measured before deleting vertices or edges. This property is needed by the second paper. The actual end sets are the closed neighborhoods of the groups carrying stationary mass. All the degrees summed over each group count edges lying inside its closed neighborhood.
4. **From bits to other laws.** Sampling with replacement and two applications of Jensen give the fixed-sample inequality. Uniform control of large sample sizes uses the monotone binary survival probability. The condition on pair disagreement is used here. No claim follows for arbitrary biased binary starts. The all-distinct time bounds every other law on the same graph by the graphical construction.

## The finite verification

Sections 7–9 of [the first paper](voter.pdf) contain the analytic boundary cases and describe the finite problem. In [check](check), exact.hpp implements directed integer bounds. The suggestions in guide.hpp may depend on floating point. Each successful test must pass the integer inequalities. The proof does not extrapolate between sampled masses. It certifies the hull of a cell by its compatible vertex pairs and an interpolation allowance.

The review included the base-2 logarithm reduction and tail allowance, signs of the rounded tangent coefficients, the correction for equal feature values, the complementary states in the Bellman relaxation and the interpolation error from the perspective and entropy terms. The grid review included the sorted endpoint pairs, cached passes, the extra-atom ratio, relative rounding at the smallest retained mass, clipping and the local subdivisions. The code assumes GCC-compatible arithmetic shifts and signed 128-bit integer operations. Section 9.5 bounds the intermediate sizes. Additional independent scrutiny of the implementation and overflow bounds would be valuable.

The first complete record combines resumed jobs after an interruption. Every one of the 242 requested bands has exactly one successful terminal line, with no gaps in the covered ranges. Total reported CPU time was about 7,368 seconds. The 130 bands of rows 1–4 and one demanding example each in rows 6 and 7 also ran with undefined-behavior checks enabled. Independent long double diagnostics found no mismatch in 30,000 logarithms, 256 mass lists and 384 pairs of suggested strategies, 316 of which passed the feasibility check. Numerical diagnostics cannot substitute for either the integer tests or the proof of the interpolation scheme.

## The integer maximizers

- **Sections 3–7.** A nearly extremal graph may have extra connections and dense pieces attached to the joining path. Projected voltage is harmonic away from the terminals. Contact of independent projected paths still requires a genuine discrete merger. Section 6 separates endpoint contact, where a deterministic time mesh suffices, from interior contact, where one uses the Brownian gap and center to force an order reversal inside a simple subpath. The full-start argument discards an exceptional event only for convergence in probability. It does not impose a moment bound on the number of walkers on that event. Restart separately controls the tail of the time to two walkers.
- **Sections 8–14.** The length counts edges, so a graph with clique sizes a,b has L = N + 1 − a − b. The coefficient of the squared imbalance after expanding the total degree term is −3n/8. Conditional on the entire collection of interior arrows, the core clocks keep their original rates. The occupation and immigration estimates use this distinction. High initial counts need separate control, since early absorption events are frequent. The binary interval reward satisfies 1/16 < H < 1/8 by strict comparisons with the middle walker and with the integrated interior count. Both strict inequalities affect the lattice comparison.
- **Section 15.** In the residue class N = 3k + 2 the order-N all-distinct penalty leaves three choices. The changes in the explicit polynomial L(D/4 − Δ²/2) are −7/2 and −1/2 in order of increasing clique size. These bounded differences alone would give a misleading answer. At one end the arrival intensity is half the site-one occupation probability. Integrating between N and the diffusive cutoff gives (log N)/π + O(1). A unit change in the auxiliary size changes its mean multiple-occupation time by half this count to leading order. The meeting weights sum to 1 + O(N⁻²). Together these estimates give a positive gap (log N)/(4π) + o(log N) for each step.
- **Stopping and departures.** The representatives are chosen from the present configuration. A switch is counted only if another walker remains inside the departing core. A return from an extra departure cannot simply be bounded separately from that departure at logarithmic precision. Their two changes in the backward value cancel except for controlled encounters, intervening jumps, and long excursions. The terminal event with at least three remaining walkers is estimated by giving a traversing path priority and bounding its hitting density against occupation in an independent coalescent. This part of the proof should be reviewed independently of the simpler binary comparison.

## General exchangeable starts

The third paper uses Proposition 21 of the second paper only for the residual comparison of three sizes. The reduction to those sizes uses estimates at coarser precision. The reward divided by the probability of agreement of the first pair and disagreement of a third sample may grow linearly in the number of surviving walkers. A bound by an absolute constant would be invalid. The proof uses the increment and second-difference bounds from sampling without replacement.

In Proposition 4, convergence after rescaling by L² would by itself give no control of a change by one site. The common-arrow coupling gives nonnegative measures for the first difference. Their binomial moments follow from the finite-interval Pfaffian with its first-order lattice correction. Total mass converges even after integration, since the drift of the squared gaps gives the exact integrated mean (L²−L)/2. This removes the need to exchange an infinite alternating expansion and a small-time limit. Proposition 6 uses a separate mesh comparison because the normalization of the reward can also amplify core multiplicities.

The threshold example has a second expression in terms of the mean exit time from a square for a diffusion with generator the Laplacian. This fixes the factor of two in the Brownian normalization. The comparison at equality of the two leading terms gives no strict ordering. In particular it does not establish that the mixed-size barbell ever maximizes.

## Complete replays

Two additional runs of the archived verifier covered all 242 intervals. A separate internal reviewer ran the [ordinary build](check/replication.txt). A further run used [undefined-behavior checks and standard-library assertions](check/ubsan.txt) with GCC 14.2.0. That run completed without a diagnostic. In both runs all interval parameters, cell counts and non-timing transcript fields matched the original. The runs used the same mathematical reduction and C++ source. A common error in either would not be ruled out by agreement.

From the check directory run the following to audit coverage and compare the three records.

    python3 compare.py

To build the instrumented verifier, use the following compiler command in place of the ordinary build command in the [guide](README.md).

    g++ -std=c++20 -O3 -ffp-contract=off -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS verify.cpp -o verify

The instrumented record combines the first six rows with independent invocations of the seventh-row intervals. The comparison program matches the runs by their parameters and ignores elapsed times. Floating-point suggestions can differ on another platform. The acceptance criterion remains the integer tests and zero unresolved cases in every interval.

## Limits of this review

These three working papers share estimates and theorem references. The computer-assisted step belongs to the first paper. Its [coverage report](check/coverage.txt) records 242 intervals and 1,736,578 base cells with no unresolved cases. The [instructions](README.md) explain how to replay the check from source. Reproducing the arithmetic does not verify the surrounding probabilistic reductions or the two follow-up proofs. All three are open for independent review. We make no claim of priority.
