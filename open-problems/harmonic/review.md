# Scope, sources and proof checks

Prepared for Willy Nilsson with AI assistance. We make no claim of priority. Literature searches are incomplete.

## Earlier results

Reviewed on 26–27 December 2026 UTC.

- [Aldous and Fill](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf) use the worst total variation distance between two rows crossing 1/e. See pages 113 and 119. Proposition 14.6 on page 463 states the upper bound on the largest meeting mean M in terms of H. Open Problem 14.8 asks for a universal reverse inequality. The proof in Section 2 uses the meeting martingale of their Proposition 14.5.
- [Sen Cao’s DataCite abstract](https://api.datacite.org/dois/10.5281/zenodo.24821986), dated 4 December 2026, reports an unbounded ratio even on unit-rate unweighted spiders for any nonnegative cutoff. The [claim record](https://isitsolved.com/claims/3585) describes its scope. The full text could not be inspected. This leaves potential overlap with its quantitative estimates.
- [Vázquez Velasco’s S0706](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/analysis-probability-and-optimization/s0706-aldous-fill-harmonic-meeting-cubic/PROOF.md) gives cubic graphs with divergent ratio. Its Section 4 chooses the arm parameters and then takes an expander size sufficiently large depending on them. It does not derive a sharp bound in terms of graph order.
- [Loevseth](https://hexagonmath.org/pdf/2612.06349v2), Propositions 4.1–4.4, gives a factor 3/2 upper bound in terms of the arithmetic stationary average. The present draft compares the harmonic expression in the opposite direction.
- The expander input is [Friedman’s theorem](https://arxiv.org/abs/cs/0405020) as stated and proved for uniformly random simple graphs in [Bordenave, Theorem 1](https://arxiv.org/abs/1502.04482v4). For any fixed degree d ≥ 3, along all sufficiently large orders m with dm even, the theorem supplies a graph with a spectral gap bounded below in terms of d. Indeed 2√(d−1) is strictly smaller than d. There is no need to find an explicit expander at each order.

Searches covered variants of the problem number, authors, harmonic mean, stationary hitting, meeting time and Kemeny’s constant on arXiv, DataCite, OpenAlex, Hexagon and related public records. Some queries failed or hit quotas. The works above are the closest matches examined.

## Upper bounds

The Green kernel is stationary centered and its two generators sum to two off the diagonal. Stopping at the first coincidence gives an expected diagonal value of twice the mean meeting time for stationary starts. In unit jump rate the entrance rate into any subset of the diagonal equals twice its stationary probability. Coupling yields the mixing bound even when the process is periodic at jump epochs.

The forward and reverse martingale calculation uses a stationary reversible process. The dyadic derivative intervals are disjoint in the square root of the Green diagonal. Hölder’s inequality combines the three sums to produce the third power of the logarithm. The frame identity follows by inserting the conductance Laplacian between two Green kernels. In the rank estimate one can bound the squared change of a minimum by the sum of the squared changes.

The simple-graph volume bound uses distinct neighbours and a set of starts with positive stationary probability of hitting the low-diagonal set by time 4M. The stopped estimate uses the infinite-time kernel on the hit event. The integrated finite-time kernel then bounds the same quantity from above through its Gram vectors. For comparable degrees the shorting estimate leaves at most n divided by the minimum degree as slack in the sum of ordinary effective resistances. This controls exceptional vertices and the sum of squared resistances on the local sublevel edges.

## Lower bounds

The second moment in the central region is taken for stationary independent starts. After a deterministic mixing interval the probability of a meeting in the next interval can be estimated without conditioning on earlier survival. Applying this bound anew at deterministic block boundaries gives a bound for arbitrary starts.

In the two-length tree each neighbour of the root starts a branch of total degree O(s). From outside that branch the first outward bridge costs order n in mean. This controls the neighbours’ full contribution to the harmonic sum even when their total degree grows faster than the degree of the root.

The fixed-degree extension uses a matching in a regular expander and replaces each matched edge by a chain of almost complete graphs. The original edge has a replacement path of length at most four. The two edges at each cut carry net current equal to the source indicator on the far side minus its stationary mass. The energy over these disjoint cuts gives lower bounds on the Green diagonal both on arms and in the core. The finite code checks every source and every such cut in twelve small examples.

For the simultaneous degree budgets, the end blocks contain a positive fraction of the prescribed number of vertices before padding. One bounded pendant path per available terminal vertex suffices to attain the exact order. The common initial portions of branches are counted using at most one doubling per three levels. This gives a geometric bound for the squared edge weights in the trace estimate. Rounding constants and estimates of asymptotic size are handled in Section 9.
