# Positive success density with no dimension gap

These finite results concern the proposed infinitely-many-twists argument. There is no numbered manuscript result for this calculation. They use the quotient, sampling and exact counts in [RankSampling.md](RankSampling.md) and [RankCounts.md](RankCounts.md). A new criterion gives **at least 2/7 of the total mass at the highest attainable rank**, even for square matrices. It requires cancellation of the weighted characters of tensor rank at most three. No independence of matrix entries is assumed.

## Hypotheses

The notation below uses binary spaces E,H and weighted samples a with nonnegative weights wₐ of total S. Put m = min(dim E, dim H), n = max(dim E, dim H). A sample gives a linear map gₐ = b + fₐ with fixed b. Its deficiency is Dₐ = m − rank(gₐ). For `Draw`, E = V/ker p, H = W/T(ker p), b is the induced map of T, and fₐ is the induced random part from Uₐp. A zero deficiency then means rank equal to

$$
 \min\{\dim V-\dim(\ker p\cap\ker T),\ \dim W\}.
$$

This equals the ordinary maximal rank precisely under the feasibility condition `Draw.accessible 0`.

`Binary.LowRank f w d ε` in the namespace `Nilsson.Sampling` requires

$$
 \left|\sum_a w_a(-1)^{\sum_{j=1}^d \lambda_j(f_a x_j)}\right|\le\varepsilon
$$

for every list of d vectors of E and d functionals on H for which the displayed test is nonzero as a linear functional on **all** maps from E to H. Padding with zeros covers every shorter list. The sums are unnormalized.

## Weighted moments and the rank-three bound

Let A(z,j) count ordered independent j-tuples of vectors in binary dimension z. `Frames.weighted_frames` identifies the weighted j-frame moment with a sum of masses of zero restrictions to individual frames. The frame argument works over every finite field. `Binary.moment_error` applies Fourier inversion, linear extension and transpose to obtain, for every j ≤ d,

$$
 \left|M_j - S A(m,j) 2^{-jn}\right|\le \varepsilon A(m,j),
 \qquad M_j=\sum_a w_a A(D_a,j).
$$

`Sieve.cubic` shows that 21 times the indicator of zero deficiency dominates

$$
 21 - 21 A(D,1) + 7 A(D,2) - A(D,3).
$$

Indeed the negative of this expression is the product of the three differences 2ᴰ − 2, 2ᴰ − 4 and 2ᴰ − 8. The argument includes dimensions below three. The model moments uⱼ = A(m,j) 2⁻ʲⁿ satisfy u₂ ≥ 3u₁ − 2 and u₃ ≤ 1. `Sieve.three_moments` and `Binary.rank_three` yield

$$
 6 S \le 21\,\mathrm{mass}\{D_a=0\} + 29\varepsilon 2^{3m}.
$$

`Draw.optimal_bound` and `Draw.two_sevenths` give the transfer and the case ε = 0. For a normalized mixture, `Mixture.triple_bound` and `Mixture.triple_many` charge each cell by ε 2³ᵐ if the ceiling is feasible and the bias estimate holds. Otherwise its full mass is charged. `Mixture.triple_infinitely_many` proves infinitude of a label property whenever

* the total charge is eventually at most a fixed δ with 29δ < 6,
* the mass of each finite label set tends to zero, and
* a successful positive-weight sample always has the stated property.

There is **no** growth condition on any dimension or dimension difference. The construction of arithmetic samples, their bias estimates, escape from finite label sets, and a connection between rank success and the desired twist property remain external.

## Raw inert-coordinate test

`Nilsson.Inert.TensorExclusion` requires the forms pulled back from the preceding nonzero tensor tests to avoid the row space of the raw system Mz = b. `tensorProbe_apply` evaluates them via the same all-ones quotient and fixed equations as in `Inert.test`. Under uniform aggregate raw mass of positive total, `raw_lowRank_iff` proves the equivalence to zero bias at that tensor rank. `raw_two_sevenths` gives the 2/7 lower bound for successful **stacked** tests under rank-three exclusion and feasibility. `tensorExclusion_of_support` proves the old support assumption implies exclusion at every d.

## Accuracy at arbitrary test depth

`Sieve.cutoff_step`, `cut_remainder` and `compare` prove a general finite interpolation estimate over q ≥ 2 using the product of qᴰ − qⁱ for 1 ≤ i ≤ d. `uniform_total`, `uniform_moment` and `uniform_head` instantiate the comparison with the exact binary model. Write

$$
 G_d=\prod_{i=1}^d(2^i-1),\qquad
 R_0=0,\qquad R_j=\varepsilon A(m,j)+(2^j-1)R_{j-1}.
$$

For every d > 0, `Binary.lowRank_distance` and `Draw.optimal_distance` give

$$
 \left|\mathrm{mass}\{D_a=0\} - S A(n,m) 2^{-mn}\right| G_d
 \le S A(m,d)2^{-dn} + R_d.
$$

Using the lower bound on the order of the general linear group, `Sieve.scale_lower` gives 4 G_d ≥ 2^{d(d+1)/2}. `Draw.optimal_decay` proves that at zero bias the absolute error is at most

$$
 4S\,2^{-d(n-m)-d(d+1)/2}.
$$

This comparison is independent of the ambient dimensions except for the gap.

## Build

Lean 4.36.0 and Mathlib v4.36.0.

```bash
lake build Nilsson.RankMomentDistance
```

All ten modules built (4,503 Lake jobs including cached dependencies). All 50 theorem declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
