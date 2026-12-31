# Which randomness is enough for the finite rank step?

This extends the proposed infinitely-many-twists argument. There is no numbered manuscript result for this step. The new modules start with `Nilsson.RankOneSample` and culminate in `Nilsson.RankOneSampleBias`. Unless otherwise specified the declarations below belong to `Nilsson.Sampling`.

## Rank-one tests

Take a finite set of samples a, with arbitrary nonnegative real weights wₐ of total S. On binary spaces E,H put gₐ = b + fₐ with b and each fₐ linear E → H. Write m for the smaller dimension, n for the larger and Dₐ = m − rank(gₐ). Define

$$
 C = \sum_{0\ne x\in E}\sum_{0\ne\lambda\in H^*}
 (-1)^{\lambda(bx)}
 \sum_a w_a (-1)^{\lambda(f_a x)}.
$$

`Binary.traceOne_eq` and `Binary.rankOneSum_eq` evaluate this sum by orthogonality on H. For one matrix g the corresponding character sum is exactly 2ⁿ(2ᴰ − 1) − (2ᵐ − 1). In particular `Binary.rankOne_tail` gives

$$
 2^n (2^d-1)\, \mathrm{mass}\{D_a\ge d\}
 \le (2^m-1) S + C.
$$

This works on either side of the dimension inequality. For d = 1, any nonpositive C gives the sharp projective-line estimate. Even the signed aggregate can suffice. `Binary.rankOne_gap` bounds failed mass by 2⁻ʳ S + C/2ⁿ whenever r ≤ n − m. `Binary.rankOneSum_le` bounds C/2ⁿ by 2ᵐ ε when each individual nontrivial weighted rank-one sum has absolute value at most ε. Here ε bounds the sum itself, with no normalization by S.

`Binary.rankOne_iff` proves that vanishing of every such sum is equivalent to uniform weighted evaluations fₐx at each x ≠ 0. `Binary.full_implies_rankOne` proves the implication from a uniform law on all maps. The converse fails even when every input direction is tested. For **every** finite extension field K of the binary field, a linear injection i from an input space of dimension at least two into K gives samples fₐx = a i(x), with a ranging over K. `Binary.multiply_strict` proves all rank-one sums vanish while some map has mass zero and another has mass at least one.

## The correct quotient and the original variables

For each `Draw` put K = ker p, E = V/K, H = W/T(K). Take b = `base p T` and fₐ = `noise p T Uₐ`, where the perturbation Uₐ maps A to W. Fixed equations have already been imposed in V. `Draw.rankOneFlat_point` gives the pointwise criterion on E,H. `Draw.rankOneFlat_iff` gives the equivalent test on the original variables

$$
  \sum_a w_a(-1)^{\ell(U_a p(x))}=0
  \quad\text{for all }p(x)\ne0,\ \ell\ne0,\ \ell(T(K))=0.
$$

`Draw.accessible r` requires r ≤ n − m and dim(K ∩ ker T) ≤ dim V − dim W, with the subtraction truncated at zero. The latter is the previously proved feasibility criterion for maximal rank. `Draw.accessible_of_regular` covers the original injective-on-K assumption. `Draw.by_rankOne`, `Draw.flat_bound` and `Draw.smallBias_bound` transport the signed, exact and individual-error estimates to the **original** failure event.

## Constrained raw matrices

In `Nilsson.Inert` let Mz = b be the entry equations. For x in the fixed kernel and a functional ℓ on W, `probe D e w s x l` is the linear form

$$
 z\longmapsto \ell\!\left(w\left(\left(
 \sum_i z_{e(r,i)} (x_{i}-x_{\mathrm{anchor}})
 \right)_r\right)\right).
$$

The x-coordinates here are read from s.inert. `RowExclusion` requires each of the preceding nontrivial probes to lie outside the row space, represented exactly by the range of the dual of M.mulVecLin. `raw_rankOne_iff` proves necessity and sufficiency for **rank-one flatness** under a uniform aggregate law on raw solutions of positive total mass. `raw_rankOne_bound` deduces the gap bound for the actual stacked test from this exclusion, rigidity and dimension gap. There is no hypothesis on all nonzero row combinations in this theorem. `rowExclusion_of_support` shows that the earlier deletion hypothesis implies the exclusion.

The proof translates solutions by a vector in ker M on which the probe is nonzero. `Binary.outside_iff`, `Binary.affine_cancel` and `Binary.affine_cancel_iff` give the precise linear algebra. For sufficiency, invariance under one such translation per probe already gives cancellation.

## Larger deficiencies

`Frames.weighted_bound` over **any finite field** counts frames killed by the map, or by its dual when the domain has larger dimension. Its hypothesis concerns only zero restrictions to individual d-frames. In the binary case `Binary.LowRank` bounds the absolute weighted Walsh sum by ε for every **nonzero** functional on Hom(E,H) of the form

$$
 f\longmapsto\sum_{j=1}^d \lambda_j(f x_j).
$$

The nonzero condition requires a witness among all linear maps. The frame restriction theorem `Binary.lowRank_frame` uses extension from an injection and an explicit basis expansion. `Binary.lowRank_dual` proves invariance under transpose. Writing A(n,d) for the ordered d-frame count in dimension n as in `RankCounts.md`, `Binary.lowRank_bound` and `Binary.lowRank_tail` give

$$
 \begin{aligned}
  \mathrm{mass}\{D_a\ge d\} A(d,d) 2^{dn}
    &\le A(m,d)\big[S+(2^{dn}-1)\varepsilon\big],\\
  \mathrm{mass}\{D_a\ge d\} 2^{d(n-m+d)}
    &\le 4\big[S+(2^{dn}-1)\varepsilon\big].
 \end{aligned}
$$

`Draw.lowRank_tail` transports this estimate using the quotients. It measures deficiency below the attainable ceiling even with a common kernel. All d, including zero, are allowed.

## Mixtures and remaining arithmetic

`Draw.combined` takes the smaller of the old `Draws` cost and the positive part of the signed rank-one error whenever accessible. An inaccessible cell is charged its full weight on the rank-one side. `Mixture.combined_le_old` and `Mixture.combined_le_rankOne` compare the costs. `Mixture.combined_bound`, `combined_many`, `combined_failure_tends_to_zero`, `combined_infinitely_many` and `rankOne_infinitely_many` cover normalized mixtures with arbitrary labels. `Mixture.smallBias_infinitely_many` suffices when every cell is accessible and the sum of 2ᵐ ε over cells tends to zero. All these asymptotic applications require a gap parameter tending to infinity. Infinitude also requires that every finite label set have mass tending to zero and that every positive-weight successful sample imply the target property of its label.

No arithmetic construction of a family, estimate on the required character sums, escape of labels, or transfer to a Selmer assertion is assumed proved by these finite calculations.

## Reproduction

Lean 4.36.0 and Mathlib v4.36.0 in the shared project.

```bash
cd formalization/hodge-selmer
lake build Nilsson.RankOneSampleBias
```

All eleven new modules built (4,473 Lake jobs including cached dependencies). The axiom audit of all 53 theorem declarations gave only `propext`, `Classical.choice`, and `Quot.sound`.
