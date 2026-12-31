# Exact rank law for constrained perturbations

These modules extend the finite rank argument for the proposed infinitely-many-twists theorem. There is no manuscript theorem number for this calculation. All vector spaces in the counts are finite over a finite field k of order q. The results apply to the binary case by setting k = `ZMod 2`. No injectivity of the fixed terms on the coordinate kernel is required.

## Uniform linear maps

For dimensions m,n and rank r, define

$$
 A_q(n,r)=\prod_{i=0}^{r-1}(q^n-q^i),\qquad
 N_q(m,n,r)=\frac{A_q(m,r)A_q(n,r)}{A_q(r,r)}.
$$

These are `Nilsson.AllRanks.ways` and `Nilsson.AllRanks.count`. Both use natural numbers. The numerator vanishes automatically for impossible ranks, including the zero factor at i = min(m,n). Empty products equal one.

* `AllRanksFactors` and `AllRanksExact` prove `Nilsson.AllRanks.rank_count` for every r. It counts maps of rank r by N. In `factorEquiv` a decomposition through E as a surjection followed by an injection is equivalent to an isomorphism E ≃ range f. Thus the product of the full-rank counts is exactly the rank-r count times |GLᵣ(k)| (`rank_times_gl`). Positivity of this divisor is proved. The proof uses the earlier independent-tuple product from `Nilsson.Exact`.
* `AllRanksFrame` proves `Nilsson.AllRanks.frame_bound`. Write m₀ = min(m,n), n₀ = max(m,n) and D for the deficiency below m₀. For every integer d ≥ 0,

$$
 \Pr[D\ge d]\; A_q(d,d) q^{d n_0}\le A_q(m_0,d).
$$

  The proof marks an injection of a d-dimensional space into a deficient kernel, allows every change of basis, and extends prescribed values on the resulting frame. Transposing matrices handles the opposite dimension order. Thus d = 1 recovers the projective-line estimate. The statement uses cardinalities and multiplication throughout.
* `AllRanksVolume` proves `ways_lower`, the uniform estimate q^(d²) ≤ 4 A_q(d,d), by controlling the total excluded choices before the last column and estimating the remaining last factor. `AllRanksTail` combines this with the frame bound. In particular `Nilsson.AllRanks.tail` gives

$$
 \Pr[D\ge d]\le 4 q^{-d(|m-n|+d)}.
$$

  The stronger unexpanded frame estimate and the earlier gap bound are available when the constant 4 is costly. The event is stated as rank + d ≤ m₀, so d > m₀ really gives the empty event.

## Arbitrary fixed terms

In `Nilsson.Defect` take linear maps p : V → A and T : V → W, and sample all linear maps U : A → W uniformly. Set K = ker p, c = dim(K ∩ ker T), a = dim T(K), m = dim(V/K), n = dim(W/T(K)). In `AllRanksDefect`, `Defect.all_ranks` counts perturbations of rank r for T + U ∘ p. Below a the number is zero. At r ≥ a it is

$$
 N_q(m,n,r-a) q^{(\dim A)(\dim W)-mn}.
$$

`Defect.rank_probability` in `AllRanksProbability` cancels the entire constant fiber and gives N/q^(mn) in ℚ. Rank lies between a and a + min(m,n) = min(dim V − c, dim W). `Defect.deficiency_frame`, `Defect.deficiency_tail` and `Defect.deficiency_probability` give both preceding tail estimates measured from this attainable ceiling, with |m−n| = |dim V − c − dim W|. All counts use the earlier exact sequence and `Defect.rank_law`.

## Raw inert-coordinate samples

Use the notation of `Nilsson.Inert`. The finite field, finite domain and output, raw equation matrix M with row and column types ι and κ, arbitrary right-hand side b, designated set D of columns, bijection ρ × I ≃ D and isomorphism (ρ → k) ≃ W are as in `InertRank`. The hypothesis `SupportBound M D` says every nonzero row combination of M has support strictly larger than |D|. The sample is uniform on the solutions Mx = b. The selected entries supply the random map on inert coordinates modulo the all-ones vector.

Apply the previous formula on the kernel of the fixed block using s.p and s.T. For the stacked test the offset is now a′ = rank(s.fixed) + a. `System.floorRank` and `System.ceilingRank` in `AllRanksInert` are exactly a′ and a′ + min(m,n). `Inert.rank_attainable` proves every integer in this interval occurs. For r ≥ a′, `Inert.all_ranks` counts raw solutions by

$$
 N_q(m,n,r-a')\,q^{|I|\dim W-mn}\,q^{|\kappa|-(|\iota|+|D|)}.
$$

`Inert.rank_probability` cancels both extra factors. `Inert.deficiency_frame`, `Inert.deficiency_tail` and `Inert.deficiency_probability` give the subspace and quadratic bounds for the actual stacked ranks without any rigidity assumption.

## Normalization and kernel moments

`AllRanksMoments` proves `flag_bijection`. Marking a frame in the kernel and prescribing arbitrary values on it is equivalent to choosing a general map and a frame in its domain. `AllRanksLaw` gives the resulting `rank_moment` identity, `normalized` and `probability_sum` for every finite field and all dimensions, including zero. `AllRanksTransfer` proves `Defect.kernel_moment` and `Inert.kernel_moment` for the two experiments above. If Z is the dimension of the observed kernel minus c, then for every d ≥ 0,

$$
 q^{dn}\,\mathbf E\, A_q(Z,d)=A_q(m,d).
$$

The formal statements cross-multiply the finite sums. The exact probabilities, moments and tails concern the specified uniform experiments. Applying them to twists requires the arithmetic construction, a support estimate, and a justification of the sampling law.

## Reproduction

Lean 4.36.0, Mathlib v4.36.0. The terminal import builds all eleven new modules in the shared project.

```bash
cd formalization/hodge-selmer
lake build Nilsson.AllRanksTransfer
```

The build succeeded with 3,937 Lake jobs including cached dependencies. All 44 selected declarations reported only `propext`, `Classical.choice` and `Quot.sound`.
