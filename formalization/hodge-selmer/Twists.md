# New twist argument

This is a separate conditional argument without a theorem label in the pinned manuscripts. It is independent of the Paterson lower bound. All names here are in `Nilsson`.

## Forced subspace and random quotient

In `Nilsson/Quotient.lean`, let k be a field and V, A, W vector spaces over k. Write p : V → A and T : V → W for arbitrary linear maps, K = ker p, C = T(K), π : W → W/C and q : V → V/K. No dimension assumption is needed for the following constructions.

* `induced_mk` gives induced(U)(q x) = π(Tx + U(px)) for every U : A → W. `kernelProjection_surjective` proves that every element of this quotient kernel comes from an actual kernel vector. If the image of x is Tz with z in K, replace x by x−z.
* Given `Set.InjOn T (ker p : Set V)`, `kernelEquiv` and `kernelEquiv_apply` identify the two kernels by the linear equivalence x ↦ q x. `forcedEquiv` identifies K with C.
* `noise_surjective` splits both the injection V/K → A and π, thereby realizing every map between the quotients. The injection need not be onto. `affineSplit` gives a product decomposition for any affine surjection with linear part L. `induced_event_card`, `induced_fiber_card` and `all_card` show that the number of U realizing an event on induced maps equals its cardinality multiplied by the size of the kernel of the noise operator. Equidistribution does not require the injectivity assumption.
* With finite-dimensional V, `rank_formula` adds dim K to the quotient rank under the injectivity assumption. With W also finite-dimensional, `bad_iff` identifies the two rank-failure events.

## Finite laws

For the probability interpretation assume all spaces and the field finite. Let Q = |k|, m = dim(V/K), n = dim(W/C), r = min(m,n), s = max(m,n), e = dim A · dim W − mn. Assume T injective on K. See `Count.md` and `Deletion.md` for uniform-map counts and the support criterion.

* `Nilsson/Twists.lean` proves `conditional_rank_law` for every predicate on natural-number ranks, `conditional_bad_card` for rank below min(dim V,dim W), and `gap_eq` for preservation of the absolute dimension gap. `conditional_rank_bound` counts failures times Q^|dim V − dim W| against the number of maps A → W. `binary_conditional_rank_bound` specializes the multiplier to 2^|dim V − dim W|. Some integer identities are valid in wider generality with Mathlib's convention that Nat.card on infinite types is zero.
* `Nilsson/Distribution.lean` proves `noise_kernel_card` = Q^e. `conditional_rank_exact` counts successful U as Q^e times the product of Q^s−Q^i for 0 ≤ i < r. `conditional_failure_probability` bounds the actual rational quotient of failure count by sample count by 1/Q^|dim V − dim W|, including when a quotient has dimension zero. No probabilistic independence lemma is imported.

## Approximate sampling and infinitely many labels

`Nilsson/Sampling.lean` allows the spaces, p, T, and the distribution to change with the conditioning data. A `Sampling.Batch` is a finite collection of cells with nonnegative joint masses wᵢ(U) summing to one over all cells and maps. All spaces here are finite over ZMod 2. A cell is regular at d if T is injective on K and the dimension gap is at least d. Charge the full mass of each irregular cell. On a regular cell charge the sum over U of the positive part of wᵢ(U) minus the cell mass divided by the number of maps. This is the cell mass times conditional total variation when its mass is positive.

* `Sampling.Cell.regular_le` and `Sampling.Batch.bound` prove failure mass ≤ 2^(−d) + total charges.
* `Sampling.Batch.failure_tends_to_zero` requires d tending to infinity and charges tending to zero.
* `Sampling.Batch.infinitely_many` additionally assumes escape of the label distribution from every finite set and transfer of every positive-mass maximal-rank sample to a label satisfying P. It concludes the set of labels satisfying P is infinite.

For twists one still needs the arithmetic reduction to the linear system, the inert-prime coordinate and all-ones quotient model, estimates controlling irregular cases and the full joint law, the gap estimate, escape, and the interpretation of maximal rank. An abstract sample has one label per cell and map. If several twists give one sample, the application must justify a choice of labels or refine the sample model while retaining its estimates. No unconditional arithmetic infinitude follows from the Lean files alone.
