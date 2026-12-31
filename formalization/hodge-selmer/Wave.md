# Two commuting Lefschetz operators

[The tropical Hodge paper, `lem:abstract`](https://github.com/WillyNilsson/ResearchReplay/blob/d973da980b1c62c30be3fb1adfbdb685d854e78c/gln-research/hodge/tropical-hodge/bridge.tex#L489-L512) is a later manuscript than the initial snapshot. The full linear implication is [`Nilsson.Wave.two_lefschetz`](Nilsson/WaveAbstract.lean). All names here are relative to `Nilsson.Wave`.

## Inputs

Take any finite-dimensional real vector space V. The following data are on V before passing to cohomology.

* Two [axes](Nilsson/WaveAxis.lean) X, Y give integer-indexed subspaces G(k) spanning V and vanishing for sufficiently large positive k. The operator E of an axis lowers k by two. For n ≥ 0, Eⁿ gives a bijection from G(n) to G(−n).
* [`Along X Y` and `Along Y X`](Nilsson/WaveGrid.lean) express the bigrading. The operators commute. Each row or column is spanned by its intersections with the other grading. Each operator preserves the rows for the other coordinate, with the inverse of each reflected isomorphism preserving those rows too. The span and inverse conditions follow directly from the usual bigraded Lefschetz hypotheses. Independence of the summands need not be supplied.
* The original real bilinear pairing ψ separates its first argument. It vanishes on grades whose sum is nonzero in either coordinate. Both E operators are skew for ψ. For m,n ≥ 0 the twisted form ψ(x, E₁ᵐ E₂ⁿ y) is symmetric positive definite on bidegree (m,n) in ker(E₁^(m+1)) ∩ ker(E₂^(n+1)). These are [`Compatible` and `Separates`](Nilsson/WaveTurn.lean) and [`Polarized`](Nilsson/WaveMetric.lean).
* The linear differential D lowers each coordinate by one, commutes with each E, has D² = 0 and satisfies ψ(Dx,y) = −ψ(x,Dy).

## Output and proof

The space in the conclusion is the [quotient](Nilsson/WaveCohomology.lean) of ker D by the preimage of range D under its inclusion in V. The two axes and pairing are identified on the quotient map `cls` by [`Induced` and `HodgeData.desc_classes`](Nilsson/WaveAbstract.lean). The conclusion includes both reflected isomorphisms, the row and column conditions, skewness and opposite-degree orthogonality, a bijection to the dual and positive definite joint primitive forms on the quotient. In particular the statement fixes the actions and the pairing independently of all choices made in the proof.

1. [Primitive induction](Nilsson/WaveAxis.lean) splits strings inside any subspace closed under lowering and inverse reflection. [`Compatible.rotation`](Nilsson/WaveTurn.lean) constructs the Weyl element using the pairing and proves the string formula with coefficient (−1)ⁱ i!/(m−i)!.
2. [The opposite operator](Nilsson/WaveLower.lean) acts with coefficient i(m−i+1). The [weight-one calculation](Nilsson/WaveConjugate.lean) splits D of a primitive into a primitive and the first step of one longer string. This proves w⁻¹Dw = [F,D] without assuming a decomposition of the representation on endomorphisms.
3. [Two-axis strings](Nilsson/WaveGrid.lean) and [the commutator identity](Nilsson/WaveLaplace.lean) show that the Laplacian preserves both gradings and commutes with both actions. [`Along.positive`](Nilsson/WaveMetric.lean) constructs the positive inner product ψ(x,w₁w₂y) by proving orthogonality and computing the exact scalar on each string. [`Positive.span`](Nilsson/WavePositive.lean) justifies passage from the blocks to V. The adjoint of D is proved to be −(w₁w₂)⁻¹D(w₁w₂).
4. [Harmonic representatives](Nilsson/WaveHarmonic.lean) use the energy identity and rank-nullity on each invariant subspace. [`HodgeData.iso`](Nilsson/WaveCohomology.lean) identifies the harmonic kernel with the quotient. [Descent](Nilsson/WaveDescent.lean) carries both graded isomorphisms and the joint primitive conditions to that quotient. The proof of perfection uses invariance of harmonic vectors under both Weyl elements.

## Scope of the application

This settles the abstract lemma independently of tropical geometry. Applying it in [`prop:kahler`](https://github.com/WillyNilsson/ResearchReplay/blob/d973da980b1c62c30be3fb1adfbdb685d854e78c/gln-research/hodge/tropical-hodge/bridge.tex#L514-L525) still requires the star complex, local duality and local Hodge–Riemann theorem, incidence signs and the comparison with the tropical cup product. In particular the sign normalization `eq:pair`, descent to a locally strictly convex class and the cycle constructions are separate mathematical steps.
