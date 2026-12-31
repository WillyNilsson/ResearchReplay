# Affine homology, dimensions and real wave

This extends `Affine.md` for `gln-research/hodge/affine-waves/curves.tex` at `957cca67fb07f643250f0ca341704e6d008496ef`, labels `th:latefull` and `th:arblate`. Build with `lake build Nilsson.AffineWave Nilsson.AffineEffective`. Names below use namespace `Nilsson.Affine`.

## Independent coordinates and ranks

`AffineIndices` and `AffineParameters` construct a linear equivalence `pageEquiv` onto a submodule `pageSpace R m r` of the cubical tangent homology. Parameters consist of m² arbitrary horizontal coefficients on central generators, m independent first vertical coefficients there, and an arbitrary function on the allowed upper-triangular positions of J. `eligible_iff` gives the inequalities in the manuscript for r ≥ 2. `param_left`, `param_right` and `pageMap_inj` show independence, reconstruction and injectivity. `shiftedTriangle` and `upper_card` count the positions, including when there are none.

For every commutative ring R the submodule is free by `page_free`. Under the strong rank condition, which applies to ℤ and ℚ, `page_rank` proves for r ≥ 2

```text
finrank R (pageSpace R m r) = m² + m + [r ≤ m] + choose (m + 2 − 2r) 2.
```

Subtraction in the binomial argument is natural-number subtraction, so this term vanishes for m < 2r. The stabilized submodule `wholeSpace` has rank m²+m by `whole_rank`. Over ℚ, `pageSpace_lift` and `wholeSpace_lift` identify these submodules exactly with homology classes having the specified filtered or closed exterior chain lifts.

`AffineLattice` proves injectivity of rationalization and checks its value on each cycle representative in `rationalize_mk`. `integral_page_iff` and `integral_whole_iff` identify the integral submodules with the preimages of the rational lifting conditions. The lifts themselves are rational.

## Real wave

`AffineSquare`, `AffineCoinvariants` and `AffineWave` construct the real exterior square, the span of all generator differences on it, and its quotient. `square_iff` identifies the exact kernel of the surviving coordinate tests. `waveSum` sums each generator's displacement wedged with its tangent coefficient, using the forward-orientation convention. `wave_mk` proves that its image in this quotient agrees for every cycle representing the same class. `wave_zero` derives the coordinate test of `Affine.md` from this wave.

* `wave_two` identifies vanishing of the real wave with survival through page two over ℚ assuming each τᵢ is irrational.
* `wave_full` and `integral_kernel` identify the full rational lifting condition and its integral preimage with vanishing of the wave and J, for arbitrary real τ.
* `generator_primitive` exhibits an integral linear functional taking value one on the final diagonal. For m ≥ 2 and individually irrational τᵢ, `late_witness` proves that every nonzero integral multiple maps to a rational class killed by the real wave, has no full lift, and survives through page r ≥ 2 exactly when r ≤ m.

## Effective curves

`AffineEffective` treats an arbitrary finite oriented graph with lifted horizontal positions, positive real lengths, integral shifts, slopes and weights, the edge displacement equations, and vertex balancing. `Graph.gram` expresses its whole horizontal period tensor as a sum of weighted rank-one matrices. `Graph.effective_fibers` assumes positive weights, a full lift of the rationalized integral class and identification of the diagonal periods with the diagonal of J. It proves all horizontal slopes vanish and vertex positions in each connected component agree modulo the integer lattice.

The comparisons with manifold homology, geometric waves and spectral-sequence differentials remain external. In particular these statements do not construct signed integral balanced representatives from rational lifts, or establish the comparison of the period tensor for every geometric cycle with its cubical class.

