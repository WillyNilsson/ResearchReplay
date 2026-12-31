# Counts and arithmetic consequences of the direct digit proof

Build with `lake build Nilsson.DiagonalGroups Nilsson.DiagonalFiber`. The source is Section 8 of `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`.

## Fiber counts

[SelmerDiagonal.md](SelmerDiagonal.md) gives the finite proof of `lem:digits`. `Nilsson.Digits.fourier_discrepancy` proves a counting estimate by finite character orthogonality. `Nilsson.Digits.fiber_discrepancy` applies it to every target z of a weighted polynomial map, with L+1 binary digits per output and d outputs. Put N = 2^((L+1)d). For ε > 0, if every nonzero binary combination of lowest-digit polar forms has rank strictly above `rankCut L ε`, then

    |N · #{s with output z} / #E − 1| ≤ (N − 1) ε.

This provides a uniform relative error tolerance at a rank threshold independent of the number of input bits.

## Selmer implications with the finite proof

The following declarations retain the indicated arithmetic hypotheses of the earlier files and remove the tensor estimate at every depth.

* `Nilsson.Selmer.all_prescription` and `Nilsson.Weighted.all_controls` combine the polynomial result, obstruction ranks and the upper-triangle prescription.
* `Nilsson.Hessian.direct_relative`, `direct_sites` and `direct_bits` use the cochain models and old first-variation spanning in [SelmerRelative.md](SelmerRelative.md) and [SelmerPreCut.md](SelmerPreCut.md).
* `Nilsson.Hessian.direct_density`, `direct_counts` and `direct_height` retain the finite exponent requirement for translating all post-switch cochains and the finite multiplicity and growth conditions in [SelmerProportion.md](SelmerProportion.md).
* `Nilsson.Hessian.direct_group_transfer` and `direct_groups` give the conditional positive lower proportion of finite rank-zero observed point groups with trivial two-torsion and quotient Gₜ × Gₜ for every prescribed list of finite abelian two-groups Gₜ. The first takes any common exponent bound 2^(L+2), and the second constructs one. The hypotheses on `ObservedPool` are detailed in [SelmerGroups.md](SelmerGroups.md).
* `Nilsson.Symplectic.direct_exact_transfer` and `direct_exact` take the desired quotient groups Hₜ themselves, with perfect alternating pairings into ℚ/ℤ. They use the full finite classification in [SelmerPlanes.md](SelmerPlanes.md).

The degree-to-rank and Fourier arguments are entirely finite. The group and height conclusions still require the arithmetic inputs listed in the linked notes. In particular these results do not construct the initial positive proportion of curves, their Galois cochains, the required places, or prove the arithmetic implications from the parity compatibility conditions.
