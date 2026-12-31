# Integral short-edge presentation

Source `gln-research/hodge/affine-waves/curves.tex` at `957cca67fb07f643250f0ca341704e6d008496ef`, labels `th:lift` and `eq:edge`. Build with `lake build Nilsson.AffineGenerators`. All declaration names are in `Nilsson.Affine.Edge`.

Take a finite row set I, a rational vector space S of position parameters, and an arbitrary abelian group B. Points are functions I → S and directions are functions I → ℤ. For any family f of maps from points to B, `symbol f p d` is the integer-weighted sum of fᵢ(p) with coefficients dᵢ. `Relations` imposes only the equalities for axial directions and sums of two distinct basis directions.

## Reduction to the finite direction list

`AffineEdge` proves that one-coordinate differences are skew under exchanging the symbol row with the difference row, additive in their increments and independent of both rows. Double differences are skew when their increments are exchanged. `Relations.repeat_parameter` proves vanishing for repeated increments by halving in S. No torsion hypothesis on B is needed.

`AffineDirections` uses that vanishing to linearize a shift parallel to any integral direction. Pairwise cancellation proves `Relations.all_directions` and `directions_iff`. `AffinePresentation` then proves equality of the ℤ-spans of short and arbitrary segment boundaries. In `finite_replacement` a segment of any integral direction is replaced by a finitely supported signed integer combination of axial and two-coordinate segments with exactly the same boundary. This equality is in the free group of vertex and tangent-coordinate labels. No finiteness of the dimension of S is required here.

## The remaining generators

`AffineDifferences` proves the expansion from the origin and alternating laws for arbitrary finite lists. `AffineDifferenceRank` proves `Relations.rational_exchange` by clearing denominators in the source. It proves that nonzero iterated differences require distinct row indices, including the original symbol index, and linearly independent parameter increments. For finite-dimensional S their order is bounded by the minimum of dim S and |I|−1. `Relations.truncated` gives the resulting finite expansion.

`AffineBasisTests` proves uniqueness from differences on any spanning family of parameters, allowing a single rationally scaled slot. `decompose` in `AffineGenerators` gives the integral generation statement in the manuscript before identification with the exterior space. Every finitely supported integral assignment to vertices and tangent labels equals the sum of

* a finite signed integer combination of short boundaries
* a finite signed integer combination of the constants and admissible differences evaluated at the origin.

Admissibility requires distinct rows and linearly independent parameter slots drawn from the spanning family, with one rational factor permitted on the first slot.

The continuation in `AffineLattice.md` resolves the order and sign redundancies and identifies the quotient with Dℤ. It proves that all relations among the graph wedges are short boundaries, then constructs signed balanced segment data. The comparison with a subdivided geometric representative on the manifold remains external.

