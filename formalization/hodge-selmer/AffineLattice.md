# Integral exterior presentation and signed realization

This continues `AffineEdge.md` on `gln-research/hodge/affine-waves/curves.tex` at revision `957cca67fb07f643250f0ca341704e6d008496ef`, particularly `th:lift` and `eq:edge`. Build with `lake build Nilsson.AffineCriterion`. All declaration names are in `Nilsson.Affine.Edge`.

## Exact presentation

Let I be a finite index set for the tangent basis and let s be any natural number. Positions are I-by-s rational matrices. Their columns give the coefficients in the chosen basis of translation parameters. The ambient vector space is indexed by I ⊕ Fin s over ℚ. `Exterior I s` is its exterior power of degree s+1. The graph wedge places the tangent vector first, followed by all s parameter basis vectors plus their position columns. The map `projection` extracts all coefficients with every parameter slot present.

`Formal I s` is the group of finitely supported integer sums of pairs of a position and a tangent basis index. `boundaries I s` is the ℤ-span of the segment boundaries using only the directions eᵢ and eᵢ+eⱼ for i ≠ j, precisely the relations of `eq:edge`. On this group `graphLinear` sums graph wedges integrally. The following results complete the algebraic identification left open at the end of the earlier presentation work.

* `kernel_eq` proves that its kernel is exactly `boundaries I s`. In `fill_relation` every integral relation among graph wedges gives a finitely supported integer combination of short segments with the prescribed formal boundary.
* `graph_range` proves that its image is exactly the set of exterior elements whose projected tangent coefficients are integral. No integrality is required on the other coordinates.
* `presentationEquiv` and `presentation_mk` identify the quotient by the short boundaries with this lattice through the graph map itself.

`AffineMatch` and `AffineBlocks` handle sign and order redundancies. Equal row and parameter supports give identical generating subgroups. The proof of `separated` checks injectivity on a sum by eliminating a detected subgroup at a time. `AffinePatterns` matches all injective basis words with row and slot data. `AffineExterior` proves the column-replacement computation for arbitrary scales. `AffineInjection` detects each subgroup by the corresponding determinant coordinate. `AffineSurjection` independently proves that every element with zero top component lies in the image by spanning the full exterior power and subtracting the top component. All integral calculations allow torsion in the intermediate vertex quotient.

## Lifting and the resulting segments

A finite set L indexes the chosen based loops. Each `AffineMap` is given by an integer tangent matrix and a rational translation matrix. `AffineMap.equivariant` computes the action on the actual exterior graph wedge for arbitrary such matrices, including before taking the quotient of vertices.

For d assigning an integral tangent vector to every loop, `Liftable A d` requires rational exterior coefficients on the loops whose sum of generator differences is zero and whose pointwise tangent projection is exactly d. `Balanced A d` requires two finite assignments.

1. For each loop l, a finitely supported integral assignment Yₗ to positions and tangent indices, whose total tangent vector is dₗ.
2. Finitely many signed integer short segments whose boundary in the free group of vertices is the sum of Yₗ minus its transport by each corresponding loop.

Thus the prescribed tangent labels are fixed, and the balancing equation holds in every coordinate at every position upstairs, before projection to the manifold. `balance_iff` proves equivalence in both directions. `Balanced.cycle` proves the projected cycle condition, and `balance_saturated` proves invariance under multiplication by any nonzero integer.

`Faces A K` describes input from the degree-two part of a one-vertex complex, with any index set K of faces. It requires the two boundary maps, vanishing of the composite upper boundary, and commutation of the degree-two maps with the explicit exterior projection. Pointwise surjectivity on face coefficients is proved by `projection_section`. `HomologyLift` only asks for equality of projected chains modulo rational two-boundaries. `adjust_boundary` removes this discrepancy, so `integral_criterion` proves the same equivalence for homology lifts. `balanced_torsion` handles every d with a nonzero multiple bounding after rationalization.

For any rationally independent list τ of s real translation parameters, `realize_class` gives the finite signed segments from a homology lift. The endpoints have coordinates in the rational span of τ. Every retained segment has nonzero weight and nonzero displacement parameter. `Short.primitive` exhibits a coordinate equal to one, and `Short.displacement` computes the real displacement along that direction. `develop_inj` and `AffineMap.develop_point` verify injectivity and compatibility with the actual real chart formulas.

## Scope of the geometric comparison

This establishes integral sufficiency up to the explicit one-vertex and developed-segment model. The geometric inputs still to formalize are choosing a one-vertex presentation for the given manifold with these degree-two maps, passing from the finite vertex identity to a subdivided polyhedral graph in the quotient, and proving by the upstairs path comparison that its ordinary local-coefficient class is the prescribed one. For necessity from arbitrary real-offset curves on a general manifold one must connect their edge data to this presentation. `AffineNetwork.md` treats that direction for the special affine torus family. No claim is made here of an unconditional geometric proof of `th:lift`.

